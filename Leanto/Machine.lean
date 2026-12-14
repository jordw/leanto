import Leanto.Unrecurse

/-!
# Tree and mutual recursion without the host stack

`Unrecurse` makes a loop of a function that calls itself once per step.
Two other shapes still used the host's call stack, so a deep input crashed
the generated code where Lean runs it (docs/archive/findings-2026-11-27_2026-12-06.md, "Tree and mutual
recursion"):

- **tree recursion**: two recursive calls on one path (`l.size + r.size`,
  `fib n + fib (n + 1)`);
- **mutual recursion**: functions that call each other (`isEven`/`isOdd`,
  an evaluator over mutual expression and statement types).

This pass takes a *group* (a strongly connected component of the call
graph: one function with tree recursion, or the functions of a `mutual`
block) and makes each of its functions one loop, a small machine that runs
any body of the group:

    var frames := []           -- continuation numbers (the return addresses)
    var <one stack per type>   -- saved locals, arguments and results
    var pc := <this function's entry>
    loop {
      if pc == 0 { <entry of member 0> } else if pc == 1 { … }
      else if pc == k { <continuation k> } …
    }

Every call of a member becomes a jump. A call whose result is used (`let r
:= g a` with code after it) pushes the locals that code reads and the
number of the *continuation* (that code, a state of its own, which pops them
and the result), pushes the arguments and jumps to `g`'s entry, which pops
them; a call in tail position (`return g a`) only pushes the arguments and
jumps, so mutual tail calls are a loop with a state switch and use no
stack at all. `return v` pushes `v` and jumps to the continuation on top of
`frames`, or returns `v` when `frames` is empty. The function's own
parameters are variables of the loop (assigned on a jump to its own entry,
as for tail calls), so a self call passes nothing on a stack.

Values of one type share one stack: what a frame saves, a callee's
arguments and its result are pushed and popped in a strict nesting order, so
typed stacks need no tuples and no casts, and every local is initialised
where it is declared (the strict checkers, tsc, javac and rustc, accept
it). Calls nested in expressions are first bound to locals in evaluation
order (`l.size + 1 + r.size` → `let a := l.size; let b := r.size; …`); code
after an `if` or a `match` whose branch holds a call is copied into each
branch, so that every continuation ends in a `return` or a jump.

Each member gets its own machine (with every member's body in it), so host
code calls each of them as before. A group is left as it was when a member
calls another inside a lambda or under a lazy `&&`/`||`, loops on its own,
or has type parameters the others do not share.

**Shallow calls stay calls.** The machine costs more per call than the
host's own calls (up to 5 times in Python and Rust:
docs/archive/findings-2026-11-27_2026-12-06.md, "Tree and mutual recursion", shallow calls), and most
trees are shallow. So a group with calls that are not tail calls keeps its
recursive code, counting the depth: `f` calls `f.rec x 0`, which runs `f`'s
own body with every call of the group `g a` as `if depth < 200 then g.rec a
(depth + 1) else g.loop a`, and `g.loop` is the machine. The host's stack
holds at most 200 frames of the group (Python allows 1,000), and a call
deeper than that runs its whole subtree in the loop. A group of tail calls
only (`isEven`/`isOdd`) is the loop alone: it is cheaper than the calls.

Which groups: every mutual group, and a function with tree recursion when
it may be deep: when a member takes a value of a recursive type (a tree, a
list of trees). Tree recursion over numbers only (`fib`) is exponential, so
it never gets deep; it stays as it was.
-/

namespace Leanto.IR

/-! Every function of this pass is total (structural recursion on the syntax, or on
a fuel argument where the recursion is not on the syntax), so that proofs can
unfold it. Each computes what the `partial` definition it replaces computed: a
list is folded left to right, a `none` stops at the same point, and a `while`
over candidate names is the bounded search `firstFree`. -/

mutual
/-- Does `b` loop (not counting lambdas)? -/
def hasLoop : List Stmt → Bool
  | [] => false
  | s :: rest => hasLoopStmt s || hasLoop rest

def hasLoopStmt : Stmt → Bool
  | .loop _ => true
  | .if_ _ t e => hasLoop t || hasLoop e
  | .match_ _ _ arms d =>
    hasLoopArms arms || (match d with | some b => hasLoop b | none => false)
  | _ => false

def hasLoopArms : List Arm → Bool
  | [] => false
  | .mk _ _ b :: arms => hasLoop b || hasLoopArms arms
end

end Leanto.IR

namespace Leanto.IR.Machine

open Leanto.IR
open Lean (Name)

/-! ## Calls of the group -/

mutual
/-- Calls of a member in `e`, not counting lambdas; `none` if one is in a
lambda or under a lazy operator. -/
def callsExpr (isM : Name → Bool) : Expr → Option Nat
  | .call g as => do
    let n ← callsExprs isM as 0
    return if isM g then n + 1 else n
  | .prim op as =>
    if (op == .bool_and || op == .bool_or) && anyLazyCalls isM as then none
    else callsExprs isM as 0
  | .apply g as => do
    let n ← callsExpr isM g
    callsExprs isM as n
  | .field e _ => callsExpr isM e
  | .construct _ _ as => callsFields isM as 0
  | .lambda _ _ b => if (callsBlock isM b).getD 1 > 0 then none else some 0
  | _ => some 0

/-- Whether some argument has a call that is not `some 0`. -/
def anyLazyCalls (isM : Name → Bool) : List Expr → Bool
  | [] => false
  | a :: as => callsExpr isM a != some 0 || anyLazyCalls isM as

/-- The calls of each expression of a list, added to `n`. -/
def callsExprs (isM : Name → Bool) : List Expr → Nat → Option Nat
  | [], n => some n
  | a :: as, n => match callsExpr isM a with
    | some k => callsExprs isM as (n + k)
    | none => none

def callsFields (isM : Name → Bool) : List (String × Expr) → Nat → Option Nat
  | [], n => some n
  | (_, a) :: as, n => match callsExpr isM a with
    | some k => callsFields isM as (n + k)
    | none => none

def callsBlock (isM : Name → Bool) (b : List Stmt) : Option Nat := callsStmts isM b 0

def callsStmts (isM : Name → Bool) : List Stmt → Nat → Option Nat
  | [], n => some n
  | s :: rest, n => match callsStmt isM s with
    | some k => callsStmts isM rest (n + k)
    | none => none

def callsStmt (isM : Name → Bool) : Stmt → Option Nat
  | .let_ _ _ e | .var_ _ _ e | .return_ e => callsExpr isM e
  | .assign ts => callsFields isM ts 0
  | .match_ s _ arms d => do
    let n ← callsExpr isM s
    let n ← callsArms isM arms n
    match d with | some b => (n + ·) <$> callsBlock isM b | none => pure n
  | .if_ c t e => do return (← callsExpr isM c) + (← callsBlock isM t) + (← callsBlock isM e)
  | .loop b => callsBlock isM b
  | _ => some 0

def callsArms (isM : Name → Bool) : List Arm → Nat → Option Nat
  | [], n => some n
  | .mk _ _ b :: arms, n => match callsBlock isM b with
    | some k => callsArms isM arms (n + k)
    | none => none
end

mutual
/-- The most calls of a member on one path through `b` (`none` as above). -/
def pathCalls (isM : Name → Bool) : List Stmt → Option Nat
  | [] => some 0
  | s :: rest => do
    let here ← pathStmt isM s
    return here + (← pathCalls isM rest)

def pathStmt (isM : Name → Bool) : Stmt → Option Nat
  | .if_ c t e => do return (← callsExpr isM c) + max (← pathCalls isM t) (← pathCalls isM e)
  | .match_ sc _ arms d => do
    let a ← pathArms isM arms 0
    let a ← match d with | some b => (max a ·) <$> pathCalls isM b | none => pure a
    return (← callsExpr isM sc) + a
  | s => callsStmt isM s

def pathArms (isM : Name → Bool) : List Arm → Nat → Option Nat
  | [], m => some m
  | .mk _ _ b :: arms, m => match pathCalls isM b with
    | some k => pathArms isM arms (max m k)
    | none => none
end

/-! ## The machine -/

/-- A function of the group, as `Lower` produced it without loops. -/
structure Member where
  name : Name
  typeParams : List String
  params : List (String × Ty)
  ret : Ty
  body : List Stmt
  /-- The type of every local of `body`. -/
  tys : Std.HashMap String Ty
  deriving Inhabited

/-- A continuation still to be written out as a state. -/
structure Cont where
  /-- The member whose code it is. -/
  member : Nat
  /-- The locals it reads that were bound before the call, in push order. -/
  saved : List String
  /-- Locals declared before the call (join points) that it assigns. -/
  redeclared : List String
  /-- The call's result, its type and the callee's result type (its stack). -/
  rv : String
  rvTy : Ty
  retTy : Ty
  code : List Stmt
  deriving Inhabited

structure GState where
  used : Std.HashSet String
  tys : Std.HashMap String Ty
  stacks : Array (Ty × String) := #[]
  conts : Array Cont := #[]
  ok : Bool := true

abbrev GM := StateM GState

def fresh (base : String) : GM String := do
  let s ← get
  -- `r2` copied again is `r3`, not `r22`
  let stem := (base.toList.reverse.dropWhile Char.isDigit).reverse
  let base := if stem.isEmpty then base else String.ofList stem
  -- the first of `base`, `base2`, `base3`, … that is free (a bounded search: with
  -- more candidates than names taken, one is free)
  let n := firstFree (fun n => s.used.contains n || reserved.contains n) base
    (s.used.size + reserved.length + 1) 0
  modify fun s => { s with used := s.used.insert n }
  return n

def fail : GM Unit := modify ({ · with ok := false })

def tyOf (v : String) : GM (Option Ty) := return (← get).tys[v]?

/-- A short name for a stack of `t`s. -/
def tyLabel : Ty → String
  | .nat => "nat" | .int => "int" | .bool => "bool" | .string => "str" | .unit => "unit"
  | .float => "float"
  | .char => "char" | .uint b => s!"u{b}" | .sint b => s!"i{b}" | .index => "idx" | .bounded false => "n53"
  | .bounded true => "i53" | .strBuf => "buf" | .var _ => "val"
  | .list t | .array t => tyLabel t ++ "List"
  | .option t => tyLabel t ++ "Opt"
  | .except .. => "result" | .prod .. => "pair" | .map .. => "map" | .tmap .. => "tmap" | .fn .. => "fn"
  | .named n _ =>
    let s := n.getString!
    match s.toList with
    | c :: cs => String.ofList (c.toLower :: cs)
    | [] => "val"

/-- The stack holding values of type `t`. -/
def stackFor (t : Ty) : GM String := do
  if let some (_, n) := (← get).stacks.find? (·.1 == t) then return n
  let n ← fresh s!"{tyLabel t}Stack"
  modify fun s => { s with stacks := s.stacks.push (t, n) }
  return n

def push (t : Ty) (e : Expr) : GM Stmt := do
  let s ← stackFor t
  return .assign [(s, .prim .stack_push [.var s, e])]

/-- `let v : t := top; pop` (a `var` when the code after it assigns `v`). -/
def pop (v : String) (t : Ty) (mutable : Bool := false) : GM (List Stmt) := do
  let s ← stackFor t
  let top := Expr.prim .stack_top [.var s]
  return [if mutable then .var_ v t top else .let_ v t top, .assign [(s, .prim .stack_pop [.var s])]]

def lit (k : Nat) : Expr := .prim .n53_lit [.lit (.nat k)]

mutual
/-- The number of statements of a block, nested ones included: the fuel `gen`
needs (each step of it takes apart a statement, or moves the code after a branch into
it, which is smaller than the branch and the code together). -/
def blockSize : List Stmt → Nat
  | [] => 0
  | s :: rest => stmtSize s + blockSize rest

def stmtSize : Stmt → Nat
  | .if_ _ t e => 1 + blockSize t + blockSize e
  | .match_ _ _ arms d =>
    1 + armsSize arms + (match d with | some b => blockSize b | none => 0)
  | .loop b => 1 + blockSize b
  | _ => 1

def armsSize : List Arm → Nat
  | [] => 0
  | .mk _ _ b :: arms => blockSize b + armsSize arms
end


/-! ### Calls bound to locals -/

mutual
/-- `e` with every call of a member bound to a fresh local before it, in
evaluation order (arguments first). -/
def hoist (isM : Name → Bool) (retOf : Name → Ty) : Expr → GM (List Stmt × Expr)
  | .call g as => do
    let (ls, as) ← hoistAll isM retOf as
    if isM g then
      -- named after the callee: `let size := l.size`
      let base := match g with
        | .str _ s => String.ofList ((s.toList.filter Char.isAlphanum).dropWhile Char.isDigit)
        | _ => ""
      let r ← fresh (if base.isEmpty then "r" else base)
      modify fun s => { s with tys := s.tys.insert r (retOf g) }
      return (ls ++ [.let_ r (retOf g) (.call g as)], .var r)
    return (ls, .call g as)
  | .prim op as => do let (ls, as) ← hoistAll isM retOf as; return (ls, .prim op as)
  | .apply f as => do
    let (l1, f) ← hoist isM retOf f
    let (l2, as) ← hoistAll isM retOf as
    return (l1 ++ l2, .apply f as)
  | .field e x => do let (ls, e) ← hoist isM retOf e; return (ls, .field e x)
  | .construct t c as => do
    let (ls, es) ← hoistFields isM retOf as
    return (ls, .construct t c es)
  | e => return ([], e)

/-- `hoist` of each expression of a list, in order. -/
def hoistAll (isM : Name → Bool) (retOf : Name → Ty) : List Expr → GM (List Stmt × List Expr)
  | [] => return ([], [])
  | a :: as => do
    let (l, a) ← hoist isM retOf a
    let (ls, as) ← hoistAll isM retOf as
    return (l ++ ls, a :: as)

/-- `hoist` of the expression of each field or target, in order (names kept). -/
def hoistFields (isM : Name → Bool) (retOf : Name → Ty) :
    List (String × Expr) → GM (List Stmt × List (String × Expr))
  | [] => return ([], [])
  | (n, a) :: as => do
    let (l, a) ← hoist isM retOf a
    let (ls, as) ← hoistFields isM retOf as
    return (l ++ ls, (n, a) :: as)
end

/-- A call of a member whose arguments call none. -/
def directCall? (isM : Name → Bool) : Expr → Option (Name × List Expr)
  | .call g as => if isM g && as.all (callsExpr isM · == some 0) then some (g, as) else none
  | _ => none

mutual
/-- Bind every call of a member to a local of its own (`let r := g a`),
except a tail call (`return g a`). -/
def normalize (isM : Name → Bool) (retOf : Name → Ty) : List Stmt → GM (List Stmt)
  | [] => return []
  | s :: rest => do
    let s' ← normalizeStmt isM retOf s
    return s' ++ (← normalize isM retOf rest)

def normalizeStmt (isM : Name → Bool) (retOf : Name → Ty) : Stmt → GM (List Stmt)
  | .let_ n t (.call g as) =>
    if !isM g then do let (ls, e) ← hoist isM retOf (.call g as); pure (ls ++ [.let_ n t e]) else
    do let (ls, as) ← hoistAll isM retOf as; pure (ls ++ [.let_ n t (.call g as)])
  | .let_ n t e => do let (ls, e) ← hoist isM retOf e; pure (ls ++ [.let_ n t e])
  | .var_ n t e => do let (ls, e) ← hoist isM retOf e; pure (ls ++ [.var_ n t e])
  | .return_ (.call g as) =>
    if !isM g then do let (ls, e) ← hoist isM retOf (.call g as); pure (ls ++ [.return_ e]) else
    do let (ls, as) ← hoistAll isM retOf as; pure (ls ++ [.return_ (.call g as)])
  | .return_ e => do let (ls, e) ← hoist isM retOf e; pure (ls ++ [.return_ e])
  | .assign ts => do
    let (ls, ts) ← hoistFields isM retOf ts
    pure (ls ++ [.assign ts])
  | .if_ c t e => do
    let (ls, c) ← hoist isM retOf c
    let t ← normalize isM retOf t
    let e ← normalize isM retOf e
    pure (ls ++ [.if_ c t e])
  | .match_ sc ty arms d => do
    let (ls, sc) ← hoist isM retOf sc
    let arms ← normalizeArms isM retOf arms
    let d ← match d with
      | some b => do pure (some (← normalize isM retOf b))
      | none => pure none
    pure (ls ++ [.match_ sc ty arms d])
  | s@(.loop _) | s@.continue_ => do fail; pure [s]
  | s => pure [s]

def normalizeArms (isM : Name → Bool) (retOf : Name → Ty) : List Arm → GM (List Arm)
  | [] => return []
  | .mk c bs b :: arms => do
    let b ← normalize isM retOf b
    let arms ← normalizeArms isM retOf arms
    return Arm.mk c bs b :: arms
end

/-! ### Reads, assignments and copies -/

mutual
/-- Variables a block reads (lambdas included); assignment targets are not reads. -/
def readsBlock (acc : Std.HashSet String) : List Stmt → Std.HashSet String
  | [] => acc
  | s :: rest => readsBlock (readsStmt acc s) rest

def readsStmt (acc : Std.HashSet String) : Stmt → Std.HashSet String
  | .let_ _ _ e | .var_ _ _ e | .return_ e => usesExpr acc e
  | .assign ts => readsAssigns acc ts
  | .match_ s _ arms d =>
    let acc := readsArms (usesExpr acc s) arms
    match d with | some b => readsBlock acc b | none => acc
  | .if_ c t e => readsBlock (readsBlock (usesExpr acc c) t) e
  | .loop b => readsBlock acc b
  | _ => acc

def readsAssigns (acc : Std.HashSet String) : List (String × Expr) → Std.HashSet String
  | [] => acc
  | (_, e) :: ts => readsAssigns (usesExpr acc e) ts

def readsArms (acc : Std.HashSet String) : List Arm → Std.HashSet String
  | [] => acc
  | .mk _ _ b :: arms => readsArms (readsBlock acc b) arms
end

mutual
/-- Variables a block assigns. -/
def targetsBlock (acc : Std.HashSet String) : List Stmt → Std.HashSet String
  | [] => acc
  | s :: rest => targetsBlock (targetsStmt acc s) rest

def targetsStmt (acc : Std.HashSet String) : Stmt → Std.HashSet String
  | .assign ts => ts.foldl (fun a (n, _) => a.insert n) acc
  | .match_ _ _ arms d =>
    let acc := targetsArms acc arms
    match d with | some b => targetsBlock acc b | none => acc
  | .if_ _ t e => targetsBlock (targetsBlock acc t) e
  | .loop b => targetsBlock acc b
  | _ => acc

def targetsArms (acc : Std.HashSet String) : List Arm → Std.HashSet String
  | [] => acc
  | .mk _ _ b :: arms => targetsArms (targetsBlock acc b) arms
end

/-- The certainly assigned variables after the paths `bs` that fall through
(`none`: none does), added to `acc`. -/
def joinAssigned (acc : Std.HashSet String) (bs : List (Option (Std.HashSet String))) :
    Option (Std.HashSet String) :=
  let live := bs.filterMap id
  match live with
  | [] => none
  | b :: bs => some (acc.union (bs.foldl (fun m x => m.filter x.contains) b))

mutual
/-- The variables certainly assigned when `b` falls through (`none`: it never
does). -/
def assignedAfter (b : List Stmt) : Option (Std.HashSet String) := assignedFrom {} b

def assignedFrom (acc : Std.HashSet String) : List Stmt → Option (Std.HashSet String)
  | [] => some acc
  | s :: rest => match assignedStmt acc s with
    | some acc => assignedFrom acc rest
    | none => none

def assignedStmt (acc : Std.HashSet String) : Stmt → Option (Std.HashSet String)
  | .assign ts => some (ts.foldl (fun a (n, _) => a.insert n) acc)
  | .return_ _ | .continue_ | .unreachable_ => none
  | .if_ _ t e => joinAssigned acc [assignedAfter t, assignedAfter e]
  | .match_ _ _ arms d =>
    joinAssigned acc (assignedArms arms ++ (match d with | some b => [assignedAfter b] | none => []))
  | _ => some acc

def assignedArms : List Arm → List (Option (Std.HashSet String))
  | [] => []
  | .mk _ _ b :: arms => assignedAfter b :: assignedArms arms
end

/-- `b` with every local it binds renamed to a fresh one (types follow);
`extra` renames free variables too. -/
def freshCopy (b : List Stmt) (extra : List (String × String) := []) : GM (List Stmt) := do
  let locals := (localsOfBlock #[] b).toList.eraseDups
  let mut m := extra
  for n in locals do
    let n' ← fresh n
    if let some t ← tyOf n then modify fun s => { s with tys := s.tys.insert n' t }
    m := (n, n') :: m
  return renameBlock (fun n => (m.lookup n).getD n) b

/-! ### States -/

/-- What every state needs to know. -/
structure Ctx where
  members : Array Member
  entry : Nat
  frames : String
  pc : String
  /-- No call needs a continuation: every `return` leaves the function. -/
  noFrames : Bool := false
  /-- One state only: no `pc`, and the entry's parameters are the loop's
  variables (as for a tail-recursive loop). Otherwise every member, the
  entry too, takes its arguments from the stacks into fresh locals, so no
  parameter is carried from one iteration to the next (Rust would clone it
  before every move). -/
  single : Bool := false

def Ctx.index? (c : Ctx) (g : Name) : Option Nat := c.members.findIdx? (·.name == g)

/-- Jump to member `g` with `args`. -/
def jump (c : Ctx) (g : Nat) (args : List Expr) : GM (List Stmt) := do
  let m := c.members[g]!
  let setPc := if c.single then [] else [Stmt.assign [(c.pc, lit g)]]
  if g == c.entry && c.single then
    let moved := (m.params.zip args).filter fun ((p, _), a) => match a with
      | .var q => q != p
      | _ => true
    let rebind := if moved.isEmpty then [] else [Stmt.assign (moved.map fun ((p, _), a) => (p, a))]
    return rebind ++ setPc ++ [.continue_]
  let pushes ← (m.params.zip args).mapM fun ((_, t), a) => push t a
  return pushes ++ setPc ++ [.continue_]

/-- `return v` from member `i`: to the continuation on top of `frames`, or
out of the function when there is none. -/
def ret (c : Ctx) (i : Nat) (v : Expr) : GM (List Stmt) := do
  let t := c.members[i]!.ret
  -- with no continuations every member returns to the host (all calls are
  -- tail calls, so all members have the entry's result type)
  if c.noFrames then return [.return_ v]
  let back := [← push t v, .assign [(c.pc, .prim .stack_top [.var c.frames])],
    .assign [(c.frames, .prim .stack_pop [.var c.frames])], .continue_]
  -- only a member with the entry's result type can be the one returning to
  -- the host (it was reached by tail calls)
  if t == c.members[c.entry]!.ret then
    return [.if_ (.prim .list_is_empty [.var c.frames]) [.return_ v] back]
  return back

/-- The code of a state of member `i`: `bound` are the locals in scope,
`assigned` the ones certainly assigned so far, `declared` the join-point
variables declared before (see the module doc). -/
def gen (c : Ctx) (i : Nat) (bound : List String) (assigned declared : Std.HashSet String) :
    Nat → List Stmt → GM (List Stmt)
  | _, [] => return []
  | 0, _ :: _ => do fail; return []
  | fuel + 1, s :: rest => do
    let isM (g : Name) := (c.index? g).isSome
    match s with
    | .let_ r t e =>
      match directCall? isM e with
      | some (g, args) =>
        let gi := (c.index? g).get!
        unless ends rest do fail; return []
        let reads := readsBlock {} rest
        let targets := targetsBlock {} rest
        let redeclared := bound.filter fun v => declared.contains v && !assigned.contains v && targets.contains v
        let saved := bound.filter fun v =>
          v != r && !redeclared.contains v && (reads.contains v || targets.contains v)
        for v in saved ++ redeclared do
          if (← tyOf v).isNone then fail; return []
        let k := c.members.size + (← get).conts.size
        let cont : Cont := { member := i, saved, redeclared, rv := r, rvTy := t,
                             retTy := c.members[gi]!.ret, code := rest }
        modify fun st => { st with conts := st.conts.push cont }
        let pushes ← saved.mapM fun v => do push (← tyOf v).get! (.var v)
        let frame := Stmt.assign [(c.frames, .prim .stack_push [.var c.frames, lit k])]
        return pushes ++ [frame] ++ (← jump c gi args)
      | none => return s :: (← gen c i (bound ++ [r]) assigned declared fuel rest)
    | .return_ e =>
      match directCall? isM e with
      | some (g, args) => jump c (c.index? g).get! args
      | none => ret c i e
    | .if_ cnd t e =>
      if (callsBlock isM t).getD 1 > 0 || (callsBlock isM e).getD 1 > 0 then
        if !rest.isEmpty then
          -- the code after the `if` goes into each branch that reaches it
          let t ← if ends t then pure t else do pure (t ++ (← freshCopy rest))
          let e ← if ends e then pure e else do pure (e ++ (← freshCopy rest))
          return [.if_ cnd (← gen c i bound assigned declared fuel t) (← gen c i bound assigned declared fuel e)]
      let t' ← gen c i bound assigned declared fuel t
      let e' ← gen c i bound assigned declared fuel e
      let assigned := match assignedAfter [s] with | some a => assigned.union a | none => assigned
      return .if_ cnd t' e' :: (← gen c i bound assigned declared fuel rest)
    | .match_ sc ty arms d =>
      let blocks := arms.map (fun (.mk _ _ b) => b) ++ d.toList
      let withCalls := blocks.any fun b => (callsBlock isM b).getD 1 > 0
      let (arms, d, rest) ← if withCalls && !rest.isEmpty then do
          let arms ← arms.mapM fun (.mk cn bs b) => do
            if ends b then return Arm.mk cn bs b
            return Arm.mk cn bs (b ++ (← freshCopy rest))
          let d ← d.mapM fun b => do
            if ends b then return b
            return b ++ (← freshCopy rest)
          pure (arms, d, [])
        else pure (arms, d, rest)
      let arms' ← arms.mapM fun (.mk cn bs b) => do
        return Arm.mk cn bs (← gen c i (bound ++ bs.map (·.2)) assigned declared fuel b)
      let d' ← d.mapM (gen c i bound assigned declared fuel)
      let assigned := match assignedAfter [.match_ sc ty arms d] with
        | some a => assigned.union a | none => assigned
      return .match_ sc ty arms' d' :: (← gen c i bound assigned declared fuel rest)
    | .var_ n _ _ => return s :: (← gen c i (bound ++ [n]) (assigned.insert n) declared fuel rest)
    | .declare n _ => return s :: (← gen c i (bound ++ [n]) assigned (declared.insert n) fuel rest)
    | .assign ts =>
      let assigned := ts.foldl (fun a (n, _) => a.insert n) assigned
      return s :: (← gen c i bound assigned declared fuel rest)
    | .loop _ | .continue_ => fail; return []
    | s => return s :: (← gen c i bound assigned declared fuel rest)

/-- The entry state of member `i`. -/
def entryState (c : Ctx) (i : Nat) : GM (List Stmt) := do
  let m := c.members[i]!
  let params := m.params.map (·.1)
  -- other members' arguments, pushed in order, are popped in reverse (their
  -- locals already have names of their own: `machine`)
  let pops ← if i == c.entry && c.single then pure [] else
    (m.params.reverse.mapM fun (p, t) => pop p t)
  return pops.flatten ++ (← gen c i params (params.foldl (·.insert ·) {}) {} (blockSize m.body + 1) m.body)

/-- The state of continuation `k`. -/
def contState (c : Ctx) (k : Cont) : GM (List Stmt) := do
  let targets := targetsBlock {} k.code
  let mut ren : List (String × String) := []
  for v in [k.rv] ++ k.saved ++ k.redeclared do
    let v' ← fresh v
    if let some t ← tyOf v then modify fun s => { s with tys := s.tys.insert v' t }
    ren := (v, v') :: ren
  let r (v : String) := (ren.lookup v).get!
  let tyOf! (v : String) : GM Ty := return (← tyOf v).get!
  -- the result is on top, then the saved locals, last pushed first
  let resultTop := Expr.prim .stack_top [.var (← stackFor k.retTy)]
  let popResult := [Stmt.let_ (r k.rv) k.rvTy resultTop,
    .assign [(← stackFor k.retTy, .prim .stack_pop [.var (← stackFor k.retTy)])]]
  let mut pops := []
  for v in k.saved.reverse do
    pops := pops ++ (← pop (r v) (← tyOf! v) (targets.contains v))
  let decls ← k.redeclared.mapM fun v => do return Stmt.declare (r v) (← tyOf! v)
  let code ← freshCopy k.code ren
  let bound := [r k.rv] ++ k.saved.map r ++ k.redeclared.map r
  let assigned := (k.saved.map r).foldl (·.insert ·) {}
  let declared := (k.redeclared.map r).foldl (·.insert ·) {}
  return popResult ++ pops ++ decls ++ (← gen c k.member bound assigned declared (blockSize code + 1) code)

/-- The most continuation states a group may have: past it the pass gives up
(`ok` is cleared and the group stays as it was), where it used to loop on. The
code of a group that needed more would not fit in a function anyway. -/
def contFuel : Nat := 100000

/-- The states of the continuations from number `k` on, after `states`, as many as
there are (the states of the first ones add more), at most `fuel`. -/
def contStates (c : Ctx) : Nat → Nat → Array (List Stmt) → GM (Array (List Stmt))
  | 0, _, states => do fail; return states
  | fuel + 1, k, states => do
    if k < (← get).conts.size then
      if !(← get).ok then return states
      let st ← contState c (← get).conts[k]!
      contStates c fuel (k + 1) (states.push st)
    else return states

mutual
/-- `b` without the `declare`s of variables not in `used`. -/
def dropDeclares (used : Std.HashSet String) : List Stmt → List Stmt
  | [] => []
  | .declare n t :: rest => if used.contains n then .declare n t :: dropDeclares used rest else dropDeclares used rest
  | .if_ c t e :: rest => .if_ c (dropDeclares used t) (dropDeclares used e) :: dropDeclares used rest
  | .match_ sc ty arms d :: rest =>
    .match_ sc ty (dropDeclaresArms used arms)
      (match d with | some b => some (dropDeclares used b) | none => none) :: dropDeclares used rest
  | s :: rest => s :: dropDeclares used rest

def dropDeclaresArms (used : Std.HashSet String) : List Arm → List Arm
  | [] => []
  | .mk cn bs b :: arms => .mk cn bs (dropDeclares used b) :: dropDeclaresArms used arms
end

/-- Without the join-point variables a state declares but never uses (the
code using them went to a continuation). -/
def dropUnusedDeclares (b : List Stmt) : List Stmt := dropDeclares (usesBlock {} b) b

/-- The states as one block: `if pc == 0 then state 0 else if pc == 1 then … else` the last
state, from state number `k`. -/
def dispatchOf (pc : String) (states : List (List Stmt)) (k : Nat := 0) : List Stmt :=
  ((states.zipIdx k).reverse).foldl (init := ([] : List Stmt)) fun els (b, i) =>
    if els.isEmpty then b else [.if_ (.prim .n53_eq [.var pc, lit i]) b els]

/-- Member `entry` of the group as a machine (see the module doc). -/
def machine (members : Array Member) (entry : Nat) : Option (List Stmt × Bool) := Id.run do
  let names := members.toList.flatMap fun m =>
    m.params.map (·.1) ++ (localsOfBlock #[] m.body).toList
  let e := members[entry]!
  let tys := e.params.foldl (fun a (p, t) => a.insert p t) e.tys
  let st : GState := { used := names.foldl (·.insert ·) {}, tys }
  let go : GM (List Stmt × Bool) := do
    let frames ← fresh "frames"
    let pc ← fresh "pc"
    let st0 ← get
    -- the members' parameters and locals get names of their own (but the
    -- entry's, when they are the loop's variables)
    let rename (keepEntry : Bool) : GM (Array Member) := do
      let mut ms := #[]
      for m in members, i in [0:members.size] do
        if i == entry && keepEntry then ms := ms.push m; continue
        let mut ren : List (String × String) := []
        for n in m.params.map (·.1) ++ (localsOfBlock #[] m.body).toList.eraseDups do
          let n' ← fresh n
          if let some t := (m.params.lookup n).orElse fun _ => m.tys[n]? then
            modify fun s => { s with tys := s.tys.insert n' t }
          ren := (n, n') :: ren
        let r (n : String) := (ren.lookup n).getD n
        ms := ms.push { m with params := m.params.map fun (p, t) => (r p, t), body := renameBlock r m.body }
      return ms
    let run (c : Ctx) : GM (Array (List Stmt)) := do
      let mut states : Array (List Stmt) := #[]
      for i in [0:c.members.size] do
        states := states.push (← entryState c i)
      states ← contStates c contFuel 0 states
      return states.map dropUnusedDeclares
    let mut c : Ctx := { members := ← rename false, entry, frames, pc }
    let mut states ← run c
    if (← get).ok && (← get).conts.isEmpty then
      -- only tail calls: no frames, and with one member no `pc` either
      set st0
      let single := members.size == 1
      c := { members := ← rename single, entry, frames, pc, noFrames := true, single }
      states ← run c
    let dispatch := dispatchOf pc states.toList
    -- the entry's own arguments, when it takes them from the stacks
    let args ← if c.single then pure [] else e.params.mapM fun (p, t) => push t (.var p)
    let stacks := (← get).stacks.toList.map fun (t, n) => Stmt.var_ n (.list t) (.prim .stack_new [])
    let frames := if c.noFrames then [] else [Stmt.var_ frames (.list (.bounded false)) (.prim .stack_new [])]
    let pc := if c.single then [] else [Stmt.var_ pc (.bounded false) (lit entry)]
    return (frames ++ stacks ++ args ++ pc ++ [.loop dispatch], !c.noFrames)
  let (body, st) := go.run st
  return if st.ok then some body else none

/-- Normalise each member's body (calls bound to locals), or `none`. -/
def prepare (members : Array Member) : Option (Array Member) := Id.run do
  let isM (g : Name) := members.any (·.name == g)
  let retOf (g : Name) := ((members.find? (·.name == g)).map (·.ret)).getD .unit
  let names := members.toList.flatMap fun m =>
    m.params.map (·.1) ++ (localsOfBlock #[] m.body).toList
  let mut out := #[]
  let mut used : Std.HashSet String := names.foldl (·.insert ·) {}
  for m in members do
    if (callsBlock isM m.body).isNone then return none
    let (body, st) := (normalize isM retOf m.body).run { used, tys := m.tys }
    if !st.ok then return none
    used := st.used
    out := out.push { m with body, tys := st.tys }
  return some out

/-! ### Shallow calls stay calls -/

/-- How deep the host's stack may go in a group before a call hands its
subtree to the loop: far below Python's limit of 1,000 frames, and deep
enough that a balanced tree never gets there. -/
def hostDepth : Nat := 200

/-- How a member of the group is generated. -/
structure Out where
  /-- The member's own body. -/
  body : List Stmt
  /-- The loop (named `name.loop`) and the depth-counting recursion (named
  `name.rec`, with one more parameter, the depth), when the member calls
  itself through the host's stack below `hostDepth` (`none`: `body` is the
  loop itself). -/
  hybrid : Option (List Stmt × String × List Stmt) := none

mutual
/-- A member's body with every call `g a` of the group as
`if depth < hostDepth then g.rec a (depth + 1) else g.loop a`. -/
def viaDepth (isM : Name → Bool) (recOf loopOf : Name → Name) (depth : String) :
    List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    let shallow := Expr.prim .index_lt [.var depth, .lit (.nat hostDepth)]
    let deeper := Expr.prim .index_add [.var depth, .lit (.nat 1)]
    let s' : List Stmt := match s with
      | .let_ r t (.call g as) =>
        if isM g then
          [.declare r t, .if_ shallow [.assign [(r, .call (recOf g) (as ++ [deeper]))]]
            [.assign [(r, .call (loopOf g) as)]]]
        else [s]
      | .return_ (.call g as) =>
        if isM g then
          [.if_ shallow [.return_ (.call (recOf g) (as ++ [deeper]))] [.return_ (.call (loopOf g) as)]]
        else [s]
      | .if_ c t e => [.if_ c (viaDepth isM recOf loopOf depth t) (viaDepth isM recOf loopOf depth e)]
      | .match_ sc ty arms d =>
        [.match_ sc ty (viaDepthArms isM recOf loopOf depth arms)
          (match d with | some b => some (viaDepth isM recOf loopOf depth b) | none => none)]
      | s => [s]
    s' ++ viaDepth isM recOf loopOf depth rest

def viaDepthArms (isM : Name → Bool) (recOf loopOf : Name → Name) (depth : String) :
    List Arm → List Arm
  | [] => []
  | .mk c bs b :: arms =>
    .mk c bs (viaDepth isM recOf loopOf depth b) :: viaDepthArms isM recOf loopOf depth arms
end

/-- The group `members` (a strongly connected component of the call graph,
in a fixed order), or `none` if this pass cannot handle it. A group whose
calls are all tail calls is a loop outright (it is cheaper than the calls);
otherwise each member runs its own recursive code while the recursion is
shallow and the loop below `hostDepth` (`Out`). -/
def transform (members : Array Member) : Option (Array Out) := do
  -- every member generic over the same type parameters, or none
  let tps := members[0]!.typeParams
  guard (members.all (·.typeParams == tps))
  -- a lambda capturing a parameter would see the loop's later values
  for m in members do
    let captured := lambdaRefsBlock false {} m.body
    guard (!m.params.any (captured.contains ·.1))
    guard (!m.body.any (· matches .loop _))
  let ms ← prepare members
  let isM (g : Name) := members.any (·.name == g)
  let recOf (g : Name) : Name := g.str "rec"
  let loopOf (g : Name) : Name := g.str "loop"
  members.size.fold (init := some #[]) fun i _ acc => do
    let acc ← acc
    let (loop, frames) ← machine ms i
    if !frames then return acc.push { body := loop }
    let m := ms[i]!
    let taken := m.params.map (·.1) ++ (localsOfBlock #[] m.body).toList
    let depth := (["depth", "depth2", "depth3", "depth4"].find? (!taken.contains ·)).getD "depthN"
    let wrapper := [Stmt.return_ (.call (recOf m.name) (m.params.map (.var ·.1) ++ [.prim .index_zero []]))]
    return acc.push { body := wrapper, hybrid := some (loop, depth, viaDepth isM recOf loopOf depth m.body) }

end Leanto.IR.Machine
