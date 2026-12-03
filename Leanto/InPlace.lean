import Leanto.IR

/-!
# In-place array updates (garbage-collected targets)

Lean updates an array in place when nothing else holds it (its reference
count is 1); a host array has no such count, so `arr.push x`, `l ++ m` and
`arr.set! i v` copy the whole array and a loop that grows an array one
element at a time is quadratic (docs/findings.md). This pass finds the
updates whose old value no other code can see and turns them into updates
in place, for TypeScript, Ruby, Java and Go (Rust has its own reference
counts; Python's tuples cannot change). Maps need no pass: their runtimes
keep versions (design.md §3.4, "Map updates").

It looks at two shapes, and only at variables of array or list type:

* **A loop variable** `v` (a parameter, or a `var_`) whose every use in the
  function is one of: `v := push v x` (or `append`, `set`; in an `assign`
  whose other right-hand sides do not mention `v`), a read that keeps no
  reference to `v` (`size`, an element at an index, the loop's end test), or
  anything inside a `return`. It must not appear in a lambda, be rebound, be
  stored, passed to a call or bound to another name. Then no other variable
  ever holds `v`'s array while the function runs, except what a `return`
  takes after the last update. `v` gets a private copy once, on entry (or at
  its `var_`), and its updates happen in place.
* **A fold accumulator**: `foldl (fun acc x => …) init xs` whose function
  returns `acc`, `push acc x` (or `append`, `set`), or an empty array, and
  otherwise only reads `acc` as above. The fold owns `init`'s copy and each
  step's result.

Everything else is left as it is, copying as before. The owned forms are the
primitives `array_own` (a private copy), `array_push_owned`,
`list_append_owned` and `array_set_owned`. -/

namespace Leanto.IR.InPlace

/-- Reads that return an element, a size or a test, never the array. -/
def borrows : List String :=
  ["array_size", "list_length", "list_at", "list_done", "array_get", "array_get_d",
   "list_get_bang", "list_is_empty"]

/-- Updates with an in-place form, and that form. -/
def ownedOp : String → Option String
  | "array_push" => some "array_push_owned"
  | "list_append" => some "list_append_owned"
  | "array_set" => some "array_set_owned"
  | _ => none

def isVar (v : String) : Expr → Bool
  | .var n => n == v
  | _ => false

def isSeq : Ty → Bool
  | .array _ | .list _ => true
  | _ => false

mutual
/-- Whether `v` occurs in `e`. -/
partial def uses (v : String) : Expr → Bool
  | .var n => n == v
  | .lit _ => false
  | .call _ as | .prim _ as => as.any (uses v)
  | .apply f as => uses v f || as.any (uses v)
  | .field e _ => uses v e
  | .construct _ _ as => as.any (uses v ·.2)
  | .lambda _ _ b => blockUses v b

partial def stmtUses (v : String) : Stmt → Bool
  | .let_ n _ e | .var_ n _ e => n == v || uses v e
  | .declare n _ => n == v
  | .assign ts => ts.any fun (n, e) => n == v || uses v e
  | .match_ sc _ arms d =>
    uses v sc || arms.any (fun | .mk _ bs b => bs.any (·.2 == v) || blockUses v b)
      || (d.map (blockUses v)).getD false
  | .if_ c t e => uses v c || blockUses v t || blockUses v e
  | .loop b => blockUses v b
  | .return_ e => uses v e
  | .continue_ | .unreachable_ => false

partial def blockUses (v : String) (b : List Stmt) : Bool := b.any (stmtUses v)
end

/-- Whether `v` occurs in a lambda inside `e`. -/
partial def inLambda (v : String) : Expr → Bool
  | .lambda _ _ b => blockUses v b
  | .call _ as | .prim _ as => as.any (inLambda v)
  | .apply f as => inLambda v f || as.any (inLambda v)
  | .field e _ => inLambda v e
  | .construct _ _ as => as.any (inLambda v ·.2)
  | _ => false

/-- Every occurrence of `v` in `e` is the first argument of a read in `bs`. -/
partial def borrowsOnlyIn (bs : List String) (v : String) : Expr → Bool
  | .var n => n != v
  | .lit _ => true
  | .prim op as@(a :: rest) =>
    if isVar v a && bs.contains op then rest.all (borrowsOnlyIn bs v) else as.all (borrowsOnlyIn bs v)
  | .prim _ [] => true
  | .call _ as => as.all (borrowsOnlyIn bs v)
  | .apply f as => borrowsOnlyIn bs v f && as.all (borrowsOnlyIn bs v)
  | .field e _ => borrowsOnlyIn bs v e
  | .construct _ _ as => as.all (borrowsOnlyIn bs v ·.2)
  | .lambda _ _ b => !blockUses v b

/-- Every occurrence of `v` in `e` is the array of a read in `borrows`. -/
def borrowsOnly (v : String) (e : Expr) : Bool := borrowsOnlyIn borrows v e

/-- `e` is an update of `v` with an in-place form, its other arguments only
reading `v` (they are evaluated before the update). -/
partial def isUpdate (v : String) : Expr → Bool
  | .prim op (.var n :: rest) => n == v && (ownedOp op).isSome && rest.all (borrowsOnly v)
  -- `arr.set! i x`: the update behind its bounds test (`panic_unless ok msg
  -- (array_set …)`), whose arguments are evaluated before it
  | .prim "panic_unless" [ok, msg, e] => borrowsOnly v ok && borrowsOnly v msg && isUpdate v e
  | _ => false

/-- The in-place form of an update (`isUpdate`). Appending one element is a push. -/
partial def toOwned : Expr → Expr
  | .prim "list_append" [a, .prim "list_cons" [x, .prim "list_nil" []]] => .prim "array_push_owned" [a, x]
  | .prim "panic_unless" [ok, msg, e] => .prim "panic_unless" [ok, msg, toOwned e]
  | .prim op as => .prim ((ownedOp op).getD op) as
  | e => e

/-! ## Loop variables -/

/-- Whether every use of `v` in `b` is allowed for a loop variable (see the
module doc), and whether there is an update. `upd v e`: `e` is an update of
`v` that may be done in place; `rd v e`: `e` reads `v` without keeping it. -/
partial def loopOkWith (upd rd : String → Expr → Bool) (v : String) (b : List Stmt) : Option Bool :=
  b.foldlM (init := false) fun u st => match st with
    | .let_ n _ e => if n != v && rd v e then some u else none
    | .var_ _ _ e => if rd v e then some u else none
    | .declare n _ => if n != v then some u else none
    | .assign ts =>
      match ts.find? (·.1 == v) with
      | some (_, e) =>
        if upd v e && ts.all (fun (n, e) => n == v || !uses v e) then some true else none
      | none => if ts.all (rd v ·.2) then some u else none
    | .match_ sc _ arms d => do
      unless rd v sc do none
      let mut u := u
      for arm in arms do
        let .mk _ bs body := arm
        if bs.any (·.2 == v) then none
        u := u || (← loopOkWith upd rd v body)
      if let some d := d then u := u || (← loopOkWith upd rd v d)
      return u
    | .if_ c t e => do
      unless rd v c do none
      return u || (← loopOkWith upd rd v t) || (← loopOkWith upd rd v e)
    | .loop body => return u || (← loopOkWith upd rd v body)
    | .return_ e => if inLambda v e then none else some u
    | .continue_ | .unreachable_ => some u

def loopOk (v : String) (b : List Stmt) : Option Bool := loopOkWith isUpdate borrowsOnly v b

/-- `b` with the updates `v := op v …` in place. -/
partial def ownUpdates (v : String) (b : List Stmt) : List Stmt :=
  b.map fun st => match st with
    | .assign ts => .assign (ts.map fun (n, e) => if n == v then (n, toOwned e) else (n, e))
    | .match_ sc t arms d =>
      .match_ sc t (arms.map fun | .mk c bs body => .mk c bs (ownUpdates v body)) (d.map (ownUpdates v))
    | .if_ c t e => .if_ c (ownUpdates v t) (ownUpdates v e)
    | .loop body => .loop (ownUpdates v body)
    | st => st

/-- The `var_`s of array type in `b`, outside lambdas. -/
partial def seqVars (b : List Stmt) : List String :=
  b.flatMap fun
    | .var_ n t _ => if isSeq t then [n] else []
    | .match_ _ _ arms d => arms.flatMap (fun | .mk _ _ body => seqVars body) ++ (d.map seqVars).getD []
    | .if_ _ t e => seqVars t ++ seqVars e
    | .loop body => seqVars body
    | _ => []

/-- `b` with `var_ v _ e` initialised to a private copy of `e`. -/
partial def ownInit (v : String) (b : List Stmt) : List Stmt :=
  b.map fun st => match st with
    | .var_ n t e => if n == v then .var_ n t (.prim "array_own" [e]) else st
    | .match_ sc t arms d =>
      .match_ sc t (arms.map fun | .mk c bs body => .mk c bs (ownInit v body)) (d.map (ownInit v))
    | .if_ c t e => .if_ c (ownInit v t) (ownInit v e)
    | .loop body => .loop (ownInit v body)
    | st => st

def loopVars (f : FnDecl) : FnDecl := Id.run do
  let mut body := f.body
  let mut entry : List (String × Expr) := []
  for (p, t) in f.params do
    if isSeq t && loopOk p body == some true then
      body := ownUpdates p body
      entry := entry ++ [(p, .prim "array_own" [.var p])]
  for v in seqVars body do
    if loopOk v body == some true then
      body := ownInit v (ownUpdates v body)
  return { f with body := if entry.isEmpty then body else .assign entry :: body }

/-! ## Fold accumulators -/

def isEmptySeq : Expr → Bool
  | .prim "array_empty" _ | .prim "list_nil" [] => true
  | _ => false

/-- How a kind of accumulator is updated in place: `upd acc e` (an update
with an in-place form), `rd acc e` (reads that keep nothing), `conv` (the
in-place form of an update) and `fresh e` (for a `return e` that starts
over: `e` in its private form, when nothing else can hold it). -/
structure Kind where
  upd : String → Expr → Bool
  rd : String → Expr → Bool
  conv : Expr → Expr
  fresh : Expr → Option Expr

def arrays : Kind where
  upd := isUpdate
  rd := borrowsOnly
  conv := toOwned
  fresh e := if isEmptySeq e then some (.prim "array_own" [e]) else none

/-- Whether `b`, the body of a fold's function, may own its accumulator
`acc`; and `b` with its returns rewritten. -/
partial def foldBody (k : Kind) (acc : String) (b : List Stmt) : Option (List Stmt) :=
  b.mapM fun st => match st with
    | .let_ n t e => if n != acc && k.rd acc e then some (.let_ n t e) else none
    | .return_ e =>
      if isVar acc e then some st
      else if k.upd acc e then some (.return_ (k.conv e))
      else (k.fresh e).map .return_  -- else another value, which something else may hold
    | .if_ c t e => do
      unless k.rd acc c do none
      return .if_ c (← foldBody k acc t) (← foldBody k acc e)
    | .match_ sc ty arms d => do
      unless k.rd acc sc do none
      let arms ← arms.mapM fun | .mk c bs body => do
        if bs.any (·.2 == acc) then none
        return .mk c bs (← foldBody k acc body)
      let d ← d.mapM (foldBody k acc)
      return .match_ sc ty arms d
    | .unreachable_ => some st
    | _ => none

/-- Whether `b` returns through an update of `acc` somewhere (else there is
nothing to gain). -/
partial def updatesIn (k : Kind) (acc : String) (b : List Stmt) : Bool :=
  b.any fun
    | .return_ e => k.upd acc e
    | .if_ _ t e => updatesIn k acc t || updatesIn k acc e
    | .match_ _ _ arms d =>
      arms.any (fun | .mk _ _ body => updatesIn k acc body) || (d.map (updatesIn k acc)).getD false
    | _ => false

/-! ## Lists built by `::`

`x :: acc` puts `x` in front: on a host array that copies the array, so a
loop that builds a list with `::` (and reverses it at the end, the usual
accumulator) is quadratic. A list variable that is only consed onto, and
otherwise only read for its length, holds instead a private array of its
elements in reverse order (a builder), on which `x :: v` is a push. It gets
a reversed copy on entry or at its `var_` (`list_rev_own`); a `return` reads
it as a list with `list_unrev` (a reversed copy), and `v.reverse` there is
the builder itself (`array_freeze`: a tuple in Python). A fold whose
function only conses onto its accumulator is handled the same way. -/

/-- Reads of a builder that do not depend on its order. -/
def revBorrows : List String := ["list_length", "array_size", "list_is_empty"]

def revReads (v : String) (e : Expr) : Bool := borrowsOnlyIn revBorrows v e

/-- `e` is `x :: v`, `x` only reading `v`. -/
def isCons (v : String) : Expr → Bool
  | .prim "list_cons" [x, .var n] => n == v && revReads v x
  | _ => false

def consToPush : Expr → Expr
  | .prim "list_cons" [x, a] => .prim "array_push_owned" [a, x]
  | e => e

/-- A builder holding the elements of `e` in reverse. -/
def revOwn (e : Expr) : Expr :=
  if isEmptySeq e then .prim "array_own" [e] else .prim "list_rev_own" [e]

def conses : Kind where
  upd := isCons
  rd := revReads
  conv := consToPush
  fresh e := if isEmptySeq e then some (.prim "array_own" [e]) else none

/-- `e`, in a `return`, with builder `v` read as the list it holds. -/
partial def unrevIn (v : String) : Expr → Expr
  | .var n => if n == v then .prim "list_unrev" [.var n] else .var n
  | .prim op as =>
    match op, as with
    | "list_reverse", [.var n] =>
      if n == v then .prim "array_freeze" [.var n] else .prim op as
    | _, .var n :: rest =>
      if n == v && revBorrows.contains op then .prim op (.var n :: rest.map (unrevIn v))
      else .prim op (as.map (unrevIn v))
    | _, _ => .prim op (as.map (unrevIn v))
  | .call f as => .call f (as.map (unrevIn v))
  | .apply f as => .apply (unrevIn v f) (as.map (unrevIn v))
  | .field e f => .field (unrevIn v e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, unrevIn v e))
  | e => e  -- a literal, or a lambda, which does not mention `v` (`loopOkWith`)

/-- `b` with `v` a builder: its `var_` reversed, `x :: v` a push, and `v` in
a `return` through `unrevIn`. -/
partial def revStmts (v : String) (b : List Stmt) : List Stmt :=
  b.map fun st => match st with
    | .var_ n t e => if n == v then .var_ n t (revOwn e) else st
    | .assign ts => .assign (ts.map fun (n, e) => if n == v then (n, consToPush e) else (n, e))
    | .match_ sc t arms d =>
      .match_ sc t (arms.map fun | .mk c bs body => .mk c bs (revStmts v body)) (d.map (revStmts v))
    | .if_ c t e => .if_ c (revStmts v t) (revStmts v e)
    | .loop body => .loop (revStmts v body)
    | .return_ e => .return_ (unrevIn v e)
    | st => st

mutual
/-- `let r := v` just before an assignment to `v` that reads `r`, `r` not
used after it: the assignment reads `v` instead (its right-hand sides are
evaluated before it assigns). The loops `Unrecurse` makes of a recursion
that conses onto its own result bind that result so (`let r := result;
result := x :: r`). -/
partial def dropAliases (v : String) : List Stmt → List Stmt
  | [] => []
  | st :: rest =>
    match st, rest with
    | .let_ r _ (.var n), .assign ts :: rest' =>
      if n == v && r != v && ts.any (·.1 == v) && !blockUses r rest' then
        let ren := renameExpr fun x => if x == r then v else x
        .assign (ts.map fun (m, e) => (m, ren e)) :: dropAliases v rest'
      else dropAliasesStmt v st :: dropAliases v rest
    | _, _ => dropAliasesStmt v st :: dropAliases v rest

partial def dropAliasesStmt (v : String) : Stmt → Stmt
  | .match_ sc t arms d =>
    .match_ sc t (arms.map fun | .mk c bs body => .mk c bs (dropAliases v body)) (d.map (dropAliases v))
  | .if_ c t e => .if_ c (dropAliases v t) (dropAliases v e)
  | .loop body => .loop (dropAliases v body)
  | st => st
end

def isList : Ty → Bool
  | .list _ => true
  | _ => false

def consVars (f : FnDecl) : FnDecl := Id.run do
  let mut body := f.body
  let mut entry : List (String × Expr) := []
  for (p, t) in f.params do
    if isList t then
      let b := dropAliases p body
      if loopOkWith isCons revReads p b == some true then
        body := revStmts p b
        entry := entry ++ [(p, revOwn (.var p))]
  for v in seqVars body do
    let b := dropAliases v body
    if loopOkWith isCons revReads v b == some true then
      body := revStmts v b
  return { f with body := if entry.isEmpty then body else .assign entry :: body }

/-! ## Strings built by `push` and `++`

A host string cannot change, so `s.push c` and `s ++ t` copy `s`, and a loop
that builds a string one piece at a time is quadratic (Java, Go, Ruby and
Python; JavaScript's strings are ropes). A string variable that is only
appended to, and not otherwise read before a `return`, becomes a builder
(`Ty.strBuf`: Java's `StringBuilder`, Go's `strings.Builder`, a mutable Ruby
`String`, a Python list of pieces) through `strbuf_of`, `strbuf_push` and
`strbuf_append`, and `strbuf_str` where a `return` reads it. A parameter
gets a builder of its own, a new local. -/

def isStrUpdate (v : String) : Expr → Bool
  | .prim op [.var n, x] => n == v && (op == "string_push" || op == "string_append") && !uses v x
  | _ => false

def noReads (v : String) (e : Expr) : Bool := !uses v e

def toStrBuf : Expr → Expr
  | .prim "string_push" as => .prim "strbuf_push" as
  | .prim "string_append" as => .prim "strbuf_append" as
  | e => e

def strings : Kind where
  upd := isStrUpdate
  rd := noReads
  conv := toStrBuf
  fresh
    | e@(.lit (.str _)) => some (.prim "strbuf_of" [e])
    | _ => none

/-- `e` with `v` replaced by `r`. `v` is in no lambda (`loopOkWith`). -/
partial def replaceVar (v : String) (r : Expr) : Expr → Expr
  | .var n => if n == v then r else .var n
  | .prim op as => .prim op (as.map (replaceVar v r))
  | .call f as => .call f (as.map (replaceVar v r))
  | .apply f as => .apply (replaceVar v r f) (as.map (replaceVar v r))
  | .field e f => .field (replaceVar v r e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, replaceVar v r e))
  | e => e

/-- `b` with `v` a builder (as `revStmts`). -/
partial def strStmts (v : String) (b : List Stmt) : List Stmt :=
  b.map fun st => match st with
    | .var_ n t e => if n == v then .var_ n .strBuf (.prim "strbuf_of" [e]) else .var_ n t e
    | .assign ts => .assign (ts.map fun (n, e) => if n == v then (n, toStrBuf e) else (n, e))
    | .match_ sc t arms d =>
      .match_ sc t (arms.map fun | .mk c bs body => .mk c bs (strStmts v body)) (d.map (strStmts v))
    | .if_ c t e => .if_ c (strStmts v t) (strStmts v e)
    | .loop body => .loop (strStmts v body)
    | .return_ e => .return_ (replaceVar v (.prim "strbuf_str" [.var v]) e)
    | st => st

/-- The `var_`s of string type in `b`, outside lambdas. -/
partial def strVarsOf (b : List Stmt) : List String :=
  b.flatMap fun
    | .var_ n .string _ => [n]
    | .match_ _ _ arms d => arms.flatMap (fun | .mk _ _ body => strVarsOf body) ++ (d.map strVarsOf).getD []
    | .if_ _ t e => strVarsOf t ++ strVarsOf e
    | .loop body => strVarsOf body
    | _ => []

def strVars (f : FnDecl) : FnDecl := Id.run do
  let mut body := f.body
  let mut entry : List Stmt := []
  let mut used := localsOfBlock (f.params.map (·.1)).toArray f.body
  for (p, t) in f.params do
    if t == .string && loopOkWith isStrUpdate noReads p body == some true then
      let mut b := p ++ "Buf"
      let mut k := 2
      while used.contains b do
        b := p ++ s!"Buf{k}"
        k := k + 1
      used := used.push b
      let b' := b
      body := strStmts b' (renameBlock (fun x => if x == p then b' else x) body)
      entry := entry ++ [.var_ b' .strBuf (.prim "strbuf_of" [.var p])]
  for v in strVarsOf body do
    if loopOkWith isStrUpdate noReads v body == some true then
      body := strStmts v body
  return { f with body := entry ++ body }

/-! ## Folds -/

/-- Which kinds of variable the pass makes builders of, per language. -/
structure Langs where
  arrays : Bool
  conses : Bool
  strings : Bool

def isFold (op : String) : Bool := op == "list_foldl" || op == "array_foldl"

def ownFold (l : Langs) : Expr → Expr
  | e@(.prim op (.lambda ps@((acc, t) :: rest) r body :: init :: more)) =>
    if !isFold op then e
    else if l.arrays && isSeq t && updatesIn arrays acc body then
      match foldBody arrays acc body with
      | some body => .prim op (.lambda ps r body :: .prim "array_own" [init] :: more)
      | none => e
    else if l.conses && isList t && updatesIn conses acc body then
      match foldBody conses acc body with
      | some body => .prim "list_unrev" [.prim op (.lambda ps r body :: revOwn init :: more)]
      | none => e
    else if l.strings && t == .string && updatesIn strings acc body then
      match foldBody strings acc body with
      | some body =>
        .prim "strbuf_str" [.prim op (.lambda ((acc, .strBuf) :: rest) .strBuf body ::
          .prim "strbuf_of" [init] :: more)]
      | none => e
    else e
  | e => e

/-- `(xs.foldl (fun acc x => x :: acc) []).reverse` is the builder itself. -/
def unrevReverse : Expr → Expr
  | .prim "list_reverse" [.prim "list_unrev" [b]] => .prim "array_freeze" [b]
  | e => e

mutual
partial def foldsExpr (l : Langs) (e : Expr) : Expr :=
  let e := match e with
    | .call f as => .call f (as.map (foldsExpr l))
    | .prim op as => .prim op (as.map (foldsExpr l))
    | .apply f as => .apply (foldsExpr l f) (as.map (foldsExpr l))
    | .field e n => .field (foldsExpr l e) n
    | .construct t c as => .construct t c (as.map fun (n, e) => (n, foldsExpr l e))
    | .lambda ps r b => .lambda ps r (foldsBlock l b)
    | e => e
  unrevReverse (ownFold l e)

partial def foldsBlock (l : Langs) (b : List Stmt) : List Stmt := mapExprs (foldsExpr l) b
end

/-- The pass. Arrays: TypeScript, Ruby, Java and Go; lists built by `::`:
those and Python; strings: Java, Go, Ruby and Python. -/
def inPlace (l : Langs) (mods : Array Module) : Array Module :=
  mods.map fun m => { m with fns := m.fns.map fun f =>
    let f := if l.arrays then loopVars f else f
    let f := if l.conses then consVars f else f
    let f := if l.strings then strVars f else f
    { f with body := foldsBlock l f.body } }

end Leanto.IR.InPlace
