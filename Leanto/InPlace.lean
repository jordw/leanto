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

/-- Every occurrence of `v` in `e` is the array of a read in `borrows`. -/
partial def borrowsOnly (v : String) : Expr → Bool
  | .var n => n != v
  | .lit _ => true
  | .prim op as@(a :: rest) =>
    if isVar v a && borrows.contains op then rest.all (borrowsOnly v) else as.all (borrowsOnly v)
  | .prim _ [] => true
  | .call _ as => as.all (borrowsOnly v)
  | .apply f as => borrowsOnly v f && as.all (borrowsOnly v)
  | .field e _ => borrowsOnly v e
  | .construct _ _ as => as.all (borrowsOnly v ·.2)
  | .lambda _ _ b => !blockUses v b

/-- `e` is an update of `v` with an in-place form, its other arguments only
reading `v` (they are evaluated before the update). -/
def isUpdate (v : String) : Expr → Bool
  | .prim op (.var n :: rest) => n == v && (ownedOp op).isSome && rest.all (borrowsOnly v)
  | _ => false

/-- The in-place form of an update (`isUpdate`). Appending one element is a push. -/
def toOwned : Expr → Expr
  | .prim "list_append" [a, .prim "list_cons" [x, .prim "list_nil" []]] => .prim "array_push_owned" [a, x]
  | .prim op as => .prim ((ownedOp op).getD op) as
  | e => e

/-! ## Loop variables -/

/-- Whether every use of `v` in `b` is allowed for a loop variable (see the
module doc), and whether there is an update. -/
partial def loopOk (v : String) (b : List Stmt) : Option Bool :=
  b.foldlM (init := false) fun upd st => match st with
    | .let_ n _ e => if n != v && borrowsOnly v e then some upd else none
    | .var_ _ _ e => if borrowsOnly v e then some upd else none
    | .declare n _ => if n != v then some upd else none
    | .assign ts =>
      match ts.find? (·.1 == v) with
      | some (_, e) =>
        if isUpdate v e && ts.all (fun (n, e) => n == v || !uses v e) then some true else none
      | none => if ts.all (borrowsOnly v ·.2) then some upd else none
    | .match_ sc _ arms d => do
      unless borrowsOnly v sc do none
      let mut u := upd
      for arm in arms do
        let .mk _ bs body := arm
        if bs.any (·.2 == v) then none
        u := u || (← loopOk v body)
      if let some d := d then u := u || (← loopOk v d)
      return u
    | .if_ c t e => do
      unless borrowsOnly v c do none
      return upd || (← loopOk v t) || (← loopOk v e)
    | .loop body => return upd || (← loopOk v body)
    | .return_ e => if inLambda v e then none else some upd
    | .continue_ | .unreachable_ => some upd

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

/-- Whether `b`, the body of a fold's function, may own its accumulator
`acc`; and `b` with its returns rewritten. -/
partial def foldBody (acc : String) (b : List Stmt) : Option (List Stmt) :=
  b.mapM fun st => match st with
    | .let_ n t e => if n != acc && borrowsOnly acc e then some (.let_ n t e) else none
    | .return_ e =>
      if isVar acc e then some st
      else if isUpdate acc e then some (.return_ (toOwned e))
      else if isEmptySeq e then some (.return_ (.prim "array_own" [e]))
      else none  -- another array, which something else may hold
    | .if_ c t e => do
      unless borrowsOnly acc c do none
      return .if_ c (← foldBody acc t) (← foldBody acc e)
    | .match_ sc ty arms d => do
      unless borrowsOnly acc sc do none
      let arms ← arms.mapM fun | .mk c bs body => do
        if bs.any (·.2 == acc) then none
        return .mk c bs (← foldBody acc body)
      let d ← d.mapM (foldBody acc)
      return .match_ sc ty arms d
    | .unreachable_ => some st
    | _ => none

/-- Whether `b` returns through an update of `acc` somewhere (else there is
nothing to gain). -/
partial def updatesIn (acc : String) (b : List Stmt) : Bool :=
  b.any fun
    | .return_ e => isUpdate acc e
    | .if_ _ t e => updatesIn acc t || updatesIn acc e
    | .match_ _ _ arms d => arms.any (fun | .mk _ _ body => updatesIn acc body) || (d.map (updatesIn acc)).getD false
    | _ => false

def ownFold : Expr → Expr
  | e@(.prim op (.lambda ps@((acc, t) :: _) r body :: init :: rest)) =>
    if (op == "list_foldl" || op == "array_foldl") && isSeq t && updatesIn acc body then
      match foldBody acc body with
      | some body => .prim op (.lambda ps r body :: .prim "array_own" [init] :: rest)
      | none => e
    else e
  | e => e

mutual
partial def foldsExpr (e : Expr) : Expr :=
  let e := match e with
    | .call f as => .call f (as.map foldsExpr)
    | .prim op as => .prim op (as.map foldsExpr)
    | .apply f as => .apply (foldsExpr f) (as.map foldsExpr)
    | .field e n => .field (foldsExpr e) n
    | .construct t c as => .construct t c (as.map fun (n, e) => (n, foldsExpr e))
    | .lambda ps r b => .lambda ps r (foldsBlock b)
    | e => e
  ownFold e

partial def foldsBlock (b : List Stmt) : List Stmt := mapExprs foldsExpr b
end

/-- The pass, for TypeScript, Ruby, Java and Go. -/
def inPlace (mods : Array Module) : Array Module :=
  mods.map fun m => { m with fns := m.fns.map fun f =>
    let f := loopVars f
    { f with body := foldsBlock f.body } }

end Leanto.IR.InPlace
