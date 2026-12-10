/-
# Stage 0 spike: a fuel-argument IR evaluator (core subset), no `partial`

Design: fuel is an explicit `Nat` argument to a bundled interpreter
`interp : Nat -> Interp`, defined by structural recursion on fuel. At
level `n+1` every recursive evaluation goes through the level-`n`
interpreter `prev`. List traversals (arguments, assign targets,
map/foldl elements) are ordinary structural recursion on the list,
taking the already-built `prev` functions as parameters. One fuel
level is spent per call/apply/loop-iteration/block step, as `tick`
spends one per statement in `Leanto/IR/Eval.lean`, except the budget
is passed down instead of held in `EvalM` state.
Returns `Option`: `none` conflates out-of-fuel with fault (the real
evaluator keeps `Except Fault`; wrapping is orthogonal).
-/

namespace Spike0

inductive Prim where
  | natAdd | natSub | natDiv | natMod | natEq | natLt
  | floatAdd
  | listMap | listFoldl | optSome | optNone | listCons | listNil
deriving Repr, BEq

mutual
inductive Val where
  | nat (n : Nat)
  | bool (b : Bool)
  | float (x : Float)
  | unit
  | list (xs : List Val)
  | opt (o : Option Val)
  | obj (ty : String) (ctor : String) (fields : List (String × Val))
  | fn (params : List String) (body : List Stmt) (env : List (String × Val))
  | undef

inductive Expr where
  | var (n : String)
  | natLit (n : Nat)
  | boolLit (b : Bool)
  | floatLit (x : Float)
  | unitLit
  | prim (op : Prim) (args : List Expr)
  | call (f : String) (args : List Expr)
  | apply (f : Expr) (args : List Expr)
  | field (e : Expr) (fld : String)
  | construct (ty ctor : String) (args : List (String × Expr))
  | lambda (params : List String) (body : List Stmt)

inductive Stmt where
  | let_ (n : String) (e : Expr)
  | var_ (n : String) (e : Expr)
  | declare (n : String)
  | assign (ts : List (String × Expr))
  | if_ (c : Expr) (t e : List Stmt)
  | match_ (scrut : Expr) (arms : List (String × List (String × String) × List Stmt))
  | loop (body : List Stmt)
  | continue_
  | return_ (e : Expr)
end

abbrev Env := List (String × Val)

structure FnDecl where
  params : List String
  body : List Stmt

abbrev Prog := List (String × FnDecl)

inductive Flow where
  | next (env : Env)
  | ret (v : Val)
  | cont (env : Env)

structure Interp where
  expr : Env → Expr → Option Val
  block : Env → List Stmt → Option Flow
  stmt : Env → Stmt → Option Flow
  call : String → List Val → Option Val
  applyFn : Val → List Val → Option Val
  prog : Prog

def lookupVar : Env → String → Option Val
  | [], _ => none
  | (k, v) :: rest, n =>
    if k == n then (match v with | .undef => none | _ => some v) else lookupVar rest n

def assignVar : Env → String → Val → Option Env
  | [], _, _ => none
  | (k, w) :: rest, n, v =>
    if k == n then some ((k, v) :: rest) else (assignVar rest n v).map (fun e => (k, w) :: e)

def fieldOf : Val → String → Option Val
  | .obj _ _ fs, f => fs.lookup f
  | .opt (some a), "val" => some a
  | .list (h :: _), "head" => some h
  | .list (_ :: t), "tail" => some (.list t)
  | _, _ => none

def ctorOf : Val → Option (String × List (String × Val))
  | .opt none => some ("none", [])
  | .opt (some a) => some ("some", [("val", a)])
  | .list [] => some ("nil", [])
  | .list (h :: t) => some ("cons", [("head", h), ("tail", .list t)])
  | .bool true => some ("true", [])
  | .bool false => some ("false", [])
  | .obj _ c fs => some (c, fs)
  | _ => none

/-- Evaluate args with an already-built evaluator: structural on the list.
This is the step `partial` + `mapM` hides in the real evaluator. -/
def evalArgs (ev : Env → Expr → Option Val) : Env → List Expr → Option (List Val)
  | _, [] => some []
  | env, e :: es => do
    let v ← ev env e
    let vs ← evalArgs ev env es
    some (v :: vs)

def evalFieldArgs (ev : Env → Expr → Option Val) : Env → List (String × Expr) → Option (List (String × Val))
  | _, [] => some []
  | env, (n, e) :: es => do
    let v ← ev env e
    let vs ← evalFieldArgs ev env es
    some ((n, v) :: vs)

def assignAll : Env → List (String × Val) → Option Env
  | env, [] => some env
  | env, (n, v) :: rest => do
    let env' ← assignVar env n v
    assignAll env' rest

def trimScope (outer : Env) (fl : Flow) : Flow :=
  match fl with
  | .next e => .next (e.drop (e.length - outer.length))
  | .cont e => .cont (e.drop (e.length - outer.length))
  | .ret v => .ret v

/-- Primitive step. Higher-order prims call back through `prev.applyFn`;
the fold over the list is structural, `prev` is a parameter. -/
def primStep (prev : Interp) : Prim → List Val → Option Val
  | .natAdd, [.nat a, .nat b] => some (.nat (a + b))
  | .natSub, [.nat a, .nat b] => some (.nat (a - b))
  | .natDiv, [.nat a, .nat b] => some (.nat (a / b))
  | .natMod, [.nat a, .nat b] => some (.nat (a % b))
  | .natEq, [.nat a, .nat b] => some (.bool (a == b))
  | .natLt, [.nat a, .nat b] => some (.bool (a < b))
  | .floatAdd, [.float a, .float b] => some (.float (a + b))
  | .optSome, [v] => some (.opt (some v))
  | .optNone, [] => some (.opt none)
  | .listCons, [v, .list xs] => some (.list (v :: xs))
  | .listNil, [] => some (.list [])
  | .listMap, [f, .list xs] => do
    let rec goMap : List Val → Option (List Val)
      | [] => some []
      | x :: t => do
        let y ← prev.applyFn f [x]
        let ys ← goMap t
        some (y :: ys)
    (goMap xs).map .list
  | .listFoldl, [f, init, .list xs] => do
    let rec goFold : Val → List Val → Option Val
      | acc, [] => some acc
      | acc, x :: t => do
        let acc' ← prev.applyFn f [acc, x]
        goFold acc' t
    goFold init xs
  | _, _ => none

def runBodyWith (prev : Interp) (bound : Env) (body : List Stmt) : Option Val := do
  match prev.block bound body with
  | some (.ret v) => some v
  | _ => none

def exprStep (prev : Interp) (env : Env) : Expr → Option Val
  | .var n => lookupVar env n
  | .natLit n => some (.nat n)
  | .boolLit b => some (.bool b)
  | .floatLit x => some (.float x)
  | .unitLit => some .unit
  | .prim op args => do primStep prev op (← evalArgs prev.expr env args)
  | .call f args => do prev.call f (← evalArgs prev.expr env args)
  | .apply f args => do
    let fv ← prev.expr env f
    prev.applyFn fv (← evalArgs prev.expr env args)
  | .field e fld => do fieldOf (← prev.expr env e) fld
  | .construct ty c args => do some (.obj ty c (← evalFieldArgs prev.expr env args))
  | .lambda ps body => some (.fn ps body env)

def callStep (prev : Interp) (f : String) (args : List Val) : Option Val := do
  let d ← prev.prog.lookup f
  if d.params.length != args.length then none
  else runBodyWith prev (d.params.zip args) d.body

def applyStep (prev : Interp) : Val → List Val → Option Val
  | .fn ps body cap, args =>
    if ps.length != args.length then none
    else runBodyWith prev (cap ++ ps.zip args) body
  | _, _ => none

/-- Loop step: one iteration through `prev.block`; a further iteration
goes through `prev.stmt` on the same `.loop`, spending another fuel level. -/
def stmtStep (prev : Interp) (env : Env) : Stmt → Option Flow
  | .let_ n e => do some (.next ((n, ← prev.expr env e) :: env))
  | .var_ n e => do some (.next ((n, ← prev.expr env e) :: env))
  | .declare n => some (.next ((n, .undef) :: env))
  | .assign ts => do
    let vs ← evalFieldArgs prev.expr env ts
    some (.next (← assignAll env vs))
  | .if_ c t e => do
    match ← prev.expr env c with
    | .bool true => some (trimScope env (← prev.block env t))
    | .bool false => some (trimScope env (← prev.block env e))
    | _ => none
  | .match_ scrut arms => do
    let (ctor, fs) ← ctorOf (← prev.expr env scrut)
    match arms.find? (fun a => a.1 == ctor) with
    | none => none
    | some (_, binds, body) =>
      let rec bindAll : Env → List (String × String) → Option Env
        | env', [] => some env'
        | env', (fld, loc) :: rest => do
          let v ← fs.lookup fld
          bindAll ((loc, v) :: env') rest
      let env' ← bindAll env binds
      some (trimScope env (← prev.block env' body))
  | .loop body => do
    match ← prev.block env body with
    | .ret v => some (.ret v)
    | .next e | .cont e => prev.stmt e (.loop body)
  | .continue_ => some (.cont env)
  | .return_ e => do some (.ret (← prev.expr env e))

def blockStep (prev : Interp) (env : Env) : List Stmt → Option Flow
  | [] => some (.next env)
  | s :: rest => do
    match ← prev.stmt env s with
    | .next env' => prev.block env' rest
    | fl => some fl

/-- The bundled interpreter at a fuel budget. Structural recursion on
`fuel` only: every other recursion is on a list, or is already packaged
in `prev`. No `partial`, no `termination_by` needed. -/
def interp (prog : Prog) : Nat → Interp
  | 0 => { expr := fun _ _ => none, block := fun _ _ => none, stmt := fun _ _ => none,
           call := fun _ _ => none, applyFn := fun _ _ => none, prog }
  | n + 1 =>
    let prev := interp prog n
    { expr := exprStep prev, block := blockStep prev, stmt := stmtStep prev,
      call := callStep prev, applyFn := applyStep prev, prog }

def evalCall (prog : Prog) (fuel : Nat) (f : String) (args : List Val) : Option Val :=
  (interp prog fuel).call f args

/-! ### Tests (expected values are Lean's own, by `#eval` on the source-level
functions they mirror; see the proposal for the commands) -/

def sumProg : Prog :=
  [("sumList", { params := ["xs"], body := [
      .match_ (.var "xs")
        [("nil", [], [.return_ (.natLit 0)]),
         ("cons", [("head", "x"), ("tail", "xs")],
           [.return_ (.prim .natAdd [.var "x", .call "sumList" [.var "xs"]])])] ] })]

def loopProg : Prog :=
  [("count3", { params := [], body := [
      .var_ "acc" (.natLit 0),
      .var_ "i" (.natLit 0),
      .loop [
        .if_ (.prim .natEq [.var "i", .natLit 3])
          [.return_ (.var "acc")] [],
        .assign [("acc", .prim .natAdd [.var "acc", .var "i"])],
        .assign [("i", .prim .natAdd [.var "i", .natLit 1])],
        .continue_],
      .return_ (.var "acc") ] })]

def hoProg : Prog :=
  [("main", { params := [], body := [
      .return_ (.prim .listMap [
        .lambda ["n"] [.return_ (.prim .natAdd [.var "n", .natLit 1])],
        .prim .listCons [.natLit 1, .prim .listCons [.natLit 2, .prim .listNil []]]]) ] }),
   ("foldMain", { params := [], body := [
      .return_ (.prim .listFoldl [
        .lambda ["a", "x"] [.return_ (.prim .natAdd [.var "a", .var "x"])],
        .natLit 100,
        .prim .listCons [.natLit 1, .prim .listCons [.natLit 2, .prim .listNil []]]]) ] })]

-- sumList [1,2,3] = 6 at fuel 100, none at fuel 1
example : evalCall sumProg 100 "sumList" [.list [.nat 1, .nat 2, .nat 3]] = some (.nat 6) := rfl
example : evalCall sumProg 1 "sumList" [.list [.nat 1]] = none := rfl
-- loop with mutable vars: 0+1+2 = 3
example : evalCall loopProg 100 "count3" [] = some (.nat 3) := rfl
-- higher-order prims call back through applyFn of the previous level
example : evalCall hoProg 100 "main" [] = some (.list [.nat 2, .nat 3]) := rfl
example : evalCall hoProg 100 "foldMain" [] = some (.nat 103) := rfl
-- float prim
example : (interp [] 3).expr [] (.prim .floatAdd [.floatLit 1.5, .floatLit 2.25]) = some (.float (1.5 + 2.25)) := rfl

/-
Fuel monotonicity (the next lemma, stated here in a comment because the
spike does not prove it): `interp prog n` succeeding at budget `n`
implies the same result at any `m \u2265 n`. `interp` is now defined
without `partial`, so the statement typechecks as a `theorem` skeleton;
proving it needs a simultaneous induction over the five bundled fields
(expr/block/stmt/call/applyFn) -- sketched in the proposal, est. days.
-/

end Spike0
