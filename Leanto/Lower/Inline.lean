import Lean
import Leanto.IR
import Leanto.IR.Simplify

/-!
# Lowering: calls, reachability and inlining

IR-to-IR passes `lowerAll` runs on the lowered functions: which functions an
exported one reaches, `==` on enums as `enum_eq`, and small library functions
inlined. They use only the IR. Part of `Leanto.Lower` (Leanto/Lower.lean).
-/

namespace Leanto.Lower

open Lean Compiler LCNF
open Leanto.IR (Ty Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc Refine Invariant)

mutual
partial def callsExpr (acc : NameSet) : IR.Expr → NameSet
  | .call g as => as.foldl callsExpr (acc.insert g)
  | .prim _ as => as.foldl callsExpr acc
  | .apply f as => as.foldl callsExpr (callsExpr acc f)
  | .field e _ => callsExpr acc e
  | .construct _ _ as => as.foldl (fun a (_, e) => callsExpr a e) acc
  | .lambda _ _ b => callsBlock acc b
  | _ => acc

partial def callsBlock (acc : NameSet) (b : List IR.Stmt) : NameSet :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ _ _ e | .var_ _ _ e | .return_ e => callsExpr acc e
    | .assign ts => ts.foldl (fun a (_, e) => callsExpr a e) acc
    | .match_ sc _ arms d =>
      let acc := arms.foldl (fun a (.mk _ _ b) => callsBlock a b) (callsExpr acc sc)
      match d with | some b => callsBlock acc b | none => acc
    | .if_ c t e => callsBlock (callsBlock (callsExpr acc c) t) e
    | .loop b => callsBlock acc b
    | _ => acc
end

/-- The functions of `fns` that an exported one (`root`) reaches by calls. -/
def reachableFns (root : Name → Bool) (fns : Array IR.FnDecl) : Array IR.FnDecl := Id.run do
  let byName : Std.HashMap Name IR.FnDecl := fns.foldl (fun m f => m.insert f.name f) {}
  let mut seen : NameSet := {}
  let mut todo := (fns.filter (root ·.name)).toList.map (·.name)
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some f := byName[n]? then
      todo := (callsBlock {} f.body).toList ++ todo
  return fns.filter (seen.contains ·.name)

/-- Calls of the functions `fs` (each `a == b` on an enum) as `enum_eq`. -/
partial def inlineEnumEq (fs : NameSet) : IR.Expr → IR.Expr
  | .call g [a, b] =>
    if fs.contains g then .prim "enum_eq" [inlineEnumEq fs a, inlineEnumEq fs b]
    else .call g [inlineEnumEq fs a, inlineEnumEq fs b]
  | .call g as => .call g (as.map (inlineEnumEq fs))
  | .prim op as => .prim op (as.map (inlineEnumEq fs))
  | .apply f as => .apply (inlineEnumEq fs f) (as.map (inlineEnumEq fs))
  | .field e x => .field (inlineEnumEq fs e) x
  | .construct ty c as => .construct ty c (as.map fun (n, e) => (n, inlineEnumEq fs e))
  | .lambda ps r b => .lambda ps r (IR.mapExprs (inlineEnumEq fs) b)
  | e => e

/-! ### Small library functions, inlined

A library function whose body is one expression, without structure values
and whose lambdas name none of its type parameters (`Char.isDigit`, `bne`, `Nat.cast`, `instInhabitedNat`, most `Leanto.Impl`
string helpers) is substituted where it is called, so the `Lean` module keeps
only the library code that needs a body of its own. An argument is
substituted when it is a variable or a literal, or when the body uses its
parameter once (every IR expression is pure, so only the amount of work could
change). A few library definitions are also used by what they are:
`instBEqOfDecidableEq d` compares with `d` (and a field of a structure value
is that value), `Nat.cast` through `instNatCastInt`
is `Int.ofNat`, and `Ordering.isLT` and its siblings compare with a
constructor. -/

/-- Uses of `x` in `e`; a lambda counts as many. -/
partial def usesIn (x : String) : IR.Expr → Nat
  | .var n => if n == x then 1 else 0
  | .lit _ => 0
  | .call _ as | .prim _ as => as.foldl (· + usesIn x ·) 0
  | .apply f as => as.foldl (· + usesIn x ·) (usesIn x f)
  | .field e _ => usesIn x e
  | .construct _ _ as => as.foldl (fun n (_, e) => n + usesIn x e) 0
  | .lambda .. => 2

mutual
/-- The names bound inside `e` (lambda parameters and their locals) and the
types its lambdas spell out, or `none` if `e` builds a structure value (whose
type arguments a printer takes from where it is used). -/
partial def innerScope (e : IR.Expr) (acc : List String × List IR.Ty) :
    Option (List String × List IR.Ty) :=
  match e with
  | .lambda ps r b =>
    innerScopeBlock b ((ps.map (·.1)) ++ (IR.boundIn b).toList ++ acc.1, (r :: ps.map (·.2)) ++ acc.2)
  | .call _ as | .prim _ as => as.foldlM (fun a x => innerScope x a) acc
  | .apply f as => do as.foldlM (fun a x => innerScope x a) (← innerScope f acc)
  | .field e _ => innerScope e acc
  | .construct _ _ as => if as.isEmpty then some acc else none
  | _ => some acc

partial def innerScopeBlock (b : List IR.Stmt) (acc : List String × List IR.Ty) :
    Option (List String × List IR.Ty) :=
  b.foldlM (init := acc) fun acc st => match st with
    | .let_ _ t e | .var_ _ t e => innerScope e (acc.1, t :: acc.2)
    | .declare _ t => some (acc.1, t :: acc.2)
    | .return_ e => innerScope e acc
    | .assign ts => ts.foldlM (fun a (_, e) => innerScope e a) acc
    | .match_ sc _ arms d => do
      let acc ← innerScope sc acc
      let acc ← arms.foldlM (fun a (.mk _ _ b) => innerScopeBlock b a) acc
      match d with | some b => innerScopeBlock b acc | none => some acc
    | .if_ c t e => do innerScopeBlock e (← innerScopeBlock t (← innerScope c acc))
    | .loop b => innerScopeBlock b acc
    | _ => some acc
end

/-- Whether `e` has a lambda. -/
partial def hasLambda : IR.Expr → Bool
  | .lambda .. => true
  | .call _ as | .prim _ as => as.any hasLambda
  | .apply f as => hasLambda f || as.any hasLambda
  | .field e _ => hasLambda e
  | .construct _ _ as => as.any (hasLambda ·.2)
  | _ => false

/-- The variables `e` mentions. -/
def varsOf (e : IR.Expr) : List String := (IR.countExpr none {} e).toList.map (·.1)

/-- The body `e` of a function with parameters `ps`, applied to `as`: when
nothing `e` binds inside is a parameter or a variable of an argument (no
capture), and each argument is an atom or its parameter is used once (a use
inside a lambda counts as many). Gives the names `e` binds inside and the
substitution. -/
def betaReduce? (ps : List String) (e : IR.Expr) (as : List IR.Expr) :
    Option (List String × Std.HashMap String IR.Expr) := do
  let atom : IR.Expr → Bool := fun | .var _ | .lit _ => true | _ => false
  unless ps.length == as.length && (ps.zip as).all (fun (p, a) => atom a || usesIn p e == 1) do none
  let (bound, _) ← innerScope e ([], [])
  if !bound.isEmpty then
    let outer := ps ++ as.flatMap varsOf
    if bound.any outer.contains then none
  some (bound, (ps.zip as).foldl (fun m (p, a) => m.insert p a) {})

mutual
/-- `IR.mapExprs` in a monad. -/
partial def mapExprsM {m : Type → Type} [Monad m] (f : IR.Expr → m IR.Expr) :
    List IR.Stmt → m (List IR.Stmt)
  | [] => return []
  | st :: rest => return (← mapStmtM f st) :: (← mapExprsM f rest)

partial def mapStmtM {m : Type → Type} [Monad m] (f : IR.Expr → m IR.Expr) : IR.Stmt → m IR.Stmt
  | .let_ n t e => return .let_ n t (← f e)
  | .var_ n t e => return .var_ n t (← f e)
  | .assign ts => return .assign (← ts.mapM fun (n, e) => do return (n, ← f e))
  | .match_ sc t arms d => do
    let arms ← arms.mapM fun | .mk c bs b => do return IR.Arm.mk c bs (← mapExprsM f b)
    let d ← match d with | some b => some <$> mapExprsM f b | none => pure none
    return .match_ (← f sc) t arms d
  | .if_ c t e => do return .if_ (← f c) (← mapExprsM f t) (← mapExprsM f e)
  | .loop b => return .loop (← mapExprsM f b)
  | .return_ e => return .return_ (← f e)
  | st => return st
end

/-- Inlining in one function, whose local names are the state: every name
stays bound once in a function, as LCNF made it (the printers rely on it). -/
abbrev InlM := StateM (Std.HashSet String)

/-- `e` substituted by `m`, the names it binds inside (`bound`) renamed to
ones the function does not use yet. -/
def instantiate (e : IR.Expr) (bound : List String) (m : Std.HashMap String IR.Expr) : InlM IR.Expr := do
  let mut r : Std.HashMap String String := {}
  for n in bound.eraseDups do
    let mut k := 1
    while (← get).contains s!"{n}_{k}" do k := k + 1
    modify (·.insert s!"{n}_{k}")
    r := r.insert n s!"{n}_{k}"
  let e := if r.isEmpty then e else IR.renameExpr (fun x => r.getD x x) e
  return IR.substExpr {} m e

/-- `Ordering.isLT` and its siblings: `(constructor, negated)`. -/
def orderingTests : List (Name × String × Bool) :=
  [(``Ordering.isLT, "lt", false), (``Ordering.isEq, "eq", false), (``Ordering.isGT, "gt", false),
   (``Ordering.isLE, "gt", true), (``Ordering.isGE, "lt", true), (``Ordering.isNe, "eq", true)]

/-- Inline the library functions `tbl` (parameters and body) in `e`.
`natCastInt` holds the variables bound to `instNatCastInt`, `beqs` those
bound to `instBEqOfDecidableEq d` and their `d` (`beqLets`). -/
partial def inlineLib (tbl : Std.HashMap Name (List String × IR.Expr))
    (natCastInt : Std.HashSet String) (beqs : Std.HashMap String IR.Expr) (fuel : Nat) (e : IR.Expr) :
    InlM IR.Expr := do
  let go := inlineLib tbl natCastInt beqs fuel
  let reduced (r : Option (List String × Std.HashMap String IR.Expr)) (body : IR.Expr) (e : IR.Expr) :
      InlM IR.Expr := do
    match r with
    | some (bound, m) =>
      let r ← instantiate body bound m
      if fuel == 0 then return r else inlineLib tbl natCastInt beqs (fuel - 1) r
    | none => return e
  let again (e : IR.Expr) : InlM IR.Expr :=
    match e with
    | .call g as =>
      match tbl[g]? with
      | some (ps, body) => reduced (betaReduce? ps body as) body e
      | none => return e
    | e => return e
  let root (e : IR.Expr) : InlM IR.Expr :=
    match e with
    | .call ``Nat.cast [inst, x] =>
      match inst with
      | .call ``instNatCastInt [] => return .prim "int_of_nat" [x]
      | .var v => if natCastInt.contains v then return .prim "int_of_nat" [x] else again e
      | _ => again e
    | .call g [o] =>
      match orderingTests.find? (·.1 == g) with
      | some (_, c, neg) =>
        let t := IR.Expr.prim "enum_eq" [o, .construct ``Ordering c []]
        return if neg then .prim "bool_not" [t] else t
      | none => again e
    | .field (.call ``instBEqOfDecidableEq [d]) "beq" => return d
    -- `x.beq a b` with `let x := instBEqOfDecidableEq d` (what `!=` and
    -- `bne` compile to, e.g. in `xs.filter (·.id != id)`): `d a b`, so a
    -- derived or library equality is `a != b`, not a call through a
    -- dictionary (samples/Python F12)
    | .apply (.field (.var x) "beq") as =>
      match beqs[x]? with
      | some (.lambda ps _ [.return_ b]) => reduced (betaReduce? (ps.map (·.1)) b as) b e
      | _ => again e
    -- a field of a dictionary built in place (`BEq.mk fun a b => a == b`)
    | .field (.construct t c fs) f => return (fs.lookup f).getD (.field (.construct t c fs) f)
    | .apply (.lambda ps _ [.return_ b]) as => reduced (betaReduce? (ps.map (·.1)) b as) b e
    | e => again e
  match e with
  | .call g as => root (.call g (← as.mapM go))
  | .prim op as => return IR.peephole op (← as.mapM go)
  | .apply f as => root (.apply (← go f) (← as.mapM go))
  | .field x f => root (.field (← go x) f)
  | .construct t c as => return .construct t c (← as.mapM fun (n, x) => do return (n, ← go x))
  | .lambda ps r b => return .lambda ps r (← mapExprsM go b)
  | e => return e

/-- The variables of `b` bound to `instNatCastInt`. -/
partial def natCastIntLets (b : List IR.Stmt) (acc : Std.HashSet String := {}) : Std.HashSet String :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ n _ (.call ``instNatCastInt []) => acc.insert n
    | .let_ _ _ (.lambda _ _ lb) => natCastIntLets lb acc
    | .match_ _ _ arms d =>
      let acc := arms.foldl (fun a (.mk _ _ b) => natCastIntLets b a) acc
      match d with | some b => natCastIntLets b acc | none => acc
    | .if_ _ t e => natCastIntLets e (natCastIntLets t acc)
    | .loop b => natCastIntLets b acc
    | _ => acc

/-- The variables of `b` bound to `instBEqOfDecidableEq d` or `BEq.mk d` where `d` is a
closed lambda `fun a b => …` (it mentions only its parameters), and their
`d`: substituting it where the variable is applied changes nothing, even in
a loop. -/
partial def beqLetsIR (b : List IR.Stmt) (acc : Std.HashMap String IR.Expr := {}) : Std.HashMap String IR.Expr :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ n _ (.call ``instBEqOfDecidableEq [d@(.lambda ps _ [.return_ body])])
    -- (a dictionary built in place, `BEq.mk fun a b => a == b`: `String`'s)
    | .let_ n _ (.construct _ _ [("beq", d@(.lambda ps _ [.return_ body]))]) =>
      let pns := ps.map (·.1)
      if (varsOf body).all pns.contains && (innerScope body ([], [])).any (·.1.isEmpty) then acc.insert n d
      else acc
    | .let_ _ _ (.lambda _ _ lb) => beqLetsIR lb acc
    | .match_ _ _ arms d =>
      let acc := arms.foldl (fun a (.mk _ _ b) => beqLetsIR b a) acc
      match d with | some b => beqLetsIR b acc | none => acc
    | .if_ _ t e => beqLetsIR e (beqLetsIR t acc)
    | .loop b => beqLetsIR b acc
    | _ => acc

/-- Inline the small library functions (`isLib`) of `fns` everywhere. -/
def inlineSmallLib (isLib : Name → Bool) (fns : Array IR.FnDecl) : Array IR.FnDecl := Id.run do
  let mut fns := fns
  for _ in [0:4] do
    let tbl : Std.HashMap Name (List String × IR.Expr) := fns.foldl (init := {}) fun acc f =>
      match f.body with
      | [.return_ e] =>
        -- not when it calls a private library function: Python's
        -- `_private_…` names cannot be used from another module
        let calls := callsExpr {} e
        -- its lambdas' types must not name its type parameters, which mean
        -- something else where it is called
        let concrete := match innerScope e ([], []) with
          | some (_, tys) => tys.all fun t => f.typeParams.all fun v => !t.mentions v
          | none => false
        if isLib f.name && !f.exported && concrete && !calls.contains f.name &&
            !calls.toList.any isPrivateName then
          acc.insert f.name (f.params.map (·.1), e)
        else acc
      | _ => acc
    fns := fns.map fun f =>
      let nci := natCastIntLets f.body
      let beqs := beqLetsIR f.body
      let names := IR.localsOfBlock (f.params.map (·.1)).toArray f.body
      let body := (mapExprsM (inlineLib tbl nci beqs 8) f.body).run' (Std.HashSet.ofArray names)
      { f with body := IR.dropDead body }
  return fns

end Leanto.Lower
