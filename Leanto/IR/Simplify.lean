import Leanto.IR

/-!
# Simplifying Core IR

The passes `Lower` runs on each function it lowers (`lowerFnAt`,
Leanto/Lower/Driver.lean): `inlineTemps`, `simpBool`, `inlineTemps` again,
then `dropDead`. They build on IR.lean's use counts and substitution.
-/

namespace Leanto.IR

/-! ## Inlining single-use temporaries

LCNF names every intermediate value. A compiler temporary (`_x.35`) used
exactly once is substituted into its use, which turns `let t1 = a * b; let
t2 = acc + t1; return t2` into `return acc + a * b`. Values are pure, so this
never changes meaning; a use inside a lambda counts as many uses, so work is
never moved into a function that may run repeatedly. -/

/-- Temporaries bound to a literal (free to duplicate). -/
partial def literalLets (b : List Stmt) (acc : Std.HashSet String := {}) : Std.HashSet String :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ n _ (.lit _) => acc.insert n
    | .let_ _ _ (.lambda _ _ b) => literalLets b acc
    | .match_ _ _ arms d =>
      let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => literalLets b a) acc
      match d with | some b => literalLets b acc | none => acc
    | .if_ _ t e => literalLets e (literalLets t acc)
    | .loop b => literalLets b acc
    | _ => acc

/-- Primitives with an effect: they print Lean's panic message. -/
def effectPrims : List String := ["panic", "panic_unless"]

/-- Does evaluating `e` have an effect (a panic message)? A lambda is a
value: its body runs when it is called. -/
partial def hasEffect : Expr → Bool
  | .prim op as => effectPrims.contains op || as.any hasEffect
  | .call _ as => as.any hasEffect
  | .apply f as => hasEffect f || as.any hasEffect
  | .field e _ => hasEffect e
  | .construct _ _ as => as.any (hasEffect ·.2)
  | .var _ | .lit _ | .lambda .. => false

/-- Is `n` used in `e`, outside lambdas? -/
partial def usedIn (n : String) : Expr → Bool
  | .var m => m == n
  | .lit _ | .lambda .. => false
  | .call _ as | .prim _ as => as.any (usedIn n)
  | .apply f as => usedIn n f || as.any (usedIn n)
  | .field e _ => usedIn n e
  | .construct _ _ as => as.any (usedIn n ·.2)

/-- Temporaries with an effect that may still be inlined: used once, in the
statement right after them (its value, or an `if`'s condition), which has no
effect of its own. The effect then happens at the same point, in the same
order; anywhere else (into a branch, a loop, after another effect) it would
not. -/
partial def effectInlinable (b : List Stmt) (acc : Std.HashSet String := {}) : Std.HashSet String :=
  match b with
  | [] => acc
  | st :: rest =>
    let acc := match st, rest with
      | .let_ n _ e, next :: _ =>
        if !hasEffect e then acc else
        let ok := match next with
          | .let_ _ _ e' | .return_ e' | .var_ _ _ e' | .if_ e' .. => usedIn n e' && !hasEffect e'
          | .assign ts => ts.any (usedIn n ·.2) && !ts.any (hasEffect ·.2)
          | _ => false
        if ok then acc.insert n else acc
      | _, _ => acc
    let acc := match st with
      | .let_ _ _ (.lambda _ _ b) => effectInlinable b acc
      | .match_ _ _ arms d =>
        let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => effectInlinable b a) acc
        match d with | some b => effectInlinable b acc | none => acc
      | .if_ _ t e => effectInlinable e (effectInlinable t acc)
      | .loop b => effectInlinable b acc
      | _ => acc
    effectInlinable rest acc

/-- Temporaries bound to a value with an effect, anywhere in `b`. -/
partial def effectLets (b : List Stmt) (acc : Std.HashSet String := {}) : Std.HashSet String :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ n _ e =>
      let acc := if hasEffect e then acc.insert n else acc
      match e with | .lambda _ _ b => effectLets b acc | _ => acc
    | .match_ _ _ arms d =>
      let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => effectLets b a) acc
      match d with | some b => effectLets b acc | none => acc
    | .if_ _ t e => effectLets e (effectLets t acc)
    | .loop b => effectLets b acc
    | _ => acc

/-- Inline the temporaries in `temps` that are used exactly once, or bound to
a literal. One with an effect (`panic`) only where that keeps the effect in
place (`effectInlinable`): Lean prints a panic's message when it evaluates
it, so moving it into a branch, or past another one, would change the
output. -/
def inlineTemps (temps : Std.HashSet String) (body : List Stmt) : List Stmt :=
  let counts := countBlock none {} body
  let lits := literalLets body
  let eff := effectLets body
  let effOk := effectInlinable body
  let inl := temps.fold (init := {}) fun acc n =>
    if (counts.getD n 0 == 1 || lits.contains n) && (!eff.contains n || effOk.contains n) then acc.insert n
    else acc
  substBlock inl {} body

mutual
partial def dropDeadBlock (counts : Std.HashMap String Nat) : List Stmt → List Stmt
  | [] => []
  | .let_ n t e :: rest =>
    -- (a `let` with an effect stays: Lean prints a panic's message even when
    -- its value is not used)
    if counts.contains n || hasEffect e then .let_ n t (dropDeadExpr counts e) :: dropDeadBlock counts rest
    else dropDeadBlock counts rest
  | st :: rest =>
    let go := dropDeadBlock counts
    let goE := dropDeadExpr counts
    let st := match st with
      | .match_ sc ty arms d => .match_ sc ty (arms.map fun | .mk c bs b => .mk c bs (go b)) (d.map go)
      | .if_ c t e => .if_ c (go t) (go e)
      | .loop b => .loop (go b)
      | .var_ n t e => .var_ n t (goE e)
      | .assign ts => .assign (ts.map fun (n, e) => (n, goE e))
      | .return_ e => .return_ (goE e)
      | st => st
    st :: go rest

partial def dropDeadExpr (counts : Std.HashMap String Nat) : Expr → Expr
  | .lambda ps r b => .lambda ps r (dropDeadBlock counts b)
  | .call f as => .call f (as.map (dropDeadExpr counts))
  | .prim op as => .prim op (as.map (dropDeadExpr counts))
  | .apply f as => .apply (dropDeadExpr counts f) (as.map (dropDeadExpr counts))
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, dropDeadExpr counts e))
  | .field e f => .field (dropDeadExpr counts e) f
  | e => e
end

/-- Drop `let`s whose variable is never used (and whose value has no effect),
until none are left. -/
partial def dropDead (body : List Stmt) : List Stmt :=
  let counts := countBlock none {} body
  let body' := dropDeadBlock counts body
  if (countBlock none {} body').size == counts.size then body' else dropDead body'

mutual
/-- Boolean shapes that LCNF produces from `&&`, `||` (macro-inlined into
`match`) and `if c then true else false`, turned back into operators. Runs
between two `inlineTemps` passes. -/
partial def simpBool (b : List Stmt) : List Stmt :=
  b.map fun st => match st with
    | .if_ c t e =>
      let c := simpBoolE c
      match c, simpBool t, simpBool e with
      | .var x, [.return_ r], [.return_ (.var y)] => if x == y then .return_ (.prim "bool_and" [c, r]) else .if_ c [.return_ r] [.return_ (.var y)]
      | .var x, [.return_ (.var y)], [.return_ r] => if x == y then .return_ (.prim "bool_or" [c, r]) else .if_ c [.return_ (.var y)] [.return_ r]
      | _, [.return_ (.lit (.bool true))], [.return_ (.lit (.bool false))] => .return_ c
      | _, [.return_ (.lit (.bool false))], [.return_ (.lit (.bool true))] => .return_ (.prim "bool_not" [c])
      | _, t, e => .if_ c t e
    | .match_ sc ty arms d => .match_ (simpBoolE sc) ty (arms.map fun | .mk c bs b => .mk c bs (simpBool b)) (d.map simpBool)
    | .loop b => .loop (simpBool b)
    | .let_ n t e => .let_ n t (simpBoolE e)
    | .var_ n t e => .var_ n t (simpBoolE e)
    | .assign ts => .assign (ts.map fun (n, e) => (n, simpBoolE e))
    | .return_ e => .return_ (simpBoolE e)
    | st => st

/-- `simpBool` in the body of every lambda in `e` (`m.any fun x => …`). -/
partial def simpBoolE : Expr → Expr
  | .lambda ps r b => .lambda ps r (simpBool b)
  | .call f as => .call f (as.map simpBoolE)
  | .prim op as => .prim op (as.map simpBoolE)
  | .apply f as => .apply (simpBoolE f) (as.map simpBoolE)
  | .field e f => .field (simpBoolE e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, simpBoolE e))
  | e => e
end

end Leanto.IR
