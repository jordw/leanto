import Leanto.IR

/-!
# Simplifying Core IR

The passes `Lower` runs on each function it lowers (`lowerFnAt`,
Leanto/Lower/Driver.lean): `inlineTemps`, `simpBool`, `inlineTemps` again,
then `dropDead`. They build on IR.lean's use counts and substitution.

Every function here is structural (no `partial`): Correctness/Passes/Simplify.lean
proves the passes preserve meaning, which needs their definitions to unfold.
-/

namespace Leanto.IR

/-! ## Inlining single-use temporaries

LCNF names every intermediate value. A compiler temporary (`_x.35`) used
exactly once is substituted into its use, which turns `let t1 = a * b; let
t2 = acc + t1; return t2` into `return acc + a * b`. Values are pure, so this
never changes meaning; a use inside a lambda counts as many uses, so work is
never moved into a function that may run repeatedly. -/

mutual
/-- Temporaries bound to a literal (free to duplicate), added to `acc`. -/
def literalLetsB (acc : Std.HashSet String) : List Stmt → Std.HashSet String
  | [] => acc
  | st :: rest => literalLetsB (literalLetsS acc st) rest

def literalLetsS (acc : Std.HashSet String) : Stmt → Std.HashSet String
  | .let_ n _ (.lit _) => acc.insert n
  | .let_ _ _ (.lambda _ _ b) => literalLetsB acc b
  | .match_ _ _ arms d =>
    let acc := literalLetsArms acc arms
    match d with | some b => literalLetsB acc b | none => acc
  | .if_ _ t e => literalLetsB (literalLetsB acc t) e
  | .loop b => literalLetsB acc b
  | _ => acc

def literalLetsArms (acc : Std.HashSet String) : List Arm → Std.HashSet String
  | [] => acc
  | .mk _ _ b :: arms => literalLetsArms (literalLetsB acc b) arms
end

/-- Temporaries bound to a literal (free to duplicate). -/
def literalLets (b : List Stmt) (acc : Std.HashSet String := {}) : Std.HashSet String :=
  literalLetsB acc b

/-- Primitives with an effect: they print Lean's panic message. -/
def effectPrims : List IR.Prim := [.panic, .panic_unless]

mutual
/-- Does evaluating `e` have an effect (a panic message)? A lambda is a
value: its body runs when it is called. -/
def hasEffect : Expr → Bool
  | .prim op as => effectPrims.contains op || hasEffectExprs as
  | .call _ as => hasEffectExprs as
  | .apply f as => hasEffect f || hasEffectExprs as
  | .field e _ => hasEffect e
  | .construct _ _ as => hasEffectFields as
  | .var _ | .lit _ | .lambda .. => false

def hasEffectExprs : List Expr → Bool
  | [] => false
  | e :: es => hasEffect e || hasEffectExprs es

def hasEffectFields : List (String × Expr) → Bool
  | [] => false
  | (_, e) :: es => hasEffect e || hasEffectFields es
end

mutual
/-- Is `n` used in `e`, outside lambdas? -/
def usedIn (n : String) : Expr → Bool
  | .var m => m == n
  | .lit _ | .lambda .. => false
  | .call _ as | .prim _ as => usedInExprs n as
  | .apply f as => usedIn n f || usedInExprs n as
  | .field e _ => usedIn n e
  | .construct _ _ as => usedInFields n as

def usedInExprs (n : String) : List Expr → Bool
  | [] => false
  | e :: es => usedIn n e || usedInExprs n es

def usedInFields (n : String) : List (String × Expr) → Bool
  | [] => false
  | (_, e) :: es => usedIn n e || usedInFields n es
end

/-! Temporaries with an effect that may still be inlined: used once, in the
statement right after them (its value, or an `if`'s condition), which has no
effect of its own. The effect then happens at the same point, in the same
order; anywhere else (into a branch, a loop, after another effect) it would
not. -/
mutual
def effectInlinableB (acc : Std.HashSet String) : List Stmt → Std.HashSet String
  | [] => acc
  | st :: rest =>
    let acc := effectInlinableAt acc st rest
    let acc := effectInlinableSub acc st
    effectInlinableB acc rest

/-- The statement `st` (followed by `rest`) as the candidate of its own `let`. -/
def effectInlinableAt (acc : Std.HashSet String) (st : Stmt) (rest : List Stmt) :
    Std.HashSet String :=
  match st, rest with
  | .let_ n _ e, next :: _ =>
    if !hasEffect e then acc else
    let ok := match next with
      | .let_ _ _ e' | .return_ e' | .var_ _ _ e' | .if_ e' .. => usedIn n e' && !hasEffect e'
      | .assign ts => usedInFields n ts && !hasEffectFields ts
      | _ => false
    if ok then acc.insert n else acc
  | _, _ => acc

/-- The blocks nested in `st`. -/
def effectInlinableSub (acc : Std.HashSet String) : Stmt → Std.HashSet String
  | .let_ _ _ (.lambda _ _ b) => effectInlinableB acc b
  | .match_ _ _ arms d =>
    let acc := effectInlinableArms acc arms
    match d with | some b => effectInlinableB acc b | none => acc
  | .if_ _ t e => effectInlinableB (effectInlinableB acc t) e
  | .loop b => effectInlinableB acc b
  | _ => acc

def effectInlinableArms (acc : Std.HashSet String) : List Arm → Std.HashSet String
  | [] => acc
  | .mk _ _ b :: arms => effectInlinableArms (effectInlinableB acc b) arms
end

/-- Temporaries with an effect that may still be inlined, from `acc` (the
default: none). -/
def effectInlinable (b : List Stmt) (acc : Std.HashSet String := {}) : Std.HashSet String :=
  effectInlinableB acc b

mutual
/-- Temporaries bound to a value with an effect, anywhere in `b`. -/
def effectLetsB (acc : Std.HashSet String) : List Stmt → Std.HashSet String
  | [] => acc
  | st :: rest => effectLetsB (effectLetsS acc st) rest

def effectLetsS (acc : Std.HashSet String) : Stmt → Std.HashSet String
  | .let_ n _ e =>
    let acc := if hasEffect e then acc.insert n else acc
    match e with | .lambda _ _ b => effectLetsB acc b | _ => acc
  | .match_ _ _ arms d =>
    let acc := effectLetsArms acc arms
    match d with | some b => effectLetsB acc b | none => acc
  | .if_ _ t e => effectLetsB (effectLetsB acc t) e
  | .loop b => effectLetsB acc b
  | _ => acc

def effectLetsArms (acc : Std.HashSet String) : List Arm → Std.HashSet String
  | [] => acc
  | .mk _ _ b :: arms => effectLetsArms (effectLetsB acc b) arms
end

/-- Temporaries bound to a value with an effect, anywhere in `b`. -/
def effectLets (b : List Stmt) (acc : Std.HashSet String := {}) : Std.HashSet String :=
  effectLetsB acc b

/-! The names an `assign` changes, and the `let`s whose read of one of them
would move past an `assign` to it. Inlining such a `let` moves its read to the
use; if an `assign` to the name lies between, the read sees the new value.
`dropDead` drops a `let` whose name is assigned, which then faults at the
`assign`. Both are guarded by these sets (`useCounts`, `inlineUnsafe`), so the
rules never fire on them. A lambda's body is scanned wherever the lambda is. -/
mutual
/-- The targets of the `assign`s in `b` (including nested blocks and lambdas). -/
def assignedB (acc : Std.HashSet String) : List Stmt → Std.HashSet String
  | [] => acc
  | st :: rest => assignedB (assignedS acc st) rest

def assignedS (acc : Std.HashSet String) : Stmt → Std.HashSet String
  | .assign ts => assignedFields (ts.foldl (fun a (n, _) => a.insert n) acc) ts
  | .let_ _ _ e | .var_ _ _ e | .return_ e => assignedE acc e
  | .match_ sc _ arms d =>
    let acc := assignedArms (assignedE acc sc) arms
    match d with | some b => assignedB acc b | none => acc
  | .if_ c t e => assignedB (assignedB (assignedE acc c) t) e
  | .loop b => assignedB acc b
  | _ => acc

def assignedArms (acc : Std.HashSet String) : List Arm → Std.HashSet String
  | [] => acc
  | .mk _ _ b :: arms => assignedArms (assignedB acc b) arms

def assignedE (acc : Std.HashSet String) : Expr → Std.HashSet String
  | .lambda _ _ b => assignedB acc b
  | .call _ as | .prim _ as => assignedEs acc as
  | .apply f as => assignedEs (assignedE acc f) as
  | .field e _ => assignedE acc e
  | .construct _ _ as => assignedFields acc as
  | .var _ | .lit _ => acc

def assignedEs (acc : Std.HashSet String) : List Expr → Std.HashSet String
  | [] => acc
  | e :: es => assignedEs (assignedE acc e) es

def assignedFields (acc : Std.HashSet String) : List (String × Expr) → Std.HashSet String
  | [] => acc
  | (_, e) :: es => assignedFields (assignedE acc e) es
end

/-- Whether inlining `let n := e` would move its read of a name `e` reads past a
write to that name. The use of `n` is the first statement of `rest` (the
statements after the `let`) that mentions it. A write in a statement before it
moves the read past the write. A write in the use's own statement does too,
unless that statement is a single-target `assign`: its value is evaluated before
the write. -/
def readMovesPastWrite (asg : Std.HashSet String) (n : String) (e : Expr) (rest : List Stmt) : Bool :=
  let reads := asg.toList.filter (fun a => usedIn a e)
  if reads.isEmpty then false else
  match rest.findIdx? (fun st => (countBlock none {} [st]).getD n 0 > 0) with
  | none => false
  | some j =>
    let before := assignedB {} (rest.take j)
    let here := assignedB {} ((rest.drop j).take 1)
    let single := match rest.drop j with | .assign [_] :: _ => true | _ => false
    reads.any (fun a => before.contains a || (here.contains a && !single))

mutual
/-- The `let`s, in `b` and in the blocks nested in it (statements and lambdas),
whose inlining `readMovesPastWrite` refuses. -/
def inlineUnsafeB (asg : Std.HashSet String) (acc : Std.HashSet String) :
    List Stmt → Std.HashSet String
  | [] => acc
  | st :: rest =>
    let acc := match st with
      | .let_ n _ e => if readMovesPastWrite asg n e rest then acc.insert n else acc
      | _ => acc
    inlineUnsafeB asg (inlineUnsafeS asg acc st) rest

def inlineUnsafeS (asg : Std.HashSet String) (acc : Std.HashSet String) : Stmt → Std.HashSet String
  | .let_ _ _ e | .var_ _ _ e | .return_ e => inlineUnsafeE asg acc e
  | .assign ts => inlineUnsafeFields asg acc ts
  | .match_ sc _ arms d =>
    let acc := inlineUnsafeArms asg (inlineUnsafeE asg acc sc) arms
    match d with | some b => inlineUnsafeB asg acc b | none => acc
  | .if_ c t e => inlineUnsafeB asg (inlineUnsafeB asg (inlineUnsafeE asg acc c) t) e
  | .loop b => inlineUnsafeB asg acc b
  | _ => acc

def inlineUnsafeArms (asg : Std.HashSet String) (acc : Std.HashSet String) :
    List Arm → Std.HashSet String
  | [] => acc
  | .mk _ _ b :: arms => inlineUnsafeArms asg (inlineUnsafeB asg acc b) arms

def inlineUnsafeE (asg : Std.HashSet String) (acc : Std.HashSet String) : Expr → Std.HashSet String
  | .lambda _ _ b => inlineUnsafeB asg acc b
  | .call _ as | .prim _ as => inlineUnsafeEs asg acc as
  | .apply f as => inlineUnsafeEs asg (inlineUnsafeE asg acc f) as
  | .field e _ => inlineUnsafeE asg acc e
  | .construct _ _ as => inlineUnsafeFields asg acc as
  | .var _ | .lit _ => acc

def inlineUnsafeEs (asg : Std.HashSet String) (acc : Std.HashSet String) :
    List Expr → Std.HashSet String
  | [] => acc
  | e :: es => inlineUnsafeEs asg (inlineUnsafeE asg acc e) es

def inlineUnsafeFields (asg : Std.HashSet String) (acc : Std.HashSet String) :
    List (String × Expr) → Std.HashSet String
  | [] => acc
  | (_, e) :: es => inlineUnsafeFields asg (inlineUnsafeE asg acc e) es
end

/-- The names a block assigns: an `assign` target anywhere in it. -/
def assignedNames (b : List Stmt) : Std.HashSet String := assignedB {} b

/-- The use counts of `inlineTemps` and `dropDead`: the uses of `countBlock`, and
one more for each name the block assigns, so that a `let` of such a name is
neither inlined nor dropped. -/
def useCounts (b : List Stmt) : Std.HashMap String Nat :=
  (assignedNames b).fold (init := countBlock none {} b) fun m a => m.insert a (m.getD a 0 + 1)

/-- The `let`s of `b` that must not be inlined: `readMovesPastWrite` says the
read would move past a write. Nothing is refused when the block assigns nothing. -/
def inlineUnsafe (b : List Stmt) : Std.HashSet String :=
  let asg := assignedNames b
  if asg.isEmpty then {} else inlineUnsafeB asg {} b

/-- Inline the temporaries in `temps` that are used exactly once, or bound to
a literal. One with an effect (`panic`) only where that keeps the effect in
place (`effectInlinable`): Lean prints a panic's message when it evaluates
it, so moving it into a branch, or past another one, would change the
output. -/
def inlineTemps (temps : Std.HashSet String) (body : List Stmt) : List Stmt :=
  let counts := useCounts body
  let lits := literalLets body
  let eff := effectLets body
  let effOk := effectInlinable body
  let blocked := inlineUnsafe body
  let inl := temps.fold (init := {}) fun acc n =>
    if (counts.getD n 0 == 1 || lits.contains n) && (!eff.contains n || effOk.contains n) && !blocked.contains n then acc.insert n
    else acc
  substBlock inl {} body

mutual
def dropDeadBlock (counts : Std.HashMap String Nat) : List Stmt → List Stmt
  -- (a `let` with an effect stays: Lean prints a panic's message even when
  -- its value is not used)
  | [] => []
  | .let_ n t e :: rest =>
    if counts.contains n || hasEffect e then .let_ n t (dropDeadExpr counts e) :: dropDeadBlock counts rest
    else dropDeadBlock counts rest
  | st :: rest => dropDeadStmt counts st :: dropDeadBlock counts rest

def dropDeadStmt (counts : Std.HashMap String Nat) : Stmt → Stmt
  | .match_ sc ty arms d => .match_ sc ty (dropDeadArms counts arms) (match d with | some b => some (dropDeadBlock counts b) | none => none)
  | .if_ c t e => .if_ c (dropDeadBlock counts t) (dropDeadBlock counts e)
  | .loop b => .loop (dropDeadBlock counts b)
  | .var_ n t e => .var_ n t (dropDeadExpr counts e)
  | .assign ts => .assign (dropDeadFields counts ts)
  | .return_ e => .return_ (dropDeadExpr counts e)
  | st => st

def dropDeadArms (counts : Std.HashMap String Nat) : List Arm → List Arm
  | [] => []
  | .mk c bs b :: arms => .mk c bs (dropDeadBlock counts b) :: dropDeadArms counts arms

def dropDeadFields (counts : Std.HashMap String Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: es => (n, dropDeadExpr counts e) :: dropDeadFields counts es

def dropDeadExpr (counts : Std.HashMap String Nat) : Expr → Expr
  | .lambda ps r b => .lambda ps r (dropDeadBlock counts b)
  | .call f as => .call f (dropDeadExprs counts as)
  | .prim op as => .prim op (dropDeadExprs counts as)
  | .apply f as => .apply (dropDeadExpr counts f) (dropDeadExprs counts as)
  | .construct t c as => .construct t c (dropDeadFields counts as)
  | .field e f => .field (dropDeadExpr counts e) f
  | e => e

def dropDeadExprs (counts : Std.HashMap String Nat) : List Expr → List Expr
  | [] => []
  | e :: es => dropDeadExpr counts e :: dropDeadExprs counts es
end

/-- Up to `n` rounds of `dropDead`, stopping at the first round that drops no
name from the use counts. -/
def dropDeadFuel : Nat → List Stmt → List Stmt
  | 0, body => body
  | n + 1, body =>
    let counts := useCounts body
    let body' := dropDeadBlock counts body
    if (useCounts body').size == counts.size then body' else dropDeadFuel n body'

/-- Drop `let`s whose variable is never used (and whose value has no effect),
until none are left. Each round that does not stop it removes a name from the
use counts, and there are at most `counts.size` such names, so `counts.size + 1`
rounds reach the fixed point. -/
def dropDead (body : List Stmt) : List Stmt :=
  dropDeadFuel ((useCounts body).size + 1) body

mutual
/-- Boolean shapes that LCNF produces from `&&`, `||` (macro-inlined into
`match`) and `if c then true else false`, turned back into operators. Runs
between two `inlineTemps` passes. -/
def simpBool : List Stmt → List Stmt
  | [] => []
  | st :: rest => simpBoolStmt st :: simpBool rest

def simpBoolStmt : Stmt → Stmt
  | .if_ c t e =>
    let c := simpBoolE c
    match c, simpBool t, simpBool e with
    | .var x, [.return_ r], [.return_ (.var y)] => if x == y then .return_ (.prim .bool_and [c, r]) else .if_ c [.return_ r] [.return_ (.var y)]
    | .var x, [.return_ (.var y)], [.return_ r] => if x == y then .return_ (.prim .bool_or [c, r]) else .if_ c [.return_ (.var y)] [.return_ r]
    | _, [.return_ (.lit (.bool true))], [.return_ (.lit (.bool false))] => .return_ c
    | _, [.return_ (.lit (.bool false))], [.return_ (.lit (.bool true))] => .return_ (.prim .bool_not [c])
    | _, t, e => .if_ c t e
  | .match_ sc ty arms d => .match_ (simpBoolE sc) ty (simpBoolArms arms) (match d with | some b => some (simpBool b) | none => none)
  | .loop b => .loop (simpBool b)
  | .let_ n t e => .let_ n t (simpBoolE e)
  | .var_ n t e => .var_ n t (simpBoolE e)
  | .assign ts => .assign (simpBoolFields ts)
  | .return_ e => .return_ (simpBoolE e)
  | st => st

def simpBoolArms : List Arm → List Arm
  | [] => []
  | .mk c bs b :: arms => .mk c bs (simpBool b) :: simpBoolArms arms

def simpBoolFields : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: es => (n, simpBoolE e) :: simpBoolFields es

/-- `simpBool` in the body of every lambda in `e` (`m.any fun x => …`). -/
def simpBoolE : Expr → Expr
  | .lambda ps r b => .lambda ps r (simpBool b)
  | .call f as => .call f (simpBoolExprs as)
  | .prim op as => .prim op (simpBoolExprs as)
  | .apply f as => .apply (simpBoolE f) (simpBoolExprs as)
  | .field e f => .field (simpBoolE e) f
  | .construct t c as => .construct t c (simpBoolFields as)
  | e => e

def simpBoolExprs : List Expr → List Expr
  | [] => []
  | e :: es => simpBoolE e :: simpBoolExprs es
end

end Leanto.IR
