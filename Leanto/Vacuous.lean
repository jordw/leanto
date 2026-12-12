import Lean

/-!
# Vacuous specs (a warning, not an error)

A spec can be proved and still say nothing about the function it names:
`∀ n, f n = f n` is proved by `rfl`, `True` is proved by `trivial`, and
`f n = 3 → f n = 3` is proved by `id`. `--require-spec` counted those as
proofs of `f` (docs/findings.md, 2026-12-11); this module finds them.

The statement is read as an `Expr`, not as text: its leading binders are
introduced as local hypotheses, and the conclusion (what is left) is
checked for three shapes:

* `True`;
* a reflexive relation (`=`, `HEq`, `↔`, `≤`, `≥`) whose two sides are the
  same expression (structurally, after the binders are instantiated);
* a conclusion that is one of the statement's own hypotheses (`P → P`).

Only those three are flagged. Anything else, including `f n = g n` for a
`g` other than `f`, is not: a spec that merely looks like a tautology is
not one, and a false warning would teach people to ignore the real ones.
-/

namespace Leanto.Vacuous

open Lean Meta

/-- A short rendering of `e` for a message (one line). -/
def showExpr (e : Expr) : MetaM String := do
  return ((toString (← ppExpr e)).replace "\n" " ").trimAscii.toString

/-- Why the statement `value` (a spec's definition body, a `Prop`) says
nothing, or `none` when no vacuous shape applies. -/
def reason (value : Expr) : MetaM (Option String) :=
  forallTelescope value fun xs body => do
    let body ← instantiateMVars body
    if body.isConstOf ``True then
      return some "its statement is `True`"
    let sides : Option (Expr × Expr) := match body.getAppFnArgs with
      | (``Eq, #[_, a, b]) => some (a, b)
      | (``HEq, #[_, a, _, b]) => some (a, b)
      | (``Iff, #[a, b]) => some (a, b)
      | (``LE.le, #[_, _, a, b]) => some (a, b)
      | (``GE.ge, #[_, _, a, b]) => some (a, b)
      | _ => none
    if let some (a, b) := sides then
      if a == b then
        return some s!"`{← showExpr body}` relates a term to itself"
    for x in xs do
      if (← inferType x) == body then
        return some s!"its conclusion `{← showExpr body}` is one of its own hypotheses"
    return none

end Leanto.Vacuous
