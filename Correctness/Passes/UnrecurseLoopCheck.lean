import Correctness.Passes.UnrecurseLoop
import Leanto.Unrecurse

/-!
# The shape `Lin` against the real pass

`unrecurse_lin` is about the body `Lin.coreBody`. That the pass builds that body is
checked here, by running it, on `triangle` (`if n = 0 then 0 else n + triangle (n - 1)`)
and on a function that saves its parameter and adds a constant on the other side
(`if n = 0 then 1 else triangle2 (n - 1) + n`). It is a test, not a proof: the pass is
not proved to produce the shape on every input (see `docs/findings.md`).
-/

namespace Correctness.Passes

open Leanto.IR

/-- The statements as JSON, to compare them (`Stmt` has no `BEq`). -/
def bodyJson (b : List Stmt) : List String := b.map fun s => (Stmt.toJson s).compress

private def lit (n : Nat) : Expr := .lit (.nat n)

/-- `triangle n = if n = 0 then 0 else n + triangle (n - 1)`. -/
def triFd : FnDecl :=
  { name := `triangle, typeParams := [], params := [("n", .nat)], ret := .nat,
    body := [.if_ (.prim .nat_eq [.var "n", lit 0]) [.return_ (lit 0)]
      [.return_ (.prim .nat_add [.var "n", .call `triangle [.prim .nat_sub [.var "n", lit 1]]])]] }

def triLin : Lin :=
  { fd := triFd, c := .prim .nat_eq [.var "n", lit 0], b := lit 0, op := .nat_add,
    pre := [.var "n"], post := [], args := [.prim .nat_sub [.var "n", lit 1]],
    v := "n", tyv := .nat, rv := "r", D := "depth", SK := "nStack", RES := "result",
    v' := "n2", rv' := "r2" }

-- The original body is the shape's.
#guard bodyJson triFd.body == bodyJson triLin.origBody

-- The pass's output is the statements of `Lin.coreBody`.
#guard ((Leanto.IR.unrecurse triFd {}).map (bodyJson ·.body)) == some (bodyJson triLin.coreBody)

/-- `triangle2 (n - 1) + n`, with the call on the left. -/
def tri2Fd : FnDecl :=
  { name := `triangle2, typeParams := [], params := [("n", .nat)], ret := .nat,
    body := [.if_ (.prim .nat_eq [.var "n", lit 0]) [.return_ (lit 1)]
      [.return_ (.prim .nat_add [.call `triangle2 [.prim .nat_sub [.var "n", lit 1]], .var "n"])]] }

def tri2Lin : Lin :=
  { fd := tri2Fd, c := .prim .nat_eq [.var "n", lit 0], b := lit 1, op := .nat_add,
    pre := [], post := [.var "n"], args := [.prim .nat_sub [.var "n", lit 1]],
    v := "n", tyv := .nat, rv := "r", D := "depth", SK := "nStack", RES := "result",
    v' := "n2", rv' := "r2" }

#guard bodyJson tri2Fd.body == bodyJson tri2Lin.origBody
#guard ((Leanto.IR.unrecurse tri2Fd {}).map (bodyJson ·.body)) == some (bodyJson tri2Lin.coreBody)

/-- The well-formedness hypotheses hold for `triangle`. -/
theorem triLin_wf : triLin.WF := by
  have hl : ∀ (n : Nat), SimpleOn (· ∈ triLin.names) (.lit (.nat n)) := fun n => .lit _
  have hn : SimpleOn (· ∈ triLin.names) (.var "n") := .var _ (by simp [Lin.names, triLin, triFd])
  refine ⟨by simp [Lin.names, triLin, triFd], by simp [Lin.names, triLin, triFd], by simp [triLin, triFd],
    by simp [Lin.names, triLin, triFd], by simp [Lin.names, triLin, triFd],
    by simp [Lin.names, triLin, triFd], by simp [Lin.names, triLin, triFd],
    by simp [triLin], ?_, hl 0, ?_, ?_, by simp [triLin, Lin.names, triFd]⟩
  · exact .prim _ _ (by intro a ha; simp [triLin] at ha; rcases ha with rfl | rfl; exact hn; exact hl 0)
  · intro a ha
    simp [triLin] at ha
    subst ha
    exact .prim _ _ (by intro a ha; simp at ha; rcases ha with rfl | rfl; exact hn; exact hl 1)
  · intro a ha
    simp [triLin] at ha
    subst ha
    exact .var _ rfl

end Correctness.Passes
