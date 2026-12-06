import Leanto

/-! The worked example of docs/guide.md, "Checking state you load against
a proof's premise": a `Bool` check, `wellFormed`, proved to imply the
premise (`Consistent`) of the guarantee `record_consistent`, which the host
runs on state it decodes; and the same through `decide` when the premise
is decidable. Building it checks the proofs; generating it in every
language checks that both checks translate. -/

namespace Fixtures.WellFormed

/-- Amounts recorded, newest first, and their running total. -/
@[leanto] structure Ledger where
  entries : List Nat
  total : Nat

/-- What the guarantee below assumes: the total is the sum. -/
def Consistent (l : Ledger) : Prop := l.total = l.entries.sum

@[leanto] def record (l : Ledger) (amount : Nat) : Ledger :=
  { entries := amount :: l.entries, total := l.total + amount }

/-- The guarantee: `record` keeps a consistent ledger consistent. It says
nothing about a ledger that was not consistent to begin with, such as one
decoded from JSON someone edited. -/
theorem record_consistent (l : Ledger) (a : Nat) (h : Consistent l) :
    Consistent (record l a) := by
  simp only [Consistent, record, List.sum_cons] at *
  omega

/-- The check the host runs on a decoded ledger. -/
@[leanto] def wellFormed (l : Ledger) : Bool := l.total == l.entries.sum

/-- What makes the check worth running: it passes only on ledgers the
guarantee covers. -/
theorem wellFormed_sound (l : Ledger) (h : wellFormed l = true) : Consistent l := by
  simpa [wellFormed, Consistent] using h

/-! When the premise is decidable, `decide` writes the check and
`of_decide_eq_true` is its soundness proof. -/

instance (l : Ledger) : Decidable (Consistent l) := inferInstanceAs (Decidable (_ = _))

@[leanto] def wellFormed' (l : Ledger) : Bool := decide (Consistent l)

theorem wellFormed'_sound (l : Ledger) (h : wellFormed' l = true) : Consistent l :=
  of_decide_eq_true h

end Fixtures.WellFormed
