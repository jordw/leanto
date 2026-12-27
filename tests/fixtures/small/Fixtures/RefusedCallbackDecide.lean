import Leanto
/-! Conditions that have a call of a host's function in them and that Lean decides with another number of calls than the condition
shows: refused. -/
namespace Small.Fixtures.RefusedCallbackDecide

@[leanto] def both (f : Nat → Nat) (a : Nat) : Bool := decide (3 ≤ f a ∧ f a ≤ 5)
@[leanto] def beside (f : Nat → Nat) (a : Nat) : Bool := decide (3 ≤ f a) && decide (f a ≤ 5)

/-! What decides it is the project's own, and the call is in there. -/
@[instance_reducible] def atLeast (f : Nat → Nat) (a : Nat) : Decidable (3 ≤ f a) := Nat.decLe 3 (f a)
@[leanto] def twice (f : Nat → Nat) (a : Nat) : Bool := @decide (3 ≤ f a) (atLeast f a) && @decide (3 ≤ f a) (atLeast f a)
@[leanto] def twiceIf (f : Nat → Nat) (a : Nat) : Nat :=
  (if @decide (3 ≤ f a) (atLeast f a) then 1 else 2) + (if @decide (3 ≤ f a) (atLeast f a) then 3 else 4)
@[leanto] def andCall (f : Nat → Nat) (a : Nat) : Bool := @decide (3 ≤ f a) (atLeast f a) && f a == 7
@[leanto] def inLoop (f : Nat → Nat) (a : Nat) (xs : List Nat) : List Nat := xs.filter fun x => @decide (3 ≤ f a) (atLeast f a) || x == 2

/-! Decided by a proof: Lean calls nothing. -/
@[leanto] def proved (f : Nat → Nat) (a : Nat) : Bool := @decide (0 ≤ f a) (.isTrue (Nat.zero_le _))
@[leanto] def provedIf (f : Nat → Nat) (a : Nat) : Nat := @ite _ (0 ≤ f a) (.isTrue (Nat.zero_le _)) 1 2
@[leanto] def provedIff (f : Nat → Nat) (a : Nat) : Bool :=
  @decide (0 ≤ f a) (decidable_of_iff True ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩)

/-! A pair: Lean makes both calls, and then compares. -/
@[leanto] def pair (f : Nat → Nat) (a b : Nat) : Bool := decide ((f a, f b) = (3, 4))
@[leanto] def pairIf (f : Nat → Nat) (a b : Nat) : Nat := if (a, f b) = (3, 4) then 1 else 2

/-! The same calls twice, through a function that is handed the host's. -/
def next (f : Nat → Nat) (a : Nat) : Nat := f a + 1
@[leanto] def helper (f : Nat → Nat) (a : Nat) : Nat := next f a + next f a
@[leanto] def maps (f : Nat → Nat) (xs : List Nat) : Nat := (xs.map f).length + (xs.map f).length

end Small.Fixtures.RefusedCallbackDecide
