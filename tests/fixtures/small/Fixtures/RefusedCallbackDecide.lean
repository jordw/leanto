import Leanto
/-! What `decide` decides, with a call of a host's function in it: refused where the call runs twice, and where Lean may call the host
another number of times, or in another order, than the generated code would. -/
namespace Small.Fixtures.RefusedCallbackDecide

@[leanto] def both (f : Nat → Nat) (a : Nat) : Bool := decide (3 ≤ f a ∧ f a ≤ 5)
@[leanto] def beside (f : Nat → Nat) (a : Nat) : Bool := decide (3 ≤ f a) && decide (f a ≤ 5)

/-! What decides it is the project's own, and the call is in there. -/
@[instance_reducible] def atLeast (f : Nat → Nat) (a : Nat) : Decidable (3 ≤ f a) := Nat.decLe 3 (f a)
@[leanto] def twice (f : Nat → Nat) (a : Nat) : Bool := @decide (3 ≤ f a) (atLeast f a) && @decide (3 ≤ f a) (atLeast f a)
@[leanto] def andCall (f : Nat → Nat) (a : Nat) : Bool := @decide (3 ≤ f a) (atLeast f a) && f a == 7
@[instance_reducible] def more (f : Nat → Nat) (a x y : Nat) : Decidable (x = y) := if f (a + 1) = 0 then inferInstance else Nat.decEq x y
@[leanto] def another (f : Nat → Nat) (a : Nat) : Bool := @decide (f a = 3) (more f a (f a) 3)

/-! Decided by a proof: Lean calls nothing. -/
@[leanto] def proved (f : Nat → Nat) (a : Nat) : Bool := @decide (0 ≤ f a) (.isTrue (Nat.zero_le _))
@[leanto] def provedIff (f : Nat → Nat) (a : Nat) : Bool :=
  @decide (0 ≤ f a) (decidable_of_iff True ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩)

@[leanto] def turned (f : Nat → Nat) (a b : Nat) : Bool := @decide (f a = f b) (decidable_of_iff (f b = f a) eq_comm)

/-! One call under two names, and a `+` that computes its right side first. -/
@[leanto] def renamed (f : Nat → Nat) (a : Nat) : Bool := let c := a; decide (f a ≤ 3 ∧ f c ≤ 5)
structure W where
  n : Nat
deriving DecidableEq
instance : Add W := ⟨fun a b => ⟨b.n + a.n⟩⟩
@[leanto] def sum (f : Nat → Nat) (a b : Nat) : Bool := decide (W.mk (f a) + W.mk (f b) = W.mk 5)

/-! Lean makes both calls of a pair, then compares; the others are generated with the sides turned, or with one written twice. -/
@[leanto] def pair (f : Nat → Nat) (a b : Nat) : Bool := decide ((f a, f b) = (3, 4))
@[leanto] def strings (f : Nat → String) (a b : Nat) : Bool := decide (f a ≤ f b)
abbrev Name := String
@[leanto] def names (f : Nat → Name) (a b : Nat) : Bool := decide (f a ≤ f b)
@[leanto] def least (f : Nat → Nat) (a b : Nat) : Bool := decide (min (f a) b ≤ 2)

end Small.Fixtures.RefusedCallbackDecide
