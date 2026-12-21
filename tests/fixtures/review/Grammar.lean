import Leanto.Specs
set_option linter.unusedVariables false

/-!
# Grammar cases for `leanto review`

The renderer reads a curried implication `A → B → C` as "if A and B, then C",
groups consecutive binders of one type, and writes one sentence when it fits.
Each simplification here is next to the statements it must stay different
from: `A → B → C` against `(A → B) → C` and `(A ∧ B) → C`, grouped binders
against binders of other types between them, `∃ a b` (chosen together)
against `∃ a, ∀ c, ∃ b` (b may depend on c), and the layouts at the line
width. Most are false and marked `@[leanto_unproved]`; the English is in
`tests/review/golden/grammar.*` and `tests/review/check.py --grammar`
checks that statements differing in Lean read differently.
-/

namespace ReviewGrammar

structure Pt where
  x : Nat
  y : Nat

def sized (n : Nat) (_h : n > 0) : Nat := n

def anAdequatelyLongPredicateName (n : Nat) (m : Nat) : Prop := n ≤ m
def anotherAdequatelyLongPredicateName (n : Nat) (m : Nat) : Prop := n ≥ m
def yetAnotherAdequatelyLongPredicateName (n : Nat) (m : Nat) : Prop := n = m

namespace Spec

/-! Curried implications, and what they must not be mistaken for. -/
@[leanto_unproved] def curry2 : Prop := ∀ a b c : Nat, a < b → b < c → a < c
@[leanto_unproved] def curry2Right : Prop := ∀ a b c : Nat, a < b → (b < c → a < c)
@[leanto_unproved] def curry3 : Prop := ∀ a b c d : Nat, a < b → b < c → c < d → a < d
@[leanto_unproved] def leftNested : Prop := ∀ a b c : Nat, (a < b → b < c) → a < c
@[leanto_unproved] def leftNestedChain : Prop := ∀ a b c d : Nat, (a < b → b < c) → c < d → a < d
@[leanto_unproved] def rightNestedChain : Prop := ∀ a b c d : Nat, a < b → (b < c → c < d) → a < d
@[leanto_unproved] def hypAnd : Prop := ∀ a b c : Nat, (a < b ∧ b < c) → a < c
@[leanto_unproved] def hypOr : Prop := ∀ a b c : Nat, (a < b ∨ b < c) → a < c
@[leanto_unproved] def hypAndThenMore : Prop := ∀ a b c d : Nat, (a < b ∧ b < c) → c < d → a < d
@[leanto_unproved] def hypIff : Prop := ∀ a b c : Nat, (a < b ↔ b < c) → a < c
@[leanto_unproved] def hypForall : Prop := ∀ a : Nat, (∀ b : Nat, b ≤ a) → a < 5
@[leanto_unproved] def hypNot : Prop := ∀ a b : Nat, ¬ a < b → b ≤ a
@[leanto_unproved] def notHypChain : Prop := ∀ a b : Nat, ¬ (a < b → b ≤ a)
@[leanto_unproved] def conclAnd : Prop := ∀ a b c : Nat, a < b → b < c → (a < c ∧ a < 9)
@[leanto_unproved] def andOfImps : Prop := ∀ a b c : Nat, (a < b → b < c) ∧ a < 9
@[leanto_unproved] def conclIff : Prop := ∀ a b c : Nat, a < b → (b < c ↔ a < c)
@[leanto_unproved] def conclOr : Prop := ∀ a b c : Nat, a < b → b < c → (a < c ∨ a < 9)
@[leanto_unproved] def orOfImp : Prop := ∀ a b c : Nat, (a < b → b < c) ∨ a < 9
@[leanto_unproved] def conclForall : Prop := ∀ a : Nat, a < 5 → ∀ b : Nat, b ≤ a
@[leanto_unproved] def sameHypTwice : Prop := ∀ a : Nat, a < 5 → a < 5 → a < 6
@[leanto_unproved] def namedFirst : Prop := ∀ (n : Nat) (h : n > 0), n < 5 → sized n h < 6
@[leanto_unproved] def namedLast : Prop := ∀ (n : Nat), n < 5 → ∀ (h : n > 0), sized n h < 6

/-! Binders: runs of one type, and types that interrupt a run. -/
@[leanto_unproved] def bindersNat2 : Prop := ∀ p q : Nat, p ≤ q
@[leanto_unproved] def bindersNat3 : Prop := ∀ p q r : Nat, p ≤ q ∧ q ≤ r
@[leanto_unproved] def bindersMixed : Prop := ∀ (a : Nat) (s : String) (b : Nat), a ≤ b ∧ s = s
@[leanto_unproved] def bindersMixedRuns : Prop := ∀ (a b : Nat) (s t : String) (c : Nat), a ≤ c ∧ s = t ∧ b ≤ c
@[leanto_unproved] def bindersNatInt : Prop := ∀ (a : Nat) (b : Int), (a : Int) ≤ b
@[leanto_unproved] def bindersNamed : Prop := ∀ u v : Pt, u.x ≤ v.y
@[leanto_unproved] def bindersLists : Prop := ∀ l m : List Nat, l.length ≤ m.length
@[leanto_unproved] def bindersListsOfNamed : Prop := ∀ l : List Pt, l.length ≥ 0
@[leanto_unproved] def bindersShadow : Prop := ∀ x : Nat, ∀ x : Nat, x ≤ x
@[leanto_unproved] def bindersStrings : Prop := ∀ (flag userId : String) (p q : Nat), flag = userId → p ≤ q
@[leanto_unproved] def bindersSwapped : Prop := ∀ (p q : Nat) (flag userId : String), flag = userId → p ≤ q

/-! Existentials: chosen together, or one after another. -/
@[leanto_unproved] def exPair : Prop := ∃ a b : Nat, a < b
@[leanto_unproved] def exPairSeparate : Prop := ∃ a : Nat, ∃ s : String, ∃ b : Nat, a < b ∧ s = s
@[leanto_unproved] def exAfterForall : Prop := ∀ x : Nat, ∃ a b : Nat, a + b = x
@[leanto_unproved] def exAroundForall : Prop := ∃ a : Nat, ∀ c : Nat, ∃ b : Nat, a + b ≤ c
@[leanto_unproved] def exPairThenForall : Prop := ∃ a b : Nat, ∀ c : Nat, a + b ≤ c
@[leanto_unproved] def forallThenExPair : Prop := ∀ c : Nat, ∃ a b : Nat, a + b ≤ c
@[leanto_unproved] def exTriple : Prop := ∃ a b c : Nat, a < b ∧ b < c
@[leanto_unproved] def exNamed : Prop := ∃ u v : Pt, u.x < v.x

/-! One sentence when it fits, and the layout when it does not. -/
@[leanto_unproved] def fitsOneSentence : Prop := ∀ a b : Nat, a ≤ b → b ≤ a + 1
@[leanto_unproved] def tooLongConclusion : Prop :=
  ∀ a b : Nat, a ≤ b →
    (anAdequatelyLongPredicateName a b ∧ anotherAdequatelyLongPredicateName a b ∧
      yetAnotherAdequatelyLongPredicateName a b)
@[leanto_unproved] def tooLongHypotheses : Prop :=
  ∀ a b : Nat, anAdequatelyLongPredicateName a b → anotherAdequatelyLongPredicateName a b →
    yetAnotherAdequatelyLongPredicateName a b → anAdequatelyLongPredicateName b a →
    anotherAdequatelyLongPredicateName b a → a = b
@[leanto_unproved] def tooLongOneHypothesis : Prop :=
  ∀ a b : Nat, (anAdequatelyLongPredicateName a b ∨ anotherAdequatelyLongPredicateName a b ∨
      yetAnotherAdequatelyLongPredicateName a b ∨ anAdequatelyLongPredicateName b a) → a = b
@[leanto_unproved] def tooLongBoth : Prop :=
  ∀ a b : Nat, anAdequatelyLongPredicateName a b → anotherAdequatelyLongPredicateName a b →
    (yetAnotherAdequatelyLongPredicateName a b ∨ anAdequatelyLongPredicateName b a ∨
      anotherAdequatelyLongPredicateName b a ∨ yetAnotherAdequatelyLongPredicateName b a ∨ a = b)
