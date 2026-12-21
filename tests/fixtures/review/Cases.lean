import Leanto.Specs
set_option linter.unusedVariables false

/-!
# Adversarial cases for `leanto review`

Statements chosen so a wrong or ambiguous English would be visible: reversed
and strict comparisons, nesting of implications, negated `∧`/`∨`, alternating
quantifiers and witnesses, shadowed names, `Bool` against `Prop`, `Nat`
subtraction and division, implicit arguments and coercions, and pieces the
renderer does not read. None is a claim about any real program, and most are
false: they are marked `@[leanto_unproved]` (one is proved, for the status).
`tests/review/run.sh` runs `leanto review` over this module and compares it
with the golden files in `tests/review/golden/`.
-/

namespace Review

def small (n : Nat) : Bool := n < 10
def isEven (n : Nat) : Prop := n % 2 = 0
def price (cents : Nat) (percent : Nat) : Nat := cents * (100 - percent) / 100
def size (n : Nat) (_h : n > 0) : Nat := n
structure Pt where
  x : Nat
  y : Nat
/-- A type with its own order, which is not the numeric one. -/
structure Rank where
  v : Nat
instance : LE Rank := ⟨fun a b => b.v ≤ a.v⟩
instance : Add Rank := ⟨fun a b => ⟨a.v * b.v⟩⟩

namespace Spec

/-! Comparisons: direction and strictness. -/
@[leanto_unproved] def leDir : Prop := ∀ a b : Nat, a ≤ b
@[leanto_unproved] def leReversed : Prop := ∀ a b : Nat, b ≤ a
@[leanto_unproved] def geDir : Prop := ∀ a b : Nat, a ≥ b
@[leanto_unproved] def ltDir : Prop := ∀ a b : Nat, a < b
@[leanto_unproved] def gtDir : Prop := ∀ a b : Nat, a > b
@[leanto_unproved] def neDir : Prop := ∀ a b : Nat, a ≠ b
@[leanto_unproved] def notLe : Prop := ∀ a b : Nat, ¬ a ≤ b
@[leanto_unproved] def intNeg : Prop := ∀ i : Int, i > -3

/-! Nesting of implications. -/
@[leanto_unproved] def impRight : Prop := ∀ p q r : Nat, p ≤ q → (q ≤ r → p ≤ r)
@[leanto_unproved] def impLeft : Prop := ∀ p q r : Nat, (p ≤ q → q ≤ r) → p ≤ r
@[leanto_unproved] def impChain : Prop := ∀ p q r : Nat, p ≤ q → q ≤ r → p ≤ r
@[leanto_unproved] def hypName : Prop := ∀ (n : Nat) (h : n > 0), size n h = n

/-! Negation of `∧` and `∨`. -/
@[leanto_unproved] def notAnd : Prop := ∀ a b : Nat, ¬ (a < 5 ∧ b < 5)
@[leanto_unproved] def andNots : Prop := ∀ a b : Nat, ¬ a < 5 ∧ ¬ b < 5
@[leanto_unproved] def notOr : Prop := ∀ a b : Nat, ¬ (a < 5 ∨ b < 5)
@[leanto_unproved] def orNots : Prop := ∀ a b : Nat, ¬ a < 5 ∨ ¬ b < 5
@[leanto_unproved] def andOrMix : Prop := ∀ a b c : Nat, (a < 5 ∧ b < 5) ∨ c < 5
@[leanto_unproved] def andOrMix2 : Prop := ∀ a b c : Nat, a < 5 ∧ (b < 5 ∨ c < 5)
@[leanto_unproved] def andThree : Prop := ∀ a : Nat, a < 5 ∧ a < 6 ∧ a < 7
@[leanto_unproved] def orThree : Prop := ∀ a : Nat, a < 5 ∨ a < 6 ∨ a < 7
@[leanto_unproved] def iffNested : Prop := ∀ a b : Nat, (a < b ↔ b > a) ↔ (a ≤ b ∨ b ≤ a)
@[leanto_unproved] def trueFalse : Prop := True ∧ ¬ False

/-! Quantifier order and witnesses. -/
@[leanto_unproved] def forallExists : Prop := ∀ x : Nat, ∃ y : Nat, y > x
@[leanto_unproved] def existsForall : Prop := ∃ y : Nat, ∀ x : Nat, y > x
@[leanto_unproved] def altThree : Prop := ∀ x : Nat, ∃ y : Nat, ∀ z : Nat, x + y ≤ z
@[leanto_unproved] def existsForallExists : Prop := ∃ x : Nat, ∀ y : Nat, ∃ z : Nat, x + z = y
@[leanto_unproved] def twoExists : Prop := ∃ a b : Nat, a < b
@[leanto_unproved] def witnessOfX : Prop := ∀ n : Nat, ∃ m : Nat, m = n + 1
@[leanto_unproved] def memExists : Prop := ∀ l : List Nat, l ≠ [] → ∃ x ∈ l, x > 0
@[leanto_unproved] def memForall : Prop := ∀ l : List Nat, ∀ x ∈ l, x > 0

/-! Shadowed names. -/
@[leanto_unproved] def shadowForall : Prop := ∀ x : Nat, ∀ x : Nat, x ≤ x
@[leanto_unproved] def shadowExists : Prop := ∀ x : Nat, ∃ x : Nat, x > 0
@[leanto_unproved] def shadowOuterUse : Prop := ∀ x : Nat, (∃ y : Nat, y > x) → ∀ x : Nat, x ≥ 0

/-! `Bool` against `Prop`. -/
@[leanto_unproved] def boolTrue : Prop := ∀ n : Nat, small n = true
@[leanto_unproved] def boolFalse : Prop := ∀ n : Nat, small n = false
@[leanto_unproved] def boolNeTrue : Prop := ∀ n : Nat, small n ≠ true
@[leanto_unproved] def boolNotTrue : Prop := ∀ n : Nat, ¬ (small n = true)
@[leanto_unproved] def boolImp : Prop := ∀ n : Nat, small n = true → n < 10
@[leanto_unproved] def boolAndFalse : Prop := ∀ a b : Bool, (a && b) = false
@[leanto_unproved] def boolOrTrue : Prop := ∀ a b : Bool, (a || b) = true
@[leanto_unproved] def boolNot : Prop := ∀ a : Bool, (!a) = true
@[leanto_unproved] def boolDecide : Prop := ∀ n : Nat, decide (n < 10) = true
@[leanto_unproved] def boolEqBool : Prop := ∀ a b : Bool, a = b
@[leanto_unproved] def boolBeq : Prop := ∀ a b : Nat, (a == b) = true
@[leanto_unproved] def propNotBool : Prop := ∀ n : Nat, n < 10
@[leanto_unproved] def predApp : Prop := ∀ n : Nat, isEven n → isEven (n + 2)

/-! `Nat` subtraction, division, remainder; `Int`. -/
@[leanto_unproved] def natSub : Prop := ∀ a b : Nat, a - b ≤ a
@[leanto_unproved] def natSubEq : Prop := ∀ a b : Nat, a - b + b = a
@[leanto_unproved] def natDiv : Prop := ∀ a b : Nat, a / b * b ≤ a
@[leanto_unproved] def natMod : Prop := ∀ a b : Nat, a % b < b
@[leanto_unproved] def natPow : Prop := ∀ a : Nat, a ^ 2 ≥ a
@[leanto_unproved] def intSub : Prop := ∀ a b : Int, a - b + b = a
@[leanto_unproved] def intDiv : Prop := ∀ a b : Int, a / b * b ≤ a
@[leanto_unproved] def priceLe : Prop := ∀ cents percent : Nat, price cents percent ≤ cents

/-! Implicit arguments, coercions, structures. -/
@[leanto_unproved] def castLe : Prop := ∀ (n : Nat) (i : Int), (n : Int) ≤ i
@[leanto_unproved] def toNatLe : Prop := ∀ i : Int, i.toNat ≥ i.natAbs
@[leanto_unproved] def listLen : Prop := ∀ l : List Nat, l.length > 0
@[leanto_unproved] def polyLen : Prop := ∀ (α : Type) (l : List α), l.length ≥ 0
@[leanto_unproved] def implicitBinder : Prop := ∀ {α : Type} (l : List α), l = l ++ []
@[leanto_unproved] def fieldAccess : Prop := ∀ p : Pt, p.x ≤ p.y
@[leanto_unproved] def listLit : Prop := ∀ n : Nat, [n, n + 1].length = 2
@[leanto_unproved] def defaultVal : Prop := (default : Nat) = 0
@[leanto_unproved] def rankOrder : Prop := ∀ a b : Rank, a ≤ b
@[leanto_unproved] def rankAdd : Prop := ∀ a b : Rank, a + b = b + a
@[leanto_unproved] def optionNone : Prop := ∀ o : Option Nat, o = none
@[leanto_unproved] def strLen : Prop := ∀ s t : String, (s ++ t).length ≥ s.length
@[leanto_unproved] def localPred : Prop := ∀ (p : Nat → Prop) (n : Nat), p n → p (n + 0)

/-! Pieces the renderer does not read, inside readable statements. -/
@[leanto_unproved] def iteInside : Prop := ∀ x : Nat, (if x > 3 then 1 else 0) ≤ 1
@[leanto_unproved] def lambdaInside : Prop := ∀ l : List Nat, (l.map (fun x => x + 1)).length = l.length
@[leanto_unproved] def matchInside : Prop := ∀ o : Option Nat, (match o with | some v => v | none => 0) ≥ 0
@[leanto_unproved] def recInside : Prop :=
  ∀ n : Nat, n > 0 → (Nat.rec (motive := fun _ => Prop) True (fun _ ih => ih) n) ∧ n > 0
@[leanto_unproved] def wholeUnread : Prop := Nat.rec (motive := fun _ => Prop) True (fun _ ih => ih) 2
@[leanto_unproved] def instArg : Prop := ∀ (α : Type) [Inhabited α] (a : α), a = a

/-! Lists and strings, literals that wrap, characters. -/
@[leanto_unproved] def appendLen : Prop := ∀ l m : List Nat, (l ++ m).length = l.length + m.length
@[leanto_unproved] def consLen : Prop := ∀ (x : Nat) (l : List Nat), (x :: l).length > l.length
@[leanto_unproved] def wrapLit : Prop := ∀ b : UInt8, b ≠ 300
@[leanto_unproved] def quoteStr : Prop := ∀ s : String, s ≠ "a \"quoted\" word"
@[leanto_unproved] def noneOpt : Prop := ∀ o : Option Nat, o = none ∨ o ≠ none

@[leanto_unproved] def charIn : Prop := ∀ s : String, ',' ∈ s.toList → s.length > 0
@[leanto_unproved] def pairEq : Prop := ∀ a b : Nat, (a, b) = (b, a)

/-! Identifiers keep their case at the start of a sentence (`price` and
`Price` differ), and a literal kept as Lean keeps its exact spaces. -/
def price : Nat := 1
def Price : Nat := 2
@[leanto_unproved] def lowerName : Prop := price = 1
@[leanto_unproved] def upperName : Prop := Price = 1
@[leanto_unproved] def spacedStr : Prop := ∀ s : String, (if s = "a  b" then 1 else 0) = 1
@[leanto_unproved] def spacedStr1 : Prop := ∀ s : String, (if s = "a b" then 1 else 0) = 1

/-! A spec defined through another. -/
@[leanto_unproved] def viaSpec : Prop := leDir ∧ ¬ ltDir

/-! A proved spec: the status comes from the proof machinery. -/
def provedExample : Prop := ∀ a : Nat, a ≤ a + 1

end Spec

theorem provedExample : Spec.provedExample := fun a => Nat.le_succ a

end Review
