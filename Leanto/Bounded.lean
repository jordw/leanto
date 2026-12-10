import Leanto.Json
import Leanto.JsonDecode

/-!
# Bounded integers: numbers the host can hold natively

`Nat` and `Int` are unbounded, so leanto generates them as big integers
(`bigint` in TypeScript, `rt::Nat` over `num-bigint` in Rust). Most of an
app's numbers never come near that: timestamps in milliseconds, counts,
sizes, generations. `Nat53` and `Int53` are naturals and integers of
magnitude at most `2^53 - 1` (`max53`), the range a JavaScript `number` holds
exactly, and leanto generates them as each host's plain number type:
`number` in TypeScript, `u64`/`i64` in Rust and Go, `long` in Java, `int`
in Python and Ruby.

They are structures over `Nat`/`Int` with the bound as a field, so proofs
reason about `.val`. Their arithmetic is total and defined in Lean, so every
host reproduces it exactly:

* `+`, `-` (on `Int53`), `*` and `ofNat`/`ofInt` **saturate**: a result
  past the bound is the bound. For the numbers these types are for, that
  never happens; where it matters, `val_add_of_le` and friends prove it does
  not.
* `Nat53` subtraction stops at zero, as `Nat`'s does.
* `/` and `%` are `Nat`'s and `Int`'s (Euclidean on `Int53`; by zero gives
  zero and the dividend).

Literals (`(5 : Nat53)`), `<`, `≤`, `=`, `min`, `max` and the conversions
to and from `Nat`/`Int` are what the backends map; JSON encodes them as plain
numbers.
-/

namespace Leanto

/-- `2^53 - 1`, the largest integer a JavaScript `number` holds exactly. -/
def max53 : Nat := 9007199254740991

/-- A natural number at most `max53`. -/
structure Nat53 where
  val : Nat
  le : val ≤ max53

/-- An integer of magnitude at most `max53`. -/
structure Int53 where
  val : Int
  le : val.natAbs ≤ max53

namespace Nat53

/-- `n`, or `max53` if it is larger. -/
def ofNat (n : Nat) : Nat53 := ⟨min n max53, Nat.min_le_right _ _⟩

instance : OfNat Nat53 n := ⟨ofNat n⟩
instance : Inhabited Nat53 := ⟨ofNat 0⟩

def add (a b : Nat53) : Nat53 := ofNat (a.val + b.val)
/-- Truncated at zero, as on `Nat`. -/
def sub (a b : Nat53) : Nat53 := ⟨a.val - b.val, Nat.le_trans (Nat.sub_le _ _) a.le⟩
def mul (a b : Nat53) : Nat53 := ofNat (a.val * b.val)
/-- `Nat` division: by zero gives zero. -/
def div (a b : Nat53) : Nat53 := ⟨a.val / b.val, Nat.le_trans (Nat.div_le_self _ _) a.le⟩
/-- `Nat` remainder: by zero gives `a`. -/
def mod (a b : Nat53) : Nat53 := ⟨a.val % b.val, Nat.le_trans (Nat.mod_le _ _) a.le⟩
def min (a b : Nat53) : Nat53 := if a.val ≤ b.val then a else b
def max (a b : Nat53) : Nat53 := if a.val ≤ b.val then b else a

instance : Add Nat53 := ⟨add⟩
instance : Sub Nat53 := ⟨sub⟩
instance : Mul Nat53 := ⟨mul⟩
instance : Div Nat53 := ⟨div⟩
instance : Mod Nat53 := ⟨mod⟩
instance : Min Nat53 := ⟨min⟩
instance : Max Nat53 := ⟨max⟩
instance : LT Nat53 := ⟨fun a b => a.val < b.val⟩
instance : LE Nat53 := ⟨fun a b => a.val ≤ b.val⟩

theorem ext : {a b : Nat53} → a.val = b.val → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

def decEq (a b : Nat53) : Decidable (a = b) :=
  if h : a.val = b.val then isTrue (ext h) else isFalse fun e => h (e ▸ rfl)
def decLt (a b : Nat53) : Decidable (a < b) := Nat.decLt a.val b.val
def decLe (a b : Nat53) : Decidable (a ≤ b) := Nat.decLe a.val b.val

instance : DecidableEq Nat53 := decEq
instance (a b : Nat53) : Decidable (a < b) := decLt a b
instance (a b : Nat53) : Decidable (a ≤ b) := decLe a b
instance : BEq Nat53 := ⟨fun a b => decide (a = b)⟩

/-- As an `Int53` (always in range). -/
def toInt53 (a : Nat53) : Int53 := ⟨a.val, by simpa using a.le⟩

@[simp] theorem val_ofNat (n : Nat) : (ofNat n).val = Nat.min n max53 := rfl
@[simp] theorem val_lit (n : Nat) : (OfNat.ofNat n : Nat53).val = Nat.min n max53 := rfl
@[simp] theorem val_add (a b : Nat53) : (a + b).val = Nat.min (a.val + b.val) max53 := rfl
@[simp] theorem val_sub (a b : Nat53) : (a - b).val = a.val - b.val := rfl
@[simp] theorem val_mul (a b : Nat53) : (a * b).val = Nat.min (a.val * b.val) max53 := rfl
@[simp] theorem val_div (a b : Nat53) : (a / b).val = a.val / b.val := rfl
@[simp] theorem val_mod (a b : Nat53) : (a % b).val = a.val % b.val := rfl
@[simp] theorem lt_iff (a b : Nat53) : a < b ↔ a.val < b.val := Iff.rfl
@[simp] theorem le_iff (a b : Nat53) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl
theorem eq_iff (a b : Nat53) : a = b ↔ a.val = b.val := ⟨(· ▸ rfl), ext⟩

/-- Addition that stays in range is exact. -/
theorem val_add_of_le {a b : Nat53} (h : a.val + b.val ≤ max53) : (a + b).val = a.val + b.val := by
  simp [Nat.min_eq_left h]

theorem val_mul_of_le {a b : Nat53} (h : a.val * b.val ≤ max53) : (a * b).val = a.val * b.val := by
  simp [Nat.min_eq_left h]

end Nat53

namespace Int53

/-- `i`, or `±max53` if its magnitude is larger. -/
def ofInt (i : Int) : Int53 :=
  if h₁ : i > max53 then ⟨max53, by simp⟩
  else if h₂ : i < -(max53 : Int) then ⟨-(max53 : Int), by simp⟩
  else ⟨i, by omega⟩

/-- `n`, or `max53` if it is larger. -/
def ofNat (n : Nat) : Int53 := ofInt n

instance : OfNat Int53 n := ⟨ofNat n⟩
instance : Inhabited Int53 := ⟨ofNat 0⟩

def neg (a : Int53) : Int53 := ⟨-a.val, by simpa using a.le⟩
def add (a b : Int53) : Int53 := ofInt (a.val + b.val)
def sub (a b : Int53) : Int53 := ofInt (a.val - b.val)
def mul (a b : Int53) : Int53 := ofInt (a.val * b.val)
/-- `Int` division (Euclidean): by zero gives zero. -/
def div (a b : Int53) : Int53 := ofInt (a.val / b.val)
/-- `Int` remainder (Euclidean, never negative): by zero gives `a`. -/
def mod (a b : Int53) : Int53 := ofInt (a.val % b.val)
def min (a b : Int53) : Int53 := if a.val ≤ b.val then a else b
def max (a b : Int53) : Int53 := if a.val ≤ b.val then b else a

instance : Neg Int53 := ⟨neg⟩
instance : Add Int53 := ⟨add⟩
instance : Sub Int53 := ⟨sub⟩
instance : Mul Int53 := ⟨mul⟩
instance : Div Int53 := ⟨div⟩
instance : Mod Int53 := ⟨mod⟩
instance : Min Int53 := ⟨min⟩
instance : Max Int53 := ⟨max⟩
instance : LT Int53 := ⟨fun a b => a.val < b.val⟩
instance : LE Int53 := ⟨fun a b => a.val ≤ b.val⟩

theorem ext : {a b : Int53} → a.val = b.val → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

def decEq (a b : Int53) : Decidable (a = b) :=
  if h : a.val = b.val then isTrue (ext h) else isFalse fun e => h (e ▸ rfl)
def decLt (a b : Int53) : Decidable (a < b) := Int.decLt a.val b.val
def decLe (a b : Int53) : Decidable (a ≤ b) := Int.decLe a.val b.val

instance : DecidableEq Int53 := decEq
instance (a b : Int53) : Decidable (a < b) := decLt a b
instance (a b : Int53) : Decidable (a ≤ b) := decLe a b
instance : BEq Int53 := ⟨fun a b => decide (a = b)⟩

/-- As a `Nat53`: negatives are zero (as `Int.toNat`). -/
def toNat53 (a : Int53) : Nat53 := ⟨a.val.toNat, by have := a.le; omega⟩

/-- `i` clamped to `±max53`. -/
def clamp (i : Int) : Int := Max.max (-(max53 : Int)) (Min.min i max53)

@[simp] theorem val_ofInt (i : Int) : (ofInt i).val = clamp i := by
  unfold ofInt clamp
  split <;> (try split) <;> simp <;> omega

@[simp] theorem val_lit (n : Nat) : (OfNat.ofNat n : Int53).val = clamp n := val_ofInt _
@[simp] theorem val_neg (a : Int53) : (-a).val = -a.val := rfl
@[simp] theorem val_add (a b : Int53) : (a + b).val = clamp (a.val + b.val) := val_ofInt _
@[simp] theorem val_sub (a b : Int53) : (a - b).val = clamp (a.val - b.val) := val_ofInt _
@[simp] theorem val_mul (a b : Int53) : (a * b).val = clamp (a.val * b.val) := val_ofInt _
@[simp] theorem val_div (a b : Int53) : (a / b).val = clamp (a.val / b.val) := val_ofInt _
@[simp] theorem val_mod (a b : Int53) : (a % b).val = clamp (a.val % b.val) := val_ofInt _
@[simp] theorem lt_iff (a b : Int53) : a < b ↔ a.val < b.val := Iff.rfl
@[simp] theorem le_iff (a b : Int53) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl
theorem eq_iff (a b : Int53) : a = b ↔ a.val = b.val := ⟨(· ▸ rfl), ext⟩

/-- A value in range is unchanged by clamping. -/
theorem clamp_of_le {i : Int} (h : i.natAbs ≤ max53) : clamp i = i := by
  unfold clamp; omega

theorem val_add_of_le {a b : Int53} (h : (a.val + b.val).natAbs ≤ max53) :
    (a + b).val = a.val + b.val := by simp [clamp_of_le h]

theorem val_sub_of_le {a b : Int53} (h : (a.val - b.val).natAbs ≤ max53) :
    (a - b).val = a.val - b.val := by simp [clamp_of_le h]

end Int53

/-! Printing, hashing and ordering go through `val`, so `deriving Repr,
Hashable, Ord` works on structures with `Nat53`/`Int53` fields, and both
can be the keys of a `Std.HashMap` (leanto maps them to native keys,
compared by value). -/

instance : ToString Nat53 := ⟨fun n => toString n.val⟩
instance : Repr Nat53 := ⟨fun n p => reprPrec n.val p⟩
instance : Hashable Nat53 := ⟨fun n => hash n.val⟩
instance : Ord Nat53 := ⟨fun a b => compare a.val b.val⟩
instance : ToString Int53 := ⟨fun n => toString n.val⟩
instance : Repr Int53 := ⟨fun n p => reprPrec n.val p⟩
instance : Hashable Int53 := ⟨fun n => hash n.val⟩
instance : Ord Int53 := ⟨fun a b => compare a.val b.val⟩

instance : EncodeJson Nat53 := ⟨fun n => toString n.val, false⟩
instance : EncodeJson Int53 := ⟨fun n => toString n.val, false⟩

/- The decoders, as the generated ones read them: a JSON integer in range
(so that `leanto eval` reads arguments a host wrote). -/
instance : DecodeJson Nat53 where
  decodeJson j path := match j with
    | .num ⟨m, 0⟩ => if h : 0 ≤ m ∧ m.toNat ≤ max53 then pure ⟨m.toNat, h.2⟩
      else DecodeJson.expected path "a Nat53 (an integer from 0 to 2^53 - 1)" j
    | _ => DecodeJson.expected path "a Nat53 (an integer from 0 to 2^53 - 1)" j
instance : DecodeJson Int53 where
  decodeJson j path := match j with
    | .num ⟨m, 0⟩ => if h : m.natAbs ≤ max53 then pure ⟨m, h⟩
      else DecodeJson.expected path "an Int53 (an integer from -(2^53 - 1) to 2^53 - 1)" j
    | _ => DecodeJson.expected path "an Int53 (an integer from -(2^53 - 1) to 2^53 - 1)" j

/- The API encoding (docs/proposals/api-json.md): the same numbers, decoded
the API way (an exact integer in range; `4.0` is 4). -/
instance : EncodeApiJson Nat53 := ⟨fun n => toString n.val, false⟩
instance : EncodeApiJson Int53 := ⟨fun n => toString n.val, false⟩

instance : DecodeApiJson Nat53 where
  decodeApiJson j path := do
    let v ← DecodeApiJson.bounded "a Nat53 (an integer from 0 to 2^53 - 1)" 0 (max53 : Nat) j path
    let n := v.toNat
    if h : n ≤ max53 then pure ⟨n, h⟩
    else DecodeJson.fail path "expected a Nat53 (an integer from 0 to 2^53 - 1), got a number"
instance : DecodeApiJson Int53 where
  decodeApiJson j path := do
    let v ← DecodeApiJson.bounded "an Int53 (an integer from -(2^53 - 1) to 2^53 - 1)" (-(max53 : Int)) (max53 : Int) j path
    if h : v.natAbs ≤ max53 then pure ⟨v, h⟩
    else DecodeJson.fail path "expected an Int53 (an integer from -(2^53 - 1) to 2^53 - 1), got a number"

end Leanto
