import Leanto.Backend.Rust.Rust
import Leanto.Bounded
import Std.Data.HashMap
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Rust runtime: `Nat53`/`Int53`, `char`, `List` and `Map`/`TreeMap` equal Lean's

Model-based proofs about `Leanto/Backend/Rust/num.rs` (continued from `Rust.lean`): the
`Nat53`/`Int53` islands (Kani checks the add, sub, mul, neg and conversions;
the division and remainder it left open are proved here), `char_of_nat`, and
the `List` and ordered-map operations the generated Rust calls.

Each function is quoted verbatim in a source block (checked by
tests/fixtures/small/quotes.py) and transcribed over the host clauses below.

## Trusted: host clauses (the `-- model:` definitions of this file)

* H-i128: `i128`/`u128` `+ - *` on values that came from an `i64`/`u64` are
  exact (no operation here overflows: the products are below 2^127).
* H-ord: `Ord::min`, `max`, `clamp`; `u64::saturating_sub`, `checked_div`,
  `checked_rem`; `i128::div_euclid`, `rem_euclid` for a nonzero divisor.
* H-vec: `VecDeque`/`Vec` operations behave as the corresponding `List`
  operations (the standard library's documented behaviour); a closure that is
  a Rust `FnMut` is a pure function (generated closures are pure; the
  statefulness of `FnMut` is not modelled).
* H-btree: `BTreeMap<K, V>` is a finite map ordered by `K: Ord`, kept as a
  strictly increasing association list; `get`, `insert`, `remove`, `range`
  and iteration are the standard library's documented behaviour.
-/

namespace Correctness.Runtime.RustStd
open HostRust Correctness.Runtime.Rust

/-! ## Nat53 and Int53 -/

/-- The bound of `Nat53` and `Int53`. -/
def MAX53 : Nat := 9007199254740991

-- model: Rust `Ord::min`/`Ord::max` on integers, and `Ord::clamp(lo, hi)` (`lo` if below, `hi` if above, else the value).
def hostMin (a b : Nat) : Nat := if a ≤ b then a else b
def hostClamp (x lo hi : Int) : Int := if x < lo then lo else if x > hi then hi else x
/-! ## List (`VecDeque` behind an `Arc`)

`List<T>` is a `VecDeque<T>`; `Arc::make_mut` copies it when shared, so every
method is a function on the sequence. The model is Lean's `List T` and the
`VecDeque`/iterator operations are the H-vec clauses below. The length of a
`VecDeque` is at most `isize::MAX` (H-len), so every theorem that converts a
length or an index takes `hlen : xs.length < 2^63`. -/

variable {α β γ : Type}

/-! ## Map (`BTreeMap` behind an `Arc`) against `Std.HashMap`

Lean's `Std.HashMap` has no specified iteration order and leanto exports none, so
the observable content of a map is `m[k]?`. `Map<K, V>` is a `BTreeMap`; the model
is the association list of its entries with distinct keys (H-btree: `insert`,
`remove`, `get`, `contains_key`, `remove_entry` are the documented operations; the
sorted order is not modelled, since no theorem here depends on it). `Rel m h` says
the two have the same content. The key type has a lawful `BEq` and `Hashable`
(`k == k' ↔ k = k'`: true of the builtin keys and of derived instances).
Not covered: `Map` iteration (`key_list`, `to_list`, `value_list`, `all`, `any`,
`union`, `inter`, `diff`, `size`, and the `set_*` forms) and `TreeMap`. -/

section Map
variable {K V W : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K]

end Map

/-! ## `char_of_nat` -/

-- model: Rust `char::from_u32`: `Some(c)` exactly when the value is a Unicode scalar value (not a surrogate, at most U+10FFFF), and `c` is that code point.
def charFromU32 (x : Nat) : Option Char := if x.isValidChar then some (Char.ofNat x) else none

/- source: Leanto/Backend/Rust/num.rs
pub fn char_of_nat(n: &Nat) -> char {
    n.to_u64()
        .and_then(|v| u32::try_from(v).ok())
        .and_then(char::from_u32)
        .unwrap_or('\0')
}
-/
def charOfNat (n : N) : Char :=
  (n.toU64.bind (fun v => (u32TryFrom v).bind charFromU32)).getD '\x00'

theorem charOfNat_correct {n : N} (hn : n.Ok) : charOfNat n = Char.ofNat n.val := by
  have h := N.toU64_spec hn
  have key : ∀ x : Nat, ¬ x.isValidChar → Char.ofNat x = '\x00' := by
    intro x hx
    show Char.ofNat x = Char.ofNat 0
    unfold Char.ofNat; rw [dif_neg hx]; rfl
  unfold charOfNat
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    simp only [Option.bind_some]
    unfold u32TryFrom
    by_cases h32 : n.val < 2 ^ 32
    · simp only [h32, ↓reduceIte, Option.bind_some]
      unfold charFromU32
      by_cases hv : n.val.isValidChar
      · simp [hv]
      · simp [hv, key _ hv]
    · have : ¬ n.val.isValidChar := by
        unfold Nat.isValidChar; omega
      simp [h32, key _ this]
  · rw [h1]
    have : ¬ n.val.isValidChar := by
      unfold Nat.isValidChar; omega
    simp [key _ this]

end Correctness.Runtime.RustStd
