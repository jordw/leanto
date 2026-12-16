import Correctness.Runtime.RustStd
import Correctness.Runtime.RustStr
import Correctness.Runtime.RustFmt
import Correctness.EndToEnd.RustUInt
import Correctness.EndToEnd.RustSInt
import Correctness.Target.TS.IRInv
import Leanto.EndToEnd.RustPrims

/-!
# Rust primitives: the runtime function returns what `evalPrim` returns (link 4)

The Rust semantics (Correctness/Target/Rust/Sem.lean) evaluates a primitive as
the IR evaluator does, `evalPrim`; the generated Rust calls the runtime's
function or operator for it (`Leanto/Backend/Rust.lean`, `primP`/`bPrim`).
`RustLink op` states, for one primitive, that the two agree: whenever `evalPrim`
returns a value `v` on the values the runtime's arguments denote, the runtime
function, as Correctness/Runtime/Rust*.lean transcribes it from
`runtime/rs/rt.rs` (over the representations `N` and `Z` with their invariants
`Ok`, and Lean's `List` for `List<T>`), returns a value that denotes `v`.

Each entry of `rustLinkedPrims` (Leanto/EndToEnd/RustPrims.lean) is proved here
(`rustLink_of_linked`, by cases on the table); any other primitive has no link
(`RustLink op = False`), and a function that evaluates one is not proved end to
end.

What each operator of the generated Rust calls:
* `+ - * / %` on `Nat`/`Int` are the runtime's `nat_add` … `int_rem` (the
  `binop!` impls, quoted below), proved in Correctness/Runtime/Rust.lean
  (`natAdd_spec` …);
* `==` is the derived `PartialEq` of `Nat`/`Int` (structural, `natEq_spec`,
  `intEq_spec`); `<` and `<=` are `PartialOrd`'s, whose `partial_cmp` is
  `Some(self.cmp(other))` (quoted), `cmp` being `natCmp`/`intCmp`;
* `List::new()` and `List::cons` (`listCons`, RustStd.lean);
* `!`, `&&`, `||` on `bool` are the host's operators (`-- model:` below);
* `(a, b)`, `.0` and `.1` are Rust's tuple expression and tuple indexing, and `a + &b` on
  `String` is `String`'s `Add<&str>` (`push_str`), `-- model:` below;
* `Int::from(Nat)` and `-a` on `Int` are `Z.ofNat` and `intNeg` (Rust.lean); `a.max(b)` on `Nat`
  is `Ord::max`, whose provided method is `max_by(a, b, cmp)` (`natCmp`); `Nat::from(u64::from(c))`
  is `N.small` of the code point; `str_length`, `List::length`, `List::append`, `List::head_d`
  are `strLength`, `listLength`, `listAppend`, `listHeadD` (RustStr.lean, RustStd.lean), the two
  lengths under the host's allocation limit (`< 2^63`, `-- model:` below); `Option::unwrap_or`;
* `n.to_string()` on `Nat` and `Int` is `Display` (`natDisplay`, `intDisplay`, RustFmt.lean);
  `to_nat()` is `Z.toNat`; `a.min(b)` is `Ord::min`; `pow` is `natPow` and `List::range` is
  `listRange` (each a panic, not a value, past a host limit: the link is about the values they return);
  `==`, `<`, `<=` on `char` and `==` on `String` are the host's (`-- model:` below); `String::push` is
  `str_push` (`strPush`); `None` and `Some(x)`; `reverse`, `any`, `all` are `listReverse`, `listAny`, `listAll`;
* `char_of_nat` is `charOfNat`; `nat_abs()` is `Z.natAbs`; `is_none()`, `last()`, `sum()`, and an
  `Array`'s `push` and `get_d` (an `Array` is the runtime's `List`, so `listPush`, `listGetD`);
* `take(n)`, `drop(n)`, `head()`, `erase_idx(i)` are `listTake`, `listDrop`, `listHead`, `listEraseIdx`
  (the first three under the host's length limit), and `Ok(x)`, `Err(e)` are the host's `Result`;
* `<<` and `>>` on `Nat` are `natShl` (a panic past `usize`, so partial) and `natShr` (for a value
  below `2^(2^64)`, `Huge`: more memory than a `Vec` can hold); `Array::extract` is `listExtract`;
  `Option::map` is the host's, on a closure that denotes the IR's;
* the unsigned fixed-width `uN` operations (`N` = 8, 16, 32, 64): `wrapping_add/sub/mul`, `checked_div`/
  `checked_rem` with Lean's by-zero results, `==`, `<`, `<=`, `Nat::from(u64::from(x))` (`natFromU64`) and
  `to_uN_wrapping` (`N.toU8Wrapping`, ..., `N.toU64Wrapping`);
* `xs.fold(init, f)` and `xs.map(f)` are `List::fold` and `List::map` (`listFold`, `listMap`,
  RustStd.lean), run on a host closure `g` that denotes the IR closure (`Denotes1`, `Denotes2`), and
  `xs.filter(p)` likewise (`DenotesP`).
-/

namespace Correctness.EndToEnd

-- the equation lemmas of `RustLink` (one match arm per primitive) cost more than the default limit
set_option maxHeartbeats 1000000

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval Correctness.EndToEnd.UInt
open Correctness.EndToEnd.SInt (RsRng hostWrapS hostSDiv hostSMod sops_some sops_ofInt_any sops_add sops_sub sops_mul
  sops_div sops_mod sops_lt sops_le sops_neg sint_add_run sint_sub_run sint_mul_run sint_div_run sint_mod_run
  sint_eq_run sint_lt_run sint_le_run sint_neg_run sint_of_nat_run sint_to_sint_run)
open Correctness.Runtime.Rust Correctness.Runtime.RustStd Correctness.Runtime.RustStr
  Correctness.Runtime.RustFmt
open Lean (Name)

/- source: runtime/rs/rt.rs
binop!(Nat, Add, add, nat_add, u64);
-/
/- source: runtime/rs/rt.rs
binop!(Int, Add, add, int_add, i64);
-/
/- source: runtime/rs/rt.rs
impl PartialOrd for Nat {
    fn partial_cmp(&self, other: &Nat) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
-/
/- source: runtime/rs/rt.rs
impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Int) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
-/
/- source: runtime/rs/rt.rs
    pub fn new() -> List<T> {
        List::wrap(VecDeque::new())
    }
-/

-- model: Rust `PartialOrd::lt` and `le` (core::cmp, the provided methods): `a < b` is
-- `partial_cmp(a, b) == Some(Less)`, `a <= b` is `Some(Less | Equal)`.
def hostLt (o : Ordering) : Bool := o == .lt
def hostLe (o : Ordering) : Bool := o != .gt

-- model: std `VecDeque::new()`: the empty sequence (`List::wrap` keeps it as it is).
def listNew {α : Type} : List α := []

-- model: Rust's `!`, `&&` and `||` on `bool` (the Reference, "Negation operators" and
-- "Lazy boolean operators"): negation, conjunction and disjunction.
def hostNot (a : Bool) : Bool := !a
def hostAnd (a b : Bool) : Bool := a && b
def hostOr (a b : Bool) : Bool := a || b

-- model: Rust's tuple expression `(a, b)` and tuple indexing `.0`, `.1` (the Reference, "Tuple
-- expressions" and "Tuple and tuple struct indexing"): the pair of the two operands and its fields.
def hostTuple (a b : Val) : Val × Val := (a, b)
def hostFst (t : Val × Val) : Val := t.1
def hostSnd (t : Val × Val) : Val := t.2

-- model: `impl Add<&str> for String` (alloc/string.rs): `fn add(mut self, other: &str) -> String`
-- is `self.push_str(other); self`, the string followed by the other; it is RustStr.lean's `hPushStr`.
def hostStrAdd (a b : String) : String := hPushStr a b

-- model: `Ord::max` (core::cmp, the provided method): `max_by(self, other, Ord::cmp)`, which is
-- `other` unless `self.cmp(other)` is `Greater`.
def hostMax {α : Type} (cmp : α → α → Ordering) (a b : α) : α := if cmp a b == .gt then a else b

/- source: runtime/rs/rt.rs
    fn from(n: u64) -> Nat {
        Nat(N::Small(n))
    }
-/
def natFromU64 (n : Nat) : N := .small n

-- model: `u64::from(c)` for a `char` (core::convert): the code point as a `u64`.
def hostCharU64 (c : Char) : Nat := c.toNat

-- model: `Ord::min` (core::cmp, the provided method): `min_by(self, other, Ord::cmp)`, which is
-- `self` unless `self.cmp(other)` is `Greater`.
def hostOrdMin {α : Type} (cmp : α → α → Ordering) (a b : α) : α := if cmp a b == .gt then b else a

-- model: `char` and `str`/`String` comparison (core::cmp): `char` compares its scalar value;
-- `String == String` is byte-wise equality, which is character-wise equality (UTF-8 is injective).
def hostCharEq (c d : Char) : Bool := decide (c.val = d.val)
def hostCharLt (c d : Char) : Bool := decide (c.val < d.val)
def hostCharLe (c d : Char) : Bool := decide (c.val ≤ d.val)
def hostStrEq (a b : String) : Bool := decide (a.toList = b.toList)

-- model: `Option::is_none` and `is_some` (core::option): whether the option is `None`.
def hostIsNone (o : Option Val) : Bool := o.isNone

-- model: `uN::wrapping_add`, `wrapping_sub`, `wrapping_mul` (core::num, "wrapping (modular)"): the
-- exact result modulo `2^N`; `checked_div(y).unwrap_or(0)` and `checked_rem(y).unwrap_or(x)`
-- (`checked_*` is `None` exactly for a zero divisor); `==`, `<`, `<=` on unsigned integers.
def hostWrapAdd (w x y : Nat) : Nat := (x + y) % 2 ^ w
def hostWrapSub (w x y : Nat) : Nat := (x + 2 ^ w - y) % 2 ^ w
def hostWrapMul (w x y : Nat) : Nat := (x * y) % 2 ^ w
def hostUDiv (x y : Nat) : Nat := (u64CheckedDiv x y).getD 0
def hostUMod (x y : Nat) : Nat := (u64CheckedRem x y).getD x

-- `to_u8_wrapping` ... `to_u64_wrapping` of a `Nat`, by width (Rust.lean).
def hostUWrap (w : Nat) (a : N) : Nat :=
  if w = 8 then a.toU8Wrapping else if w = 16 then a.toU16Wrapping
  else if w = 32 then a.toU32Wrapping else a.toU64Wrapping

-- model: `Ok(x)` and `Err(e)` (core::result): the two constructors of `Result`.
def hostOk (x : Val) : Except Val Val := .ok x
def hostErr (e : Val) : Except Val Val := .error e

-- model: `Option::map` (core::option): `None` stays, `Some(x)` becomes `Some(f(x))`.
def hostOptMap (o : Option Val) (g : Val → Val) : Option Val := o.map g

-- model: `None` and `Some(x)` (core::option): the empty option and the option holding `x`.
def hostNone : Option Val := none
def hostSome (x : Val) : Option Val := some x

-- model: `Option::unwrap_or` (core::option): the contained value, or the argument for `None`.
def hostUnwrapOr (o : Option Val) (d : Val) : Val := o.getD d

-- model: a `String` or a `VecDeque` holds at most `isize::MAX` bytes or elements (std's allocation
-- limit, "Vec" / `Layout::array`: capacity overflow panics), so a length is below `2^63`.
def HostLen (n : Nat) : Prop := n < 2 ^ 63

/- source: runtime/rs/rt.rs
pub fn panic_unless<T>(ok: bool, msg: &str, v: T) -> T {
    if !ok {
        eprintln!("{msg}");
    }
    v
}
-/
-- model: `eprintln!` writes its text to standard error and evaluates to `()`; the `if` is a
-- statement, so the function's value is `v` whether `ok` holds or not (the Reference,
-- "Expression statements"). The message takes no part in the value.
def rsPanicUnless {α β : Type} (_ok : Bool) (_msg : β) (v : α) : α := v

-- model: `u32::from(c)` for a `char` (core::convert, `impl From<char> for u32`): the code point
-- as a `u32`.
def hostCharU32 (c : Char) : Nat := c.val.toNat

-- model: `VecDeque::is_empty` (alloc::collections::vec_deque), reached by `List`'s `Deref` to
-- `VecDeque`: `self.len == 0`, whether the sequence holds no element.
def hostIsEmpty {α : Type} (xs : List α) : Bool := xs.length == 0

/-- A host closure `g` denotes the IR closure `f` on the elements `xs`: wherever the IR applies `f`
to one of them and returns, `g` returns that value. (A Rust closure is a function; if the IR's
application of `f` to one element gave two values, no `g` denotes it and the link says nothing.) -/
def Denotes1 (ap : Val → List Val → EvalM Val) (p : Program) (f : Val) (xs : List Val)
    (g : Val → Val) : Prop :=
  ∀ x ∈ xs, ∀ (s1 s2 : EvalState) (y : Val), runM (ap f [x]) p s1 = .ok (y, s2) → g x = y

/-- The same for a closure of two arguments (the accumulator and an element). -/
def Denotes2 (ap : Val → List Val → EvalM Val) (p : Program) (f : Val) (xs : List Val)
    (g : Val → Val → Val) : Prop :=
  ∀ a, ∀ x ∈ xs, ∀ (s1 s2 : EvalState) (y : Val), runM (ap f [a, x]) p s1 = .ok (y, s2) → g a x = y

/-- A host predicate `g` denotes the IR closure `f`: wherever the IR applies `f` to an element and
returns a Bool, `g` returns it. -/
def DenotesP (ap : Val → List Val → EvalM Val) (p : Program) (f : Val) (xs : List Val)
    (g : Val → Bool) : Prop :=
  ∀ x ∈ xs, ∀ (s1 s2 : EvalState) (b : Bool), runM (ap f [x]) p s1 = .ok (.bool b, s2) → g x = b

/-- A host predicate `g` denotes the IR closure, for `any` and `all` (the same). -/
abbrev DenotesQ := DenotesP

/- source: runtime/rs/rt.rs
pub fn panic<T>(msg: &str, d: T) -> T {
    eprintln!("{msg}");
    d
}
-/
-- model: `eprintln!` writes its text to standard error and evaluates to `()`; the function's value
-- is `d`. The message takes no part in the value.
def rsPanic {α β : Type} (_msg : β) (d : α) : α := d

-- model: `#[derive(PartialEq)]` on an enum whose variants have no fields (the Reference, "Derive";
-- `core::cmp::PartialEq`): two values are equal iff they are the same variant.
def hostEnumEq (c d : String) : Bool := c == d

-- model: `Option::is_some` (core::option): whether the option holds a value.
def hostIsSome (o : Option Val) : Bool := o.isSome

-- model: `FromIterator<char> for String` (alloc::string): `iter().collect::<String>()` pushes each
-- `char` in order, the string of those characters.
def hostCollectString (cs : List Char) : String := String.ofList cs

/-- A host closure `g` denotes the IR closure `f` for a right fold: wherever the IR applies `f`
to an element and an accumulator (in that order) and returns, `g` returns that value. -/
def Denotes2R (ap : Val → List Val → EvalM Val) (p : Program) (f : Val) (xs : List Val)
    (g : Val → Val → Val) : Prop :=
  ∀ x ∈ xs, ∀ a, ∀ (s1 s2 : EvalState) (y : Val), runM (ap f [x, a]) p s1 = .ok (y, s2) → g x a = y

/-- A host closure `g` denotes the IR closure `f` on the pairs `zip` makes. -/
def DenotesZ (ap : Val → List Val → EvalM Val) (p : Program) (f : Val) (xs ys : List Val)
    (g : Val → Val → Val) : Prop :=
  ∀ q ∈ xs.zip ys, ∀ (s1 s2 : EvalState) (y : Val), runM (ap f [q.1, q.2]) p s1 = .ok (y, s2) → g q.1 q.2 = y

/-- A binary `uN` primitive is the host's `f` (on operands in range). -/
def UBin (op : String) (w : Nat) (f : Nat → Nat → Nat) : Prop :=
  wOk w → ∀ (a b : Nat), a < 2 ^ w → b < 2 ^ w → ∀ (ap : Val → List Val → EvalM Val)
    (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.uint w op) [.uint w a, .uint w b]) p s = .ok (v, s') → v = .uint w (f a b)

/-- A `uN` comparison is the host's `f`. -/
def URel (op : String) (w : Nat) (f : Nat → Nat → Bool) : Prop :=
  wOk w → ∀ (a b : Nat), a < 2 ^ w → b < 2 ^ w → ∀ (ap : Val → List Val → EvalM Val)
    (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.uint w op) [.uint w a, .uint w b]) p s = .ok (v, s') → v = .bool (f a b)

/-- A binary `Nat` primitive is the runtime function `rt`. -/
def NatBin (op : Prim) (rt : N → N → N) : Prop :=
  ∀ (a b : N), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.nat a.val, .nat b.val]) p s = .ok (v, s') → (rt a b).Ok ∧ v = .nat (rt a b).val

/-- A `Nat` comparison is the runtime's `rt`. -/
def NatRel (op : Prim) (rt : N → N → Bool) : Prop :=
  ∀ (a b : N), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.nat a.val, .nat b.val]) p s = .ok (v, s') → v = .bool (rt a b)

/-- A binary `Int` primitive is the runtime function `rt`. -/
def IntBin (op : Prim) (rt : Z → Z → Z) : Prop :=
  ∀ (a b : Z), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.int a.val, .int b.val]) p s = .ok (v, s') → (rt a b).Ok ∧ v = .int (rt a b).val

/-- An `Int` comparison is the runtime's `rt`. -/
def IntRel (op : Prim) (rt : Z → Z → Bool) : Prop :=
  ∀ (a b : Z), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.int a.val, .int b.val]) p s = .ok (v, s') → v = .bool (rt a b)

/-- A unary Bool primitive is the host's `rt`. -/
def BoolUn (op : Prim) (rt : Bool → Bool) : Prop :=
  ∀ (a : Bool) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.bool a]) p s = .ok (v, s') → v = .bool (rt a)

/-- A binary Bool primitive is the host's `rt`. -/
def BoolBin (op : Prim) (rt : Bool → Bool → Bool) : Prop :=
  ∀ (a b : Bool) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.bool a, .bool b]) p s = .ok (v, s') → v = .bool (rt a b)

/-! ### Floats: `f64` is IEEE 754 binary64, as Lean's `Float` -/

-- model: a Rust `f64` is a Lean `Float`: both are IEEE 754-2019 binary64 (the Reference, "Numeric
-- types": "f64 ... IEEE 754-2008 binary64"). `a + b`, `a - b`, `a * b`, `a / b` and `-x` are the IEEE
-- operations, round to nearest even, as Lean's `Float` instances compute (C's double arithmetic);
-- `==`, `<`, `<=` are the IEEE comparisons (`PartialEq` and `PartialOrd` for `f64`: a NaN is unequal
-- and unordered), as `Float.beq`, `<`, `≤`; `f64::floor`, `ceil`, `abs`, `sqrt` are the exact IEEE
-- operations, as `Float.floor`, `Float.ceil`, `Float.abs`, `Float.sqrt`; `is_nan` and `is_infinite`
-- (an infinity of either sign) are `Float.isNaN` and `Float.isInf`; `to_bits` and `from_bits` are the
-- IEEE 754 encoding, as `Float.toBits` and `Float.ofBits`; `n as f64` for an integer is the
-- round-to-nearest-even conversion (the Reference, "Numeric cast"), as `UIntN.toFloat`, `IntN.toFloat`.
-- model: `canon`'s test, `(r.to_bits() & 0x7fff…) > 0x7ff0…`, holds exactly for a NaN: in the IEEE 754
-- binary64 encoding a NaN has all exponent bits set and a non-zero fraction, so its magnitude bits
-- exceed those of infinity. `canon r` is the one canonical NaN for a NaN and `r` otherwise.
def rsCanonNaN : Float := Float.ofBits 0x7ff8000000000000

/- source: runtime/rs/rt.rs
fn canon(r: f64) -> f64 {
    if (r.to_bits() & 0x7fff_ffff_ffff_ffff) > 0x7ff0_0000_0000_0000 {
        f64::from_bits(0x7ff8000000000000)
    } else {
        r
    }
}
-/
def rsFloatCanon (r : Float) : Float := if r.isNaN then rsCanonNaN else r

/- source: runtime/rs/rt.rs
pub fn float_add(a: f64, b: f64) -> f64 {
    canon(a + b)
}
-/
def rsFloatAdd (a b : Float) : Float := rsFloatCanon (a + b)
/- source: runtime/rs/rt.rs
pub fn float_sub(a: f64, b: f64) -> f64 {
    canon(a - b)
}
-/
def rsFloatSub (a b : Float) : Float := rsFloatCanon (a - b)
/- source: runtime/rs/rt.rs
pub fn float_mul(a: f64, b: f64) -> f64 {
    canon(a * b)
}
-/
def rsFloatMul (a b : Float) : Float := rsFloatCanon (a * b)
/- source: runtime/rs/rt.rs
pub fn float_div(a: f64, b: f64) -> f64 {
    canon(a / b)
}
-/
def rsFloatDiv (a b : Float) : Float := rsFloatCanon (a / b)
/- source: runtime/rs/rt.rs
pub fn float_abs(x: f64) -> f64 {
    canon(x.abs())
}
-/
def rsFloatAbs (x : Float) : Float := rsFloatCanon (Float.abs x)
/- source: runtime/rs/rt.rs
pub fn float_sqrt(x: f64) -> f64 {
    canon(x.sqrt())
}
-/
def rsFloatSqrt (x : Float) : Float := rsFloatCanon (Float.sqrt x)
/- source: runtime/rs/rt.rs
pub fn float_neg(x: f64) -> f64 {
    canon(-x)
}
-/
def rsFloatNeg (x : Float) : Float := rsFloatCanon (Float.neg x)
/- source: runtime/rs/rt.rs
pub fn float_floor(x: f64) -> f64 {
    canon(x.floor())
}
-/
def rsFloatFloor (x : Float) : Float := rsFloatCanon (Float.floor x)
/- source: runtime/rs/rt.rs
pub fn float_ceil(x: f64) -> f64 {
    canon(x.ceil())
}
-/
def rsFloatCeil (x : Float) : Float := rsFloatCanon (Float.ceil x)
/- source: runtime/rs/rt.rs
pub fn float_of_bits(bits: u64) -> f64 {
    canon(f64::from_bits(bits))
}
-/
def rsFloatOfBits (n : UInt64) : Float := rsFloatCanon (Float.ofBits n)
def rsFloatToBits (x : Float) : UInt64 := x.toBits
def rsFloatIsNaN (x : Float) : Bool := x.isNaN
def rsFloatIsInf (x : Float) : Bool := x.isInf

/- source: runtime/rs/rt.rs
pub fn float_from_int8(n: i8) -> f64 { n as f64 }
-/
/- source: runtime/rs/rt.rs
pub fn float_from_int16(n: i16) -> f64 { n as f64 }
-/
/- source: runtime/rs/rt.rs
pub fn float_from_int32(n: i32) -> f64 { n as f64 }
-/
/- source: runtime/rs/rt.rs
pub fn float_from_int64(n: i64) -> f64 { n as f64 }
-/
def rsSToFloat : Nat → Int → Float
  | 8, i => (Int8.ofInt i).toFloat
  | 16, i => (Int16.ofInt i).toFloat
  | 32, i => (Int32.ofInt i).toFloat
  | 64, i => (Int64.ofInt i).toFloat
  | _, _ => 0
def rsUToFloat : Nat → Nat → Float
  | 8, n => (UInt8.ofNat n).toFloat
  | 16, n => (UInt16.ofNat n).toFloat
  | 32, n => (UInt32.ofNat n).toFloat
  | 64, n => (UInt64.ofNat n).toFloat
  | _, _ => 0

/-- The runtime's float is the Lean one: equal, or both a NaN (the runtime returns its one canonical
NaN; Lean's `Float` result may carry another payload or sign, which `Float` equality does not see
and no backend's value distinguishes). -/
def FDen (x y : Float) : Prop := x = y ∨ (x.isNaN = true ∧ y.isNaN = true)

/-- A binary float primitive is the runtime's `f`, assuming the canonical NaN is a NaN. -/
def RFBin (op : FloatPrim) (f : Float → Float → Float) : Prop :=
  rsCanonNaN.isNaN = true → ∀ (a b : Float) (ap : Val → List Val → EvalM Val) (p : Program)
    (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.float op) [.float a, .float b]) p s = .ok (v, s') → ∃ r, v = .float r ∧ FDen (f a b) r

/-- A unary float primitive is the runtime's `f`. -/
def RFUn (op : FloatPrim) (f : Float → Float) : Prop :=
  rsCanonNaN.isNaN = true → ∀ (a : Float) (ap : Val → List Val → EvalM Val) (p : Program)
    (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.float op) [.float a]) p s = .ok (v, s') → ∃ r, v = .float r ∧ FDen (f a) r

/-- A float comparison is the host's `f`. -/
def RFRel (op : FloatPrim) (f : Float → Float → Bool) : Prop :=
  ∀ (a b : Float) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.float op) [.float a, .float b]) p s = .ok (v, s') → v = .bool (f a b)

/-- A float predicate is the host's `f`. -/
def RFPred (op : FloatPrim) (f : Float → Bool) : Prop :=
  ∀ (a : Float) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.float op) [.float a]) p s = .ok (v, s') → v = .bool (f a)

/-- `n as f64` for a `uN`. -/
def RFromU (w : Nat) (op : FloatPrim) : Prop :=
  ∀ (n : Nat) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.float op) [.uint w n]) p s = .ok (v, s') → v = .float (rsUToFloat w n)

/-- `float_from_intN`. -/
def RFromS (w : Nat) (op : FloatPrim) : Prop :=
  ∀ (i : Int) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.float op) [.sint w i]) p s = .ok (v, s') → v = .float (rsSToFloat w i)

/-- The link of a float primitive (the others are not linked). -/
def RustLinkF : FloatPrim → Prop
  | .to_bits => ∀ (a : Float) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap (.float .to_bits) [.float a]) p s = .ok (v, s') → v = .uint 64 (rsFloatToBits a).toNat
  | .of_bits => rsCanonNaN.isNaN = true → ∀ (n : Nat) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap (.float .of_bits) [.uint 64 n]) p s = .ok (v, s') →
      ∃ r, v = .float r ∧ FDen (rsFloatOfBits (UInt64.ofNat n)) r
  | .from_uint8 => RFromU 8 .from_uint8
  | .from_uint16 => RFromU 16 .from_uint16
  | .from_uint32 => RFromU 32 .from_uint32
  | .from_uint64 => RFromU 64 .from_uint64
  | .from_int8 => RFromS 8 .from_int8
  | .from_int16 => RFromS 16 .from_int16
  | .from_int32 => RFromS 32 .from_int32
  | .from_int64 => RFromS 64 .from_int64
  | .add => RFBin .add rsFloatAdd
  | .sub => RFBin .sub rsFloatSub
  | .mul => RFBin .mul rsFloatMul
  | .div => RFBin .div rsFloatDiv
  | .neg => RFUn .neg rsFloatNeg
  | .abs => RFUn .abs rsFloatAbs
  | .sqrt => RFUn .sqrt rsFloatSqrt
  | .floor => RFUn .floor rsFloatFloor
  | .ceil => RFUn .ceil rsFloatCeil
  | .eq => RFRel .eq (fun a b => Float.beq a b)
  | .lt => RFRel .lt (fun a b => decide (a < b))
  | .le => RFRel .le (fun a b => decide (a ≤ b))
  | .is_nan => RFPred .is_nan rsFloatIsNaN
  | .is_inf => RFPred .is_inf rsFloatIsInf
  | _ => False

/-! ### Signed fixed-width operations (`iN`), at the widths the IR evaluates -/

-- model: `n.to_i8_wrapping()` ... `to_i64_wrapping()` of a `Nat` (the runtime's, Correctness/Runtime/Rust.lean).
def hostIWrap (w : Nat) (a : N) : Int :=
  if w = 8 then a.toI8Wrapping else if w = 16 then a.toI16Wrapping
  else if w = 32 then a.toI32Wrapping else a.toI64Wrapping

/-- A binary `sintN` primitive is the host's `f` (on operands in range). -/
def RSBin (w : Nat) (op : String) (f : Int → Int → Int) : Prop :=
  wOk w → ∀ (a b : Int), RsRng w a → RsRng w b → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
    (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.sint w op) [.sint w a, .sint w b]) p s = .ok (v, s') → v = .sint w (f a b)

/-- A `sintN` comparison is the host's `f`. -/
def RSRel (w : Nat) (op : String) (f : Int → Int → Bool) : Prop :=
  wOk w → ∀ (a b : Int), RsRng w a → RsRng w b → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
    (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.sint w op) [.sint w a, .sint w b]) p s = .ok (v, s') → v = .bool (f a b)

/-- `sintN_to_sintT` is `a as iT`. -/
def RSConv (w t : Nat) (op : String) : Prop :=
  wOk w → wOk t → ∀ (a : Int), RsRng w a → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
    (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.sint w op) [.sint w a]) p s = .ok (v, s') → v = .sint t (hostWrapS t a)

/-- The link of a signed fixed-width primitive. -/
def RustLinkS (w : Nat) : String → Prop
  | "add" => RSBin w "add" (fun a b => hostWrapS w (a + b))
  | "sub" => RSBin w "sub" (fun a b => hostWrapS w (a - b))
  | "mul" => RSBin w "mul" (fun a b => hostWrapS w (a * b))
  | "div" => RSBin w "div" (hostSDiv w)
  | "mod" => RSBin w "mod" (hostSMod w)
  | "eq" => RSRel w "eq" (fun a b => decide (a = b))
  | "lt" => RSRel w "lt" (fun a b => decide (a < b))
  | "le" => RSRel w "le" (fun a b => decide (a ≤ b))
  | "neg" => wOk w → ∀ (a : Int), RsRng w a → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap (.sint w "neg") [.sint w a]) p s = .ok (v, s') →
      v = .sint w (hostWrapS w (-a))
  | "of_nat" => wOk w → ∀ (a : N), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap (.sint w "of_nat") [.nat a.val]) p s = .ok (v, s') →
      v = .sint w (hostIWrap w a)
  | "to_sint8" => RSConv w 8 "to_sint8"
  | "to_sint16" => RSConv w 16 "to_sint16"
  | "to_sint32" => RSConv w 32 "to_sint32"
  | "to_sint64" => RSConv w 64 "to_sint64"
  | _ => False

/-- The link of each primitive (`False` for one not linked). -/
def RustLink : Prim → Prop
  | .nat_add => NatBin .nat_add natAdd
  | .nat_sub => NatBin .nat_sub natSub
  | .nat_mul => NatBin .nat_mul natMul
  | .nat_div => NatBin .nat_div natDiv
  | .nat_mod => NatBin .nat_mod natRem
  | .nat_eq => NatRel .nat_eq fun a b => decide (a = b)
  | .nat_lt => NatRel .nat_lt fun a b => hostLt (natCmp a b)
  | .nat_le => NatRel .nat_le fun a b => hostLe (natCmp a b)
  | .int_add => IntBin .int_add intAdd
  | .int_sub => IntBin .int_sub intSub
  | .int_mul => IntBin .int_mul intMul
  | .int_div => IntBin .int_div intDiv
  | .int_mod => IntBin .int_mod intRem
  | .int_eq => IntRel .int_eq fun a b => decide (a = b)
  | .int_lt => IntRel .int_lt fun a b => hostLt (intCmp a b)
  | .int_le => IntRel .int_le fun a b => hostLe (intCmp a b)
  | .list_nil => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_nil []) p s = .ok (v, s') → v = .list listNew
  | .list_cons => ∀ (h : Val) (t : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_cons [h, .list t]) p s = .ok (v, s') → v = .list (listCons h t)
  | .bool_not => BoolUn .bool_not hostNot
  | .bool_and => BoolBin .bool_and hostAnd
  | .bool_or => BoolBin .bool_or hostOr
  | .prod_mk => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_mk [a, b]) p s = .ok (v, s') →
      v = .prod (hostTuple a b).1 (hostTuple a b).2
  | .prod_fst => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_fst [.prod a b]) p s = .ok (v, s') → v = hostFst (hostTuple a b)
  | .prod_snd => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_snd [.prod a b]) p s = .ok (v, s') → v = hostSnd (hostTuple a b)
  | .string_append => ∀ (a b : String) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .string_append [.str a, .str b]) p s = .ok (v, s') → v = .str (hostStrAdd a b)
  | .list_map => ∀ (f : Val) (xs : List Val) (g : Val → Val) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), Denotes1 ap p f xs g →
      runM (evalPrim ap .list_map [f, .list xs]) p s = .ok (v, s') → v = .list (listMap xs g)
  | .list_foldl => ∀ (f init : Val) (xs : List Val) (g : Val → Val → Val)
      (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      Denotes2 ap p f xs g →
      runM (evalPrim ap .list_foldl [f, init, .list xs]) p s = .ok (v, s') → v = listFold xs init g
  | .int_of_nat => ∀ (a : N), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_of_nat [.nat a.val]) p s = .ok (v, s') →
      (Z.ofNat a).Ok ∧ v = .int (Z.ofNat a).val
  | .int_neg => ∀ (a : Z), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_neg [.int a.val]) p s = .ok (v, s') →
      (intNeg a).Ok ∧ v = .int (intNeg a).val
  | .nat_max => NatBin .nat_max (hostMax natCmp)
  | .char_to_nat => ∀ (c : Char) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .char_to_nat [.char c]) p s = .ok (v, s') →
      (natFromU64 (hostCharU64 c)).Ok ∧ v = .nat (natFromU64 (hostCharU64 c)).val
  | .string_length => ∀ (t : String) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), HostLen t.utf8ByteSize →
      runM (evalPrim ap .string_length [.str t]) p s = .ok (v, s') →
      (strLength t).Ok ∧ v = .nat (strLength t).val
  | .list_length => ∀ (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), HostLen xs.length →
      runM (evalPrim ap .list_length [.list xs]) p s = .ok (v, s') →
      (listLength xs).Ok ∧ v = .nat (listLength xs).val
  | .option_get_d => ∀ (o : Option Val) (d : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .option_get_d [.opt o, d]) p s = .ok (v, s') → v = hostUnwrapOr o d
  | .list_append => ∀ (xs ys : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_append [.list xs, .list ys]) p s = .ok (v, s') →
      v = .list (listAppend xs ys)
  | .list_head_d => ∀ (xs : List Val) (d : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_head_d [.list xs, d]) p s = .ok (v, s') → v = listHeadD xs d
  | .list_filter => ∀ (f : Val) (xs : List Val) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), DenotesP ap p f xs g →
      runM (evalPrim ap .list_filter [f, .list xs]) p s = .ok (v, s') → v = .list (listFilter xs g)
  | .nat_repr => ∀ (a : N) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .nat_repr [.nat a.val]) p s = .ok (v, s') → v = .str (natDisplay a)
  | .int_repr => ∀ (a : Z) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .int_repr [.int a.val]) p s = .ok (v, s') → v = .str (intDisplay a)
  | .nat_min => NatBin .nat_min (hostOrdMin natCmp)
  | .int_to_nat => ∀ (a : Z), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_to_nat [.int a.val]) p s = .ok (v, s') →
      (Z.toNat a).Ok ∧ v = .nat (Z.toNat a).val
  | .nat_pow => ∀ (a e : N), a.Ok → e.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .nat_pow [.nat a.val, .nat e.val]) p s = .ok (v, s') →
      ∀ r, natPow a e = some r → r.Ok ∧ v = .nat r.val
  | .string_eq => ∀ (a b : String) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .string_eq [.str a, .str b]) p s = .ok (v, s') →
      v = .bool (hostStrEq a b)
  | .string_push => ∀ (a : String) (c : Char) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .string_push [.str a, .char c]) p s = .ok (v, s') →
      v = .str (strPush a c)
  | .char_eq => ∀ (c d : Char) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .char_eq [.char c, .char d]) p s = .ok (v, s') →
      v = .bool (hostCharEq c d)
  | .char_lt => ∀ (c d : Char) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .char_lt [.char c, .char d]) p s = .ok (v, s') →
      v = .bool (hostCharLt c d)
  | .char_le => ∀ (c d : Char) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .char_le [.char c, .char d]) p s = .ok (v, s') →
      v = .bool (hostCharLe c d)
  | .list_all => ∀ (xs : List Val) (f : Val) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), DenotesQ ap p f xs g →
      runM (evalPrim ap .list_all [.list xs, f]) p s = .ok (v, s') → v = .bool (listAll xs g)
  | .list_any => ∀ (xs : List Val) (f : Val) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), DenotesQ ap p f xs g →
      runM (evalPrim ap .list_any [.list xs, f]) p s = .ok (v, s') → v = .bool (listAny xs g)
  | .option_none => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .option_none []) p s = .ok (v, s') → v = .opt hostNone
  | .option_some => ∀ (a : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .option_some [a]) p s = .ok (v, s') → v = .opt (hostSome a)
  | .list_reverse => ∀ (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .list_reverse [.list xs]) p s = .ok (v, s') →
      v = .list (listReverse xs)
  | .list_range => ∀ (a : N), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .list_range [.nat a.val]) p s = .ok (v, s') →
      ∀ r, listRange a = some r → (∀ x ∈ r, x.Ok) ∧ v = .list (r.map fun x => .nat x.val)
  | .char_of_nat => ∀ (a : N), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .char_of_nat [.nat a.val]) p s = .ok (v, s') →
      v = .char (charOfNat a)
  | .int_nat_abs => ∀ (a : Z), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_nat_abs [.int a.val]) p s = .ok (v, s') →
      (Z.natAbs a).Ok ∧ v = .nat (Z.natAbs a).val
  | .option_is_none => ∀ (o : Option Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .option_is_none [.opt o]) p s = .ok (v, s') →
      v = .bool (hostIsNone o)
  | .list_last => ∀ (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .list_last [.list xs]) p s = .ok (v, s') →
      v = .opt (listLast xs)
  | .array_push => ∀ (xs : List Val) (x : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .array_push [.array xs.toArray, x]) p s = .ok (v, s') →
      v = .array (listPush xs x).toArray
  | .array_get_d => ∀ (xs : List Val) (i : N) (d : Val) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), i.Ok → HostLen xs.length →
      runM (evalPrim ap .array_get_d [.array xs.toArray, .nat i.val, d]) p s = .ok (v, s') →
      v = listGetD xs i d
  | .list_sum =>
      (∀ (l : List N), (∀ x ∈ l, x.Ok) → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
        (s s' : EvalState) (v : Val),
        runM (evalPrim ap .list_sum [.list (l.map fun x => Val.nat x.val)]) p s = .ok (v, s') →
        (listSumNat l).Ok ∧ v = .nat (listSumNat l).val) ∧
      (∀ (l : List Z), (∀ x ∈ l, x.Ok) → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
        (s s' : EvalState) (v : Val),
        runM (evalPrim ap .list_sum [.list (l.map fun x => Val.int x.val)]) p s = .ok (v, s') →
        (listSumInt l).Ok ∧ (v = .int (listSumInt l).val ∨ (l = [] ∧ v = .nat 0)))
  | .uint w "add" => UBin "add" w (hostWrapAdd w)
  | .uint w "sub" => UBin "sub" w (hostWrapSub w)
  | .uint w "mul" => UBin "mul" w (hostWrapMul w)
  | .uint w "div" => UBin "div" w hostUDiv
  | .uint w "mod" => UBin "mod" w hostUMod
  | .uint w "eq" => URel "eq" w fun x y => decide (x = y)
  | .uint w "lt" => URel "lt" w fun x y => decide (x < y)
  | .uint w "le" => URel "le" w fun x y => decide (x ≤ y)
  | .uint w "to_nat" => wOk w → ∀ (x : Nat), x < 2 ^ w → ∀ (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap (.uint w "to_nat") [.uint w x]) p s = .ok (v, s') →
      (natFromU64 x).Ok ∧ v = .nat (natFromU64 x).val
  | .uint w "of_nat" => wOk w → ∀ (a : N), a.Ok → ∀ (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap (.uint w "of_nat") [.nat a.val]) p s = .ok (v, s') →
      v = .uint w (hostUWrap w a)
  | .except_ok => ∀ (a : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .except_ok [a]) p s = .ok (v, s') → v = .exc (hostOk a)
  | .except_error => ∀ (a : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .except_error [a]) p s = .ok (v, s') → v = .exc (hostErr a)
  | .list_head => ∀ (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .list_head [.list xs]) p s = .ok (v, s') →
      v = .opt (listHead xs)
  | .list_take => ∀ (n : N) (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), n.Ok → HostLen xs.length →
      runM (evalPrim ap .list_take [.nat n.val, .list xs]) p s = .ok (v, s') → v = .list (listTake xs n)
  | .list_dropn => ∀ (n : N) (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), n.Ok → HostLen xs.length →
      runM (evalPrim ap .list_dropn [.nat n.val, .list xs]) p s = .ok (v, s') → v = .list (listDrop xs n)
  | .list_erase_idx => ∀ (xs : List Val) (i : N) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), i.Ok → HostLen xs.length →
      runM (evalPrim ap .list_erase_idx [.list xs, .nat i.val]) p s = .ok (v, s') →
      v = .list (listEraseIdx xs i)
  | .nat_shl => ∀ (a b : N), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .nat_shl [.nat a.val, .nat b.val]) p s = .ok (v, s') →
      ∀ r, natShl a b = some r → r.Ok ∧ v = .nat r.val
  | .nat_shr => ∀ (a b : N), a.Ok → b.Ok → Huge a.val → ∀ (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .nat_shr [.nat a.val, .nat b.val]) p s = .ok (v, s') →
      (natShr a b).Ok ∧ v = .nat (natShr a b).val
  | .array_extract => ∀ (xs : List Val) (a b : N) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), a.Ok → b.Ok → HostLen xs.length →
      runM (evalPrim ap .array_extract [.array xs.toArray, .nat a.val, .nat b.val]) p s = .ok (v, s') →
      v = .array (listExtract xs a b).toArray
  | .option_map => ∀ (f : Val) (o : Option Val) (g : Val → Val) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), Denotes1 ap p f o.toList g →
      runM (evalPrim ap .option_map [f, .opt o]) p s = .ok (v, s') → v = .opt (hostOptMap o g)
  | .string_to_list => ∀ (t : String) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .string_to_list [.str t]) p s = .ok (v, s') →
      v = .list ((strChars t).map Val.char)
  | .panic_unless => ∀ (ok : Bool) (m e : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .panic_unless [.bool ok, m, e]) p s = .ok (v, s') →
      v = rsPanicUnless ok m e
  | .list_get_bang => ∀ (t : Name) (c : String) (fs : List (String × Val)) (d a : Val) (xs : List Val)
      (i : N) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      fs.lookup "default" = some d → (a = .array xs.toArray ∨ a = .list xs) → i.Ok → HostLen xs.length →
      runM (evalPrim ap .list_get_bang [.rec_ t c fs, a, .nat i.val]) p s = .ok (v, s') →
      v = listGetD xs i d
  | .array_size => ∀ (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), HostLen xs.length →
      runM (evalPrim ap .array_size [.array xs.toArray]) p s = .ok (v, s') →
      (listLength xs).Ok ∧ v = .nat (listLength xs).val
  | .list_is_empty => ∀ (a : Val) (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), (a = .array xs.toArray ∨ a = .list xs) →
      runM (evalPrim ap .list_is_empty [a]) p s = .ok (v, s') → v = .bool (hostIsEmpty xs)
  | .string_of_list => ∀ (cs : List Char) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .string_of_list [.list (cs.map Val.char)]) p s = .ok (v, s') →
      v = .str (hostCollectString cs)
  | .array_empty => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .array_empty []) p s = .ok (v, s') → v = .array (listNew : List Val).toArray
  | .array_get => ∀ (xs : List Val) (i : N) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), i.Ok → HostLen xs.length →
      runM (evalPrim ap .array_get [.array xs.toArray, .nat i.val]) p s = .ok (v, s') → listAt xs i = some v
  | .char_val => ∀ (c : Char) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .char_val [.char c]) p s = .ok (v, s') →
      v = .uint 32 (hostCharU32 c)
  | .enum_eq => ∀ (t : Name) (c : String) (fs : List (String × Val)) (t' : Name) (d : String)
      (fs' : List (String × Val)) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), fs = [] → fs' = [] →
      runM (evalPrim ap .enum_eq [.rec_ t c fs, .rec_ t' d fs']) p s = .ok (v, s') →
      v = .bool (hostEnumEq c d)
  | .panic => ∀ (m d : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .panic [m, d]) p s = .ok (v, s') → v = rsPanic m d
  | .option_is_some => ∀ (o : Option Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .option_is_some [.opt o]) p s = .ok (v, s') →
      v = .bool (hostIsSome o)
  | .list_find => ∀ (f : Val) (xs : List Val) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), DenotesP ap p f xs g →
      runM (evalPrim ap .list_find [f, .list xs]) p s = .ok (v, s') → v = .opt (listFind xs g)
  | .list_partition => ∀ (f : Val) (xs : List Val) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), DenotesP ap p f xs g →
      runM (evalPrim ap .list_partition [f, .list xs]) p s = .ok (v, s') →
      v = .prod (.list (listPartition xs g).1) (.list (listPartition xs g).2)
  | .list_foldr => ∀ (f init : Val) (xs : List Val) (g : Val → Val → Val)
      (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val), Denotes2R ap p f xs g →
      runM (evalPrim ap .list_foldr [f, init, .list xs]) p s = .ok (v, s') → v = listFoldr xs init g
  | .list_zip => ∀ (xs ys : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .list_zip [.list xs, .list ys]) p s = .ok (v, s') →
      v = .list ((listZip xs ys).map fun q => .prod q.1 q.2)
  | .list_zip_with => ∀ (f : Val) (xs ys : List Val) (g : Val → Val → Val)
      (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val), DenotesZ ap p f xs ys g →
      runM (evalPrim ap .list_zip_with [f, .list xs, .list ys]) p s = .ok (v, s') →
      v = .list (listZipWith xs ys g)
  | .list_filter_map => ∀ (f : Val) (xs : List Val) (g : Val → Option Val)
      (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      Denotes1 ap p f xs (fun x => .opt (g x)) →
      runM (evalPrim ap .list_filter_map [f, .list xs]) p s = .ok (v, s') → v = .list (listFilterMap xs g)
  | .array_set => ∀ (xs : List Val) (i : N) (x : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), i.Ok → HostLen xs.length →
      runM (evalPrim ap .array_set [.array xs.toArray, .nat i.val, x]) p s = .ok (v, s') →
      v = .array (listSet xs i x).toArray
  | .array_modify => ∀ (xs : List Val) (i : N) (f : Val) (g : Val → Val) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), i.Ok → HostLen xs.length → Denotes1 ap p f xs g →
      runM (evalPrim ap .array_modify [.array xs.toArray, .nat i.val, f]) p s = .ok (v, s') →
      v = .array (listModify xs i g).toArray
  | .string_intercalate => ∀ (sep : String) (xs : List String) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .string_intercalate [.str sep, .list (xs.map Val.str)]) p s = .ok (v, s') →
      v = .str (strIntercalate sep xs)
  | .float op => RustLinkF op
  | .sint w op => RustLinkS w op
  | _ => False

/-! ## The arms, from an ok run of `evalPrim` -/

section
variable {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v : Val}

theorem nat_bin {op : Prim} {rt : N → N → N} {f : Nat → Nat → Nat}
    (harm : ∀ {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (f x y) ∧ s' = s)
    (hspec : ∀ {a b : N}, a.Ok → b.Ok → (rt a b).Ok ∧ (rt a b).val = f a.val b.val)
    {a b : N} (ha : a.Ok) (hb : b.Ok) (h : runM (evalPrim ap op [.nat a.val, .nat b.val]) p s = .ok (v, s')) :
    (rt a b).Ok ∧ v = .nat (rt a b).val := by
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  obtain ⟨hok, hval⟩ := hspec ha hb
  exact ⟨hok, by rw [hv, hval]⟩

theorem int_bin {op : Prim} {rt : Z → Z → Z} {f : Int → Int → Int}
    (harm : ∀ {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (f x y) ∧ s' = s)
    (hspec : ∀ {a b : Z}, a.Ok → b.Ok → (rt a b).Ok ∧ (rt a b).val = f a.val b.val)
    {a b : Z} (ha : a.Ok) (hb : b.Ok) (h : runM (evalPrim ap op [.int a.val, .int b.val]) p s = .ok (v, s')) :
    (rt a b).Ok ∧ v = .int (rt a b).val := by
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  have ex : x = a.val := by
    rcases hx with hx | ⟨n, hn, _⟩
    · cases hx; rfl
    · cases hn
  have ey : y = b.val := by
    rcases hy with hy | ⟨n, hn, _⟩
    · cases hy; rfl
    · cases hn
  subst ex ey
  obtain ⟨hok, hval⟩ := hspec ha hb
  exact ⟨hok, by rw [hv, hval]⟩

theorem intV_int {x y : Int} (h : IntV (.int y) x) : x = y := by
  rcases h with h | ⟨n, hn, _⟩
  · cases h; rfl
  · cases hn

theorem lt_iff_hostLt (x y : Nat) : decide (x < y) = hostLt (compare x y) := by
  unfold hostLt
  by_cases h : x < y
  · simp [h, Nat.compare_eq_lt.mpr h]
  · have : compare x y ≠ .lt := fun h' => h (Nat.compare_eq_lt.mp h')
    simp [h, this]

theorem le_iff_hostLe (x y : Nat) : decide (x ≤ y) = hostLe (compare x y) := by
  unfold hostLe
  by_cases h : x ≤ y
  · have : compare x y ≠ .gt := fun h' => by have := Nat.compare_eq_gt.mp h'; omega
    simp [h, this]
  · have : compare x y = .gt := Nat.compare_eq_gt.mpr (by omega)
    simp [h, this]

theorem int_lt_iff_hostLt (x y : Int) : decide (x < y) = hostLt (compare x y) := by
  unfold hostLt
  by_cases h : x < y
  · simp [h, Int.compare_eq_lt.mpr h]
  · have : compare x y ≠ .lt := fun h' => h (Int.compare_eq_lt.mp h')
    simp [h, this]

theorem int_le_iff_hostLe (x y : Int) : decide (x ≤ y) = hostLe (compare x y) := by
  unfold hostLe
  by_cases h : x ≤ y
  · have : compare x y ≠ .gt := fun h' => by have := Int.compare_eq_gt.mp h'; omega
    simp [h, this]
  · have : compare x y = .gt := Int.compare_eq_gt.mpr (by omega)
    simp [h, this]

theorem arms_list_cons_list {h : Val} {t : List Val}
    (hr : runM (evalPrimArms ap .list_cons [h, .list t]) p s = .ok (v, s')) : v = .list (h :: t) := by
  unfold evalPrimArms at hr
  dsimp only at hr
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
  have h1' : (Except.ok ((t, false), s) : Res (List Val × Bool)) = .ok ((xs, arr), s1) := h1
  cases h1'
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  rfl


theorem arms_bool_bin {op : Prim} {f : Bool → Bool → Bool} {x y : Bool}
    (hbody : ∀ {a b : Val}, runM (evalPrimArms ap op [a, b]) p s =
      runM (do let x ← boolOf a; let y ← boolOf b; pure (Val.bool (f x y)) : EvalM Val) p s)
    (hr : runM (evalPrimArms ap op [.bool x, .bool y]) p s = .ok (v, s')) : v = .bool (f x y) := by
  rw [hbody] at hr
  obtain ⟨x', y', s1, s2, hx, hy, rfl, -⟩ := bin_arm hr
  obtain ⟨hx', rfl⟩ := boolOf_ok' hx
  obtain ⟨hy', rfl⟩ := boolOf_ok' hy
  cases hx'; cases hy'
  rfl

theorem mapM_denotes {ap : Val → List Val → EvalM Val} {p : Program} {f : Val} {g : Val → Val} :
    ∀ (xs : List Val) (s : EvalState) (rs : List Val) (s' : EvalState),
      Denotes1 ap p f xs g →
      runM (xs.mapM fun x => ap f [x]) p s = .ok (rs, s') → rs = xs.map g := by
  intro xs
  induction xs with
  | nil =>
    intro s rs s' _ h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    rfl
  | cons x xs ih =>
    intro s rs s' hd h
    simp only [List.mapM_cons] at h
    obtain ⟨y, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨ys, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok' h4
    have hy := hd x List.mem_cons_self s s1 y h1
    have hys := ih s1 ys s2 (fun z hz => hd z (List.mem_cons_of_mem _ hz)) h3
    rw [← hy, hys]; rfl

theorem foldlM_denotes {ap : Val → List Val → EvalM Val} {p : Program} {f : Val} {g : Val → Val → Val} :
    ∀ (xs : List Val) (init : Val) (s : EvalState) (v : Val) (s' : EvalState),
      Denotes2 ap p f xs g →
      runM (xs.foldlM (fun acc x => ap f [acc, x]) init) p s = .ok (v, s') →
      v = xs.foldl g init := by
  intro xs
  induction xs with
  | nil =>
    intro init s v s' _ h
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    rfl
  | cons x xs ih =>
    intro init s v s' hd h
    simp only [List.foldlM_cons] at h
    obtain ⟨a, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    have ha := hd init x List.mem_cons_self s s1 a h1
    have := ih a s1 v s' (fun c z hz => hd c z (List.mem_cons_of_mem _ hz)) h2
    rw [this, ← ha]; rfl

theorem charOf_ok' {c : Char} (h : runM (charOf a) p s = .ok (c, s1)) : a = .char c ∧ s1 = s := by
  cases a <;> simp only [charOf] at h <;> first
    | (cases h; exact ⟨rfl, rfl⟩)
    | exact (runM_failWith_ne h).elim

theorem optOf_ok' {o : Option Val} (h : runM (optOf a) p s = .ok (o, s1)) : a = .opt o ∧ s1 = s := by
  cases a <;> simp only [optOf] at h <;> first
    | (cases h; exact ⟨rfl, rfl⟩)
    | exact (runM_failWith_ne h).elim

theorem keep_denotes {ap : Val → List Val → EvalM Val} {p : Program} {f : Val} {g : Val → Bool} :
    ∀ (xs : List Val) (s : EvalState) (ks : List Bool) (s' : EvalState),
      DenotesP ap p f xs g →
      runM (decideAll ap f xs) p s = .ok (ks, s') → ks = xs.map g := by
  intro xs
  induction xs with
  | nil =>
    intro s ks s' _ h
    unfold decideAll at h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    rfl
  | cons x xs ih =>
    intro s ks s' hd h
    unfold decideAll at h
    simp only [List.mapM_cons] at h
    obtain ⟨b, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨bs, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok' h4
    obtain ⟨w, s0, hw, h5⟩ := runM_bind_inv _ _ _ _ _ _ h1
    obtain ⟨hwb, -⟩ := boolOf_ok' h5
    subst hwb
    have hb := hd x List.mem_cons_self s s0 b hw
    have := ih s1 bs s2 (fun z hz => hd z (List.mem_cons_of_mem _ hz)) h3
    rw [this, ← hb]; rfl

theorem filter_zip (g : Val → Bool) :
    ∀ xs : List Val, ((xs.zip (xs.map g)).filter (·.2) |>.map (·.1)) = xs.filter g := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hg : g x <;> simp [List.zip_cons_cons, List.filter_cons, hg, ih]

theorem mapM_det {α β : Type} {p : Program} {f : α → EvalM β} {g : α → β} :
    ∀ (xs : List α) (s : EvalState) (rs : List β) (s' : EvalState),
      (∀ x ∈ xs, ∀ (s1 s2 : EvalState) (y : β), runM (f x) p s1 = .ok (y, s2) → y = g x) →
      runM (xs.mapM f) p s = .ok (rs, s') → rs = xs.map g := by
  intro xs
  induction xs with
  | nil =>
    intro s rs s' _ h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    rfl
  | cons x xs ih =>
    intro s rs s' hd h
    simp only [List.mapM_cons] at h
    obtain ⟨y, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨ys, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok' h4
    have hy := hd x List.mem_cons_self s s1 y h1
    have hys := ih s1 ys s2 (fun z hz => hd z (List.mem_cons_of_mem _ hz)) h3
    rw [hy, hys]; rfl

end

/-! ## The table, entry by entry -/

theorem link_nat_add : RustLink .nat_add := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_add (fun ha hb => natAdd_spec ha hb) ha hb h
theorem link_nat_sub : RustLink .nat_sub := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_sub (fun ha hb => natSub_spec ha hb) ha hb h
theorem link_nat_mul : RustLink .nat_mul := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_mul (fun ha hb => natMul_spec ha hb) ha hb h
theorem link_nat_div : RustLink .nat_div := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_div (fun ha hb => natDiv_spec ha hb) ha hb h
theorem link_nat_mod : RustLink .nat_mod := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_mod (fun ha hb => natRem_spec ha hb) ha hb h

theorem link_nat_eq : RustLink .nat_eq := by
  intro a b ha hb ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv]; dsimp only; rw [natEq_spec ha hb]

theorem link_nat_lt : RustLink .nat_lt := by
  intro a b ha hb ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_lt (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv]; dsimp only; rw [natCmp_spec ha hb, lt_iff_hostLt]

theorem link_nat_le : RustLink .nat_le := by
  intro a b ha hb ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_le (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv]; dsimp only; rw [natCmp_spec ha hb, le_iff_hostLe]

theorem link_int_add : RustLink .int_add := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_add (fun ha hb => intAdd_spec ha hb) ha hb h
theorem link_int_sub : RustLink .int_sub := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_sub (fun ha hb => intSub_spec ha hb) ha hb h
theorem link_int_mul : RustLink .int_mul := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_mul (fun ha hb => intMul_spec ha hb) ha hb h
theorem link_int_div : RustLink .int_div := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_div (fun ha hb => intDiv_spec ha hb) ha hb h
theorem link_int_mod : RustLink .int_mod := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_mod (fun ha hb => intRem_spec ha hb) ha hb h

theorem link_int_eq : RustLink .int_eq := by
  intro a b ha hb ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_int_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  rw [hv]; dsimp only; rw [intEq_spec ha hb]

theorem link_int_lt : RustLink .int_lt := by
  intro a b _ _ ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_int_lt (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  rw [hv]; dsimp only; rw [intCmp_spec, int_lt_iff_hostLt]

theorem link_int_le : RustLink .int_le := by
  intro a b _ _ ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_int_le (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  rw [hv]; dsimp only; rw [intCmp_spec, int_le_iff_hostLe]

theorem link_list_nil : RustLink .list_nil := fun _ _ _ _ _ h =>
  (arms_list_nil (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem link_list_cons : RustLink .list_cons := fun _ _ _ _ _ _ _ h =>
  arms_list_cons_list (evalPrim_ok _ _ _ _ _ _ _ h)

theorem link_bool_not : RustLink .bool_not := by
  intro a ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_bool_not (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx
  exact hv

theorem link_bool_and : RustLink .bool_and := fun _ _ _ _ _ _ _ h =>
  arms_bool_bin (f := hostAnd) (fun {_ _} => by unfold evalPrimArms; rfl) (evalPrim_ok _ _ _ _ _ _ _ h)

theorem link_bool_or : RustLink .bool_or := fun _ _ _ _ _ _ _ h =>
  arms_bool_bin (f := hostOr) (fun {_ _} => by unfold evalPrimArms; rfl) (evalPrim_ok _ _ _ _ _ _ _ h)

theorem link_prod_mk : RustLink .prod_mk := fun a b _ _ _ _ _ h => by
  obtain ⟨hv, -⟩ := arms_prod_mk (evalPrim_ok _ _ _ _ _ _ _ h)
  exact hv

theorem link_prod_fst : RustLink .prod_fst := fun a b _ _ _ _ _ h => by
  obtain ⟨x, y, hxy, hv, -⟩ := arms_prod_fst (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hxy
  exact hv

theorem link_prod_snd : RustLink .prod_snd := fun a b _ _ _ _ _ h => by
  obtain ⟨x, y, hxy, hv, -⟩ := arms_prod_snd (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hxy
  exact hv

theorem link_string_append : RustLink .string_append := fun a b _ _ _ _ _ h => by
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_string_append (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact hv

theorem link_list_map : RustLink .list_map := by
  intro f xs g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h
  dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have h1' : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases h1'
  obtain ⟨rs, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := mapM_denotes xs s rs s2 hd h3
  rw [this]
  rfl

theorem link_list_foldl : RustLink .list_foldl := by
  intro f init xs g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h
  dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have h1' : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases h1'
  exact foldlM_denotes xs init s v s' hd h2

theorem link_int_of_nat : RustLink .int_of_nat := by
  intro a ha ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_int_of_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx
  obtain ⟨hok, hval⟩ := Z.ofNat_spec ha
  exact ⟨hok, by rw [hv, hval]; rfl⟩

theorem link_int_neg : RustLink .int_neg := by
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxa, -⟩ := intOf_ok hx
  have ex : x = a.val := intV_int hxa
  obtain ⟨hok, hval⟩ := intNeg_spec ha
  exact ⟨hok, by rw [hv, hval, ex]; rfl⟩

theorem link_nat_max : RustLink .nat_max := by
  intro a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  obtain ⟨hyb, -⟩ := natOf_ok hy
  cases hxa; cases hyb
  have hc := natCmp_spec ha hb
  unfold hostMax
  rw [hc]
  by_cases hgt : a.val > b.val
  · have : compare a.val b.val = .gt := Nat.compare_eq_gt.mpr hgt
    simp only [this, beq_self_eq_true, if_true]
    refine ⟨ha, ?_⟩
    rw [hv]; simp [Nat.max_def]; omega
  · have : compare a.val b.val ≠ .gt := fun h' => hgt (Nat.compare_eq_gt.mp h')
    simp only [this, beq_iff_eq, if_false]
    refine ⟨hb, ?_⟩
    rw [hv]; simp [Nat.max_def]; omega

theorem link_char_to_nat : RustLink .char_to_nat := by
  intro c ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxc, -⟩ := charOf_ok' hx
  cases hxc
  refine ⟨?_, by rw [hv]; rfl⟩
  have h32 := c.val.toNat_lt
  have : (2 : Nat) ^ 32 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  show c.val.toNat < 2 ^ 64
  omega

theorem link_string_length : RustLink .string_length := by
  intro t ap p s s' v hl h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxs, -⟩ := strOf_ok hx
  cases hxs
  obtain ⟨hok, hval⟩ := strLength_spec t hl
  exact ⟨hok, by rw [hv, hval]⟩

theorem link_list_length : RustLink .list_length := by
  intro xs ap p s s' v hl h
  obtain ⟨l, hxs, hv, -⟩ := arms_list_length (evalPrim_ok _ _ _ _ _ _ _ h)
  have : l = xs := by
    rcases hxs with h1 | h1
    · cases h1; rfl
    · cases h1
  subst this
  obtain ⟨hok, hval⟩ := listLength_spec l hl
  exact ⟨hok, by rw [hv, hval]⟩

theorem link_option_get_d : RustLink .option_get_d := by
  intro o d ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨hxo, -⟩ := optOf_ok' hx
  cases hxo
  obtain ⟨rfl, -⟩ := runM_pure_ok' hv
  rfl

theorem link_list_append : RustLink .list_append := by
  intro xs ys ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨as, a1⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨⟨bs, a2⟩, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((as, a1), s1) := h1
  have e2 : (Except.ok ((ys, false), s1) : Res (List Val × Bool)) = .ok ((bs, a2), s2) := h3
  cases e1; cases e2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  show _ = Val.list (listAppend xs ys)
  rw [listAppend_correct]
  rfl

theorem link_list_head_d : RustLink .list_head_d := by
  intro xs d ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨as, a1⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((as, a1), s1) := h1
  cases e1
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  rw [listHeadD_correct]

theorem link_list_filter : RustLink .list_filter := by
  intro f xs g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨keep, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := keep_denotes xs s keep s2 hd h3
  subst this
  show _ = Val.list (listFilter xs g)
  rw [listFilter_correct, ← filter_zip]
  rfl

theorem link_nat_repr : RustLink .nat_repr := by
  intro a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  cases hxa
  rw [hv, natDisplay_spec]

theorem link_int_repr : RustLink .int_repr := by
  intro a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxa, -⟩ := intOf_ok hx
  rw [intV_int hxa] at hv
  rw [hv, intDisplay_spec]

theorem link_nat_min : RustLink .nat_min := by
  intro a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  obtain ⟨hyb, -⟩ := natOf_ok hy
  cases hxa; cases hyb
  have hc := natCmp_spec ha hb
  unfold hostOrdMin
  rw [hc]
  by_cases hgt : a.val > b.val
  · have : compare a.val b.val = .gt := Nat.compare_eq_gt.mpr hgt
    simp only [this, beq_self_eq_true, if_true]
    refine ⟨hb, ?_⟩
    rw [hv]; simp [Nat.min_def]; omega
  · have : compare a.val b.val ≠ .gt := fun h' => hgt (Nat.compare_eq_gt.mp h')
    simp only [this, beq_iff_eq, if_false]
    refine ⟨ha, ?_⟩
    rw [hv]; simp [Nat.min_def]; omega

theorem link_int_to_nat : RustLink .int_to_nat := by
  intro a ha ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_int_to_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx] at hv
  obtain ⟨hok, hval⟩ := Z.toNat_spec ha
  exact ⟨hok, by rw [hv, hval]⟩

theorem link_nat_pow : RustLink .nat_pow := by
  intro a e ha he ap p s s' v h r hr
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  obtain ⟨hyb, -⟩ := natOf_ok hy
  cases hxa; cases hyb
  obtain ⟨hok, hval⟩ := (natPow_spec ha he).1 r hr
  exact ⟨hok, by rw [hv, hval]; rfl⟩

theorem link_string_eq : RustLink .string_eq := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_string_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv]
  unfold hostStrEq
  congr 1
  apply decide_eq_decide.mpr
  exact ⟨fun h => by rw [h], fun h => String.ext_iff.mpr (by simpa using h)⟩

theorem link_string_push : RustLink .string_push := by
  intro a c ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := strOf_ok hx
  obtain ⟨hyb, -⟩ := charOf_ok' hy
  cases hxa; cases hyb
  rw [hv, strPush_spec]

theorem link_char_eq : RustLink .char_eq := by
  intro c d ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_char_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv]
  unfold hostCharEq
  congr 1

theorem link_char_lt : RustLink .char_lt := by
  intro c d ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := charOf_ok' hx
  obtain ⟨hyb, -⟩ := charOf_ok' hy
  cases hxa; cases hyb
  rw [hv]
  rfl

theorem link_char_le : RustLink .char_le := by
  intro c d ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := charOf_ok' hx
  obtain ⟨hyb, -⟩ := charOf_ok' hy
  cases hxa; cases hyb
  rw [hv]
  rfl

theorem link_list_all : RustLink .list_all := by
  intro xs f g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨keep, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := keep_denotes xs s keep s2 hd h3
  subst this
  rw [listAll_correct]
  simp [List.all_map, Function.comp_def]

theorem link_list_any : RustLink .list_any := by
  intro xs f g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨keep, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := keep_denotes xs s keep s2 hd h3
  subst this
  rw [listAny_correct]
  simp [List.any_map, Function.comp_def]

theorem link_option_none : RustLink .option_none := by
  intro ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨rfl, -⟩ := runM_pure_ok' h
  rfl

theorem link_option_some : RustLink .option_some := by
  intro a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨rfl, -⟩ := runM_pure_ok' h
  rfl

theorem link_list_reverse : RustLink .list_reverse := by
  intro xs ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  rw [listReverse_correct]
  rfl

theorem link_list_range : RustLink .list_range := by
  intro a ha ap p s s' v h r hr
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  cases hxa
  have hlt : a.val < 2 ^ 64 := by
    by_cases hge : a.val < 2 ^ 64
    · exact hge
    · have := (listRange_correct ha).2 (by omega)
      rw [this] at hr
      cases hr
  obtain ⟨r', hr', hmap, hok⟩ := (listRange_correct ha).1 hlt
  rw [hr'] at hr
  cases hr
  refine ⟨hok, ?_⟩
  rw [hv, ← hmap, List.map_map]
  rfl

theorem link_char_of_nat : RustLink .char_of_nat := by
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  cases hxa
  rw [hv, charOfNat_correct ha]

theorem link_int_nat_abs : RustLink .int_nat_abs := by
  intro a ha ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_int_nat_abs (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx] at hv
  obtain ⟨hok, hval⟩ := Z.natAbs_spec ha
  exact ⟨hok, by rw [hv, hval]⟩

theorem link_option_is_none : RustLink .option_is_none := by
  intro o ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxo, -⟩ := optOf_ok' hx
  cases hxo
  exact hv

theorem link_list_last : RustLink .list_last := by
  intro xs ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok (x, s1) := hx
  cases e1
  rw [hv, listLast_correct]

theorem link_array_push : RustLink .array_push := by
  intro xs x ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨arr, s1, h1, hv, -⟩ := un_arm h
  obtain ⟨rfl, -⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p s = .ok (arr, s1) from h1)
  rw [hv]
  show Val.array (xs.toArray.push x) = Val.array (listPush xs x).toArray
  rw [listPush_correct]
  simp

theorem link_array_get_d : RustLink .array_get_d := by
  intro xs i d ap p s s' v hi hl h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨arr, n, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨rfl, -⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p s = .ok (arr, s1) from hx)
  obtain ⟨hn, -⟩ := natOf_ok hy
  cases hn
  rw [hv, listGetD_correct hi xs d hl]
  simp [List.getD_eq_getElem?_getD]

theorem arms_ret {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v w : Val}
    {op : Prim} {args : List Val} (hr : runM (evalPrimArms ap op args) p s = .ok (w, s))
    (h : runM (evalPrim ap op args) p s = .ok (v, s')) : v = w := by
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [hr] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem link_string_to_list : RustLink .string_to_list := by
  intro t ap p s s' v h
  exact arms_ret (by unfold evalPrimArms; rfl) h

theorem link_panic_unless : RustLink .panic_unless := by
  intro ok m e ap p s s' v h
  exact arms_ret (by unfold evalPrimArms; rfl) h

theorem link_char_val : RustLink .char_val := by
  intro c ap p s s' v h
  exact arms_ret (by unfold evalPrimArms; rfl) h

theorem link_list_is_empty : RustLink .list_is_empty := by
  intro a xs ap p s s' v ha h
  have e : runM (evalPrimArms ap .list_is_empty [a]) p s = .ok (.bool xs.isEmpty, s) := by
    rcases ha with rfl | rfl <;> (unfold evalPrimArms; rfl)
  rw [arms_ret e h]
  unfold hostIsEmpty
  cases xs <;> rfl

theorem link_array_size : RustLink .array_size := by
  intro xs ap p s s' v hl h
  obtain ⟨l, hxs, hv, -⟩ := arms_array_size (evalPrim_ok _ _ _ _ _ _ _ h)
  have : l = xs := by
    rcases hxs with h1 | h1
    · cases h1
    · have h2 : xs.toArray = l.toArray := by injection h1
      have := congrArg Array.toList h2
      simpa using this.symm
  subst this
  obtain ⟨hok, hval⟩ := listLength_spec l hl
  exact ⟨hok, by rw [hv, hval]⟩

theorem link_list_get_bang : RustLink .list_get_bang := by
  intro t c fs d a xs i ap p s s' v hd ha hi hl h
  have e : runM (evalPrimArms ap .list_get_bang [.rec_ t c fs, a, .nat i.val]) p s =
      .ok (xs[i.val]?.getD d, s) := by
    rcases ha with rfl | rfl
    all_goals
      unfold evalPrimArms; dsimp only [seqOf, natOf]
      simp only [pure_bind]
      cases hx : xs[i.val]? with
      | some w => rfl
      | none => simp only [hd]; rfl
  rw [arms_ret e h, listGetD_correct hi xs d hl]
  simp [List.getD_eq_getElem?_getD]

theorem find_zip (g : Val → Bool) :
    ∀ xs : List Val, ((xs.zip (xs.map g)).find? (·.2) |>.map (·.1)) = xs.find? g := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hg : g x <;> simp [List.zip_cons_cons, List.find?_cons, hg, ih]

theorem filter_not_zip (g : Val → Bool) :
    ∀ xs : List Val, ((xs.zip (xs.map g)).filter (!·.2) |>.map (·.1)) = xs.filter (fun x => !g x) := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hg : g x <;> simp [List.zip_cons_cons, List.filter_cons, hg, ih]

theorem foldrM_denotes {ap : Val → List Val → EvalM Val} {p : Program} {f : Val} {g : Val → Val → Val} :
    ∀ (xs : List Val) (init : Val) (s : EvalState) (v : Val) (s' : EvalState),
      Denotes2R ap p f xs g →
      runM (xs.foldrM (fun x acc => ap f [x, acc]) init) p s = .ok (v, s') →
      v = xs.foldr g init := by
  intro xs
  induction xs with
  | nil =>
    intro init s v s' _ h
    simp only [List.foldrM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    rfl
  | cons x xs ih =>
    intro init s v s' hd h
    simp only [List.foldrM_cons] at h
    obtain ⟨a, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    have ha := ih init s a s1 (fun y hy a' s1' s2' z hz => hd y (List.mem_cons_of_mem _ hy) a' s1' s2' z hz) h1
    have := hd x List.mem_cons_self a s1 s' v h2
    rw [List.foldr_cons, ← ha]
    exact this.symm

theorem mapM_opt {ap : Val → List Val → EvalM Val} {p : Program} {f : Val} {g : Val → Option Val} :
    ∀ (xs : List Val) (s : EvalState) (rs : List (Option Val)) (s' : EvalState),
      Denotes1 ap p f xs (fun x => .opt (g x)) →
      runM (xs.mapM fun x => do optOf (← ap f [x])) p s = .ok (rs, s') → rs = xs.map g := by
  intro xs
  induction xs with
  | nil =>
    intro s rs s' _ h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    rfl
  | cons x xs ih =>
    intro s rs s' hd h
    simp only [List.mapM_cons] at h
    obtain ⟨y, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨ys, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok' h4
    obtain ⟨w, s0, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h1
    obtain ⟨hy, -⟩ := optOf_ok' h6
    have hw := hd x List.mem_cons_self s s0 w h5
    have hys := ih s1 ys s2 (fun z hz => hd z (List.mem_cons_of_mem _ hz)) h3
    rw [hys]
    have : Val.opt y = Val.opt (g x) := by rw [← hy, ← hw]
    cases this
    rfl

theorem mapM_strOf (xs : List String) (p : Program) (s : EvalState) :
    runM ((xs.map Val.str).mapM strOf) p s = .ok (xs, s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons]
    rw [runM_bind_ok _ _ p s x s rfl]
    show runM ((xs.map Val.str).mapM strOf >>= fun ys => pure (x :: ys)) p s = _
    rw [runM_bind_ok _ _ p s xs s ih]
    rfl

theorem string_intercalate_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState)
    (sep : String) (xs : List String) :
    runM (evalPrimArms ap .string_intercalate [.str sep, .list (xs.map Val.str)]) p s =
      .ok (.str (String.intercalate sep xs), s) := by
  unfold evalPrimArms; dsimp only
  show runM (((xs.map Val.str).mapM strOf) >>= fun parts => pure (Val.str (String.intercalate sep parts))) p s = _
  rw [runM_bind_ok _ _ p s xs s (mapM_strOf xs p s)]
  rfl

theorem link_enum_eq : RustLink .enum_eq := by
  intro t c fs t' d fs' ap p s s' v _ _ h
  exact arms_ret (by unfold evalPrimArms; rfl) h

theorem link_panic : RustLink .panic := by
  intro m d ap p s s' v h
  exact arms_ret (by unfold evalPrimArms; rfl) h

theorem link_option_is_some : RustLink .option_is_some := by
  intro o ap p s s' v h
  exact arms_ret (by unfold evalPrimArms; rfl) h

theorem link_list_find : RustLink .list_find := by
  intro f xs g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨keep, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := keep_denotes xs s keep s2 hd h3
  subst this
  show _ = Val.opt _
  rw [listFind_correct, ← find_zip]

theorem link_list_partition : RustLink .list_partition := by
  intro f xs g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨keep, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := keep_denotes xs s keep s2 hd h3
  subst this
  show Val.prod (Val.list _) (Val.list _) = _
  rw [listPartition_correct, filter_zip, filter_not_zip]

theorem link_list_foldr : RustLink .list_foldr := by
  intro f init xs g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have h1' : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases h1'
  rw [listFoldr_correct]
  exact foldrM_denotes xs init s v s' hd h2

theorem link_list_zip : RustLink .list_zip := by
  intro xs ys ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨as, a1⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨⟨bs, a2⟩, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((as, a1), s1) := h1
  have e2 : (Except.ok ((ys, false), s1) : Res (List Val × Bool)) = .ok ((bs, a2), s2) := h3
  cases e1; cases e2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  show Val.list _ = Val.list _
  rw [listZip_correct]

theorem map_zip_eq_zipWith {α β γ : Type} (g : α → β → γ) :
    ∀ (xs : List α) (ys : List β), (xs.zip ys).map (fun q => g q.1 q.2) = List.zipWith g xs ys
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons]
    rw [map_zip_eq_zipWith g xs ys]

theorem link_list_zip_with : RustLink .list_zip_with := by
  intro f xs ys g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨as, a1⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨⟨bs, a2⟩, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((as, a1), s1) := h1
  have e2 : (Except.ok ((ys, false), s1) : Res (List Val × Bool)) = .ok ((bs, a2), s2) := h3
  cases e1; cases e2
  obtain ⟨rs, s3, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨rfl, -⟩ := runM_pure_ok' h6
  have hm := mapM_det (g := fun q : Val × Val => g q.1 q.2) (xs.zip ys) _ rs s3 (by
    intro q hq t1 t2 y hy
    exact (hd q hq t1 t2 y hy).symm) h5
  rw [hm, listZipWith_correct, map_zip_eq_zipWith]
  rfl

theorem link_list_filter_map : RustLink .list_filter_map := by
  intro f xs g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨rs, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := mapM_opt xs s rs s2 hd h3
  rw [this, listFilterMap_correct]
  show Val.list _ = Val.list _
  congr 1
  rw [List.filterMap_map]
  simp [Function.comp_def]

theorem link_array_set : RustLink .array_set := by
  intro xs i x ap p s s' v hi hl h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨arr, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, hs⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p s = .ok (arr, s1) from h1)
  subst hs
  obtain ⟨k, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hk, hs2⟩ := natOf_ok h3
  cases hk; subst hs2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  rw [listSet_correct hi xs x hl]
  show Val.array _ = Val.array _
  congr 1
  by_cases hlt : i.val < xs.length
  · simp [hlt, Array.set!, Array.setIfInBounds]
  · simp [hlt]
    exact (List.set_eq_of_length_le (by omega)).symm

theorem link_array_modify : RustLink .array_modify := by
  intro xs i f g ap p s s' v hi hl hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨arr, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, hs⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p s = .ok (arr, s1) from h1)
  subst hs
  obtain ⟨k, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hk, hs2⟩ := natOf_ok h3
  cases hk; subst hs2
  rw [listModify_correct hi xs g hl]
  by_cases hlt : i.val < xs.length
  · have hsz : i.val < xs.toArray.size := by simpa using hlt
    rw [dif_pos hsz] at h4
    obtain ⟨y, s3, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h4
    obtain ⟨rfl, -⟩ := runM_pure_ok' h6
    have hy := hd xs[i.val] (List.getElem_mem hlt) _ _ y h5
    simp [hlt, ← hy, Array.set!, Array.setIfInBounds]
  · have hsz : ¬ i.val < xs.toArray.size := by simpa using hlt
    rw [dif_neg hsz] at h4
    obtain ⟨rfl, -⟩ := runM_pure_ok' h4
    simp [hlt]

theorem link_string_intercalate : RustLink .string_intercalate := by
  intro sep xs ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [string_intercalate_run] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, strIntercalate_spec]
theorem link_sint_add (w : Nat) : RustLink (.sint w "add") := by
  show RSBin w "add" _
  intro hw a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some hw
  rw [sint_add_run hw ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, sops_add hw ho ha hb]

theorem link_sint_sub (w : Nat) : RustLink (.sint w "sub") := by
  show RSBin w "sub" _
  intro hw a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some hw
  rw [sint_sub_run hw ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, sops_sub hw ho ha hb]

theorem link_sint_mul (w : Nat) : RustLink (.sint w "mul") := by
  show RSBin w "mul" _
  intro hw a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some hw
  rw [sint_mul_run hw ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, sops_mul hw ho ha hb]

theorem link_sint_div (w : Nat) : RustLink (.sint w "div") := by
  show RSBin w "div" _
  intro hw a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some hw
  rw [sint_div_run hw ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, sops_div hw ho ha hb]

theorem link_sint_mod (w : Nat) : RustLink (.sint w "mod") := by
  show RSBin w "mod" _
  intro hw a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some hw
  rw [sint_mod_run hw ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, sops_mod hw ho ha hb]

theorem link_sint_lt (w : Nat) : RustLink (.sint w "lt") := by
  show RSRel w "lt" _
  intro hw a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some hw
  rw [sint_lt_run hw ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, sops_lt hw ho ha hb]

theorem link_sint_le (w : Nat) : RustLink (.sint w "le") := by
  show RSRel w "le" _
  intro hw a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some hw
  rw [sint_le_run hw ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, sops_le hw ho ha hb]

theorem link_sint_eq (w : Nat) : RustLink (.sint w "eq") := by
  show RSRel w "eq" _
  intro hw a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some hw
  rw [sint_eq_run hw ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]

theorem link_sint_neg (w : Nat) : RustLink (.sint w "neg") := by
  show wOk w → _
  intro hw a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some hw
  rw [sint_neg_run hw ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, sops_neg hw ho ha]

theorem hostIWrap_eq {w : Nat} (hw : wOk w) {a : N} (ha : a.Ok) :
    hostIWrap w a = hostWrapS w (Int.ofNat a.val) := by
  rcases Correctness.EndToEnd.SInt.rng_wOk hw with rfl | rfl | rfl | rfl
  · rw [show hostIWrap 8 a = a.toI8Wrapping by simp [hostIWrap]]
    rw [N.toI8Wrapping_spec ha, Int8.toInt_ofNat']
    unfold hostWrapS
    simp only [Int8.size]
    rfl
  · rw [show hostIWrap 16 a = a.toI16Wrapping by simp [hostIWrap]]
    rw [N.toI16Wrapping_spec ha, Int16.toInt_ofNat']
    unfold hostWrapS
    simp only [Int16.size]
    rfl
  · rw [show hostIWrap 32 a = a.toI32Wrapping by simp [hostIWrap]]
    rw [N.toI32Wrapping_spec ha, Int32.toInt_ofNat']
    unfold hostWrapS
    simp only [Int32.size]
    rfl
  · rw [show hostIWrap 64 a = a.toI64Wrapping by simp [hostIWrap]]
    rw [N.toI64Wrapping_spec ha, Int64.toInt_ofNat']
    unfold hostWrapS
    simp only [Int64.size]
    rfl

theorem link_sint_of_nat (w : Nat) : RustLink (.sint w "of_nat") := by
  show wOk w → _
  intro hw a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some hw
  rw [sint_of_nat_run hw ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, sops_ofInt_any hw ho, hostIWrap_eq hw ha]

theorem link_sint_to_sint8 (w : Nat) : RustLink (.sint w "to_sint8") := by
  show RSConv w 8 "to_sint8"
  intro hw ht a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some ht
  rw [show "to_sint8" = s!"to_sint{8}" from rfl, sint_to_sint_run hw ht ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, sops_ofInt_any ht ho]

theorem link_sint_to_sint16 (w : Nat) : RustLink (.sint w "to_sint16") := by
  show RSConv w 16 "to_sint16"
  intro hw ht a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some ht
  rw [show "to_sint16" = s!"to_sint{16}" from rfl, sint_to_sint_run hw ht ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, sops_ofInt_any ht ho]

theorem link_sint_to_sint32 (w : Nat) : RustLink (.sint w "to_sint32") := by
  show RSConv w 32 "to_sint32"
  intro hw ht a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some ht
  rw [show "to_sint32" = s!"to_sint{32}" from rfl, sint_to_sint_run hw ht ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, sops_ofInt_any ht ho]

theorem link_sint_to_sint64 (w : Nat) : RustLink (.sint w "to_sint64") := by
  show RSConv w 64 "to_sint64"
  intro hw ht a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨o, ho⟩ := sops_some ht
  rw [show "to_sint64" = s!"to_sint{64}" from rfl, sint_to_sint_run hw ht ho] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1, sops_ofInt_any ht ho]


theorem rs_mapM_charOf (cs : List Char) :
    (cs.map Val.char).mapM charOf = (pure cs : EvalM (List Char)) := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.mapM_cons, ih]; rfl

theorem link_string_of_list : RustLink .string_of_list := by
  intro cs ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [listOf] at h
  simp only [pure_bind, rs_mapM_charOf] at h
  rw [(runM_pure_ok' h).1]
  rfl

theorem link_array_empty : RustLink .array_empty := by
  intro ap p s s' v h
  exact arms_ret (by unfold evalPrimArms; rfl) h

theorem link_array_get : RustLink .array_get := by
  intro xs i ap p s s' v hi hl h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [arrayOf, natOf] at h
  simp only [pure_bind] at h
  rw [List.getElem?_toArray] at h
  have hget : xs[i.val]? = some v := by
    cases hx : xs[i.val]? with
    | none => rw [hx] at h; exact (runM_failWith_ne h).elim
    | some w => rw [hx] at h; exact congrArg some (runM_pure_ok' h).1.symm
  unfold listAt
  rw [listGetNat_correct hi xs hl, hget]

theorem link_list_sum : RustLink .list_sum := by
  constructor
  · intro l hl ap p s s' v h
    have h := evalPrim_ok _ _ _ _ _ _ _ h
    unfold evalPrimArms at h; dsimp only at h
    obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    have e1 : (Except.ok (((l.map fun x => Val.nat x.val), false), s) : Res (List Val × Bool)) =
        .ok ((ys, arr), s1) := h1
    cases e1
    obtain ⟨hok, hval⟩ := listSumNat_correct l hl
    cases l with
    | nil =>
      simp only [List.map_nil] at h2
      obtain ⟨rfl, -⟩ := runM_pure_ok' h2
      exact ⟨hok, rfl⟩
    | cons x l =>
      simp only [List.map_cons] at h2
      obtain ⟨ns, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
      obtain ⟨rfl, -⟩ := runM_pure_ok' h4
      have hm := mapM_det (g := fun u : Val => match u with | .nat n => n | _ => 0)
        ((x :: l).map fun x => Val.nat x.val) s ns s2
        (by
          intro u hu s1' s2' y hy
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp hu
          obtain ⟨hu', -⟩ := natOf_ok hy
          cases hu'
          rfl) h3
      refine ⟨hok, ?_⟩
      rw [hm]
      simp only [List.map_cons, List.map_map] at hval ⊢
      congr 1
      rw [hval]
      rfl
  · intro l hl ap p s s' v h
    have h := evalPrim_ok _ _ _ _ _ _ _ h
    unfold evalPrimArms at h; dsimp only at h
    obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    have e1 : (Except.ok (((l.map fun x => Val.int x.val), false), s) : Res (List Val × Bool)) =
        .ok ((ys, arr), s1) := h1
    cases e1
    obtain ⟨hok, hval⟩ := listSumInt_correct l hl
    cases l with
    | nil =>
      simp only [List.map_nil] at h2
      obtain ⟨rfl, -⟩ := runM_pure_ok' h2
      exact ⟨hok, Or.inr ⟨rfl, rfl⟩⟩
    | cons x l =>
      simp only [List.map_cons] at h2
      obtain ⟨ns, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
      obtain ⟨rfl, -⟩ := runM_pure_ok' h4
      have hm := mapM_det (g := fun u : Val => match u with | .int n => n | _ => 0)
        ((x :: l).map fun x => Val.int x.val) s ns s2
        (by
          intro u hu s1' s2' y hy
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp hu
          obtain ⟨hu', -⟩ := intOf_ok hy
          rcases hu' with hu' | ⟨n, hn, _⟩
          · cases hu'; rfl
          · cases hn) h3
      refine ⟨hok, Or.inl ?_⟩
      rw [hm]
      simp only [List.map_cons, List.map_map] at hval ⊢
      congr 1
      rw [hval]
      rfl

theorem link_uint_add (w : Nat) : RustLink (.uint w "add") := by
  simp only [RustLink, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "add") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hadd]; rfl

theorem link_uint_sub (w : Nat) : RustLink (.uint w "sub") := by
  simp only [RustLink, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "sub") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hsub a b ha hb]; congr 1; show _ = (a + 2 ^ w - b) % 2 ^ w; congr 1; omega

theorem link_uint_mul (w : Nat) : RustLink (.uint w "mul") := by
  simp only [RustLink, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "mul") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hmul]; rfl

theorem link_uint_div (w : Nat) : RustLink (.uint w "div") := by
  simp only [RustLink, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "div") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hdiv a b ha hb]; unfold hostUDiv u64CheckedDiv; by_cases hz : b = 0 <;> simp [hz]

theorem link_uint_mod (w : Nat) : RustLink (.uint w "mod") := by
  simp only [RustLink, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "mod") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hmod a b ha hb]; unfold hostUMod u64CheckedRem; by_cases hz : b = 0 <;> simp [hz]

theorem link_uint_eq (w : Nat) : RustLink (.uint w "eq") := by
  simp only [RustLink, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "eq") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rfl

theorem link_uint_lt (w : Nat) : RustLink (.uint w "lt") := by
  simp only [RustLink, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "lt") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hlt a b ha hb]

theorem link_uint_le (w : Nat) : RustLink (.uint w "le") := by
  simp only [RustLink, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "le") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hle a b ha hb]

theorem link_uint_to_nat (w : Nat) : RustLink (.uint w "to_nat") := by
  simp only [RustLink]
  intro hw x hx ap p s s' v h
  have h2 := arms_uint1 (o := "to_nat") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c, y⟩, s1, hy, hv, -⟩ := un_arm h2
  simp only [uintOf] at hy
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hy'
  have h64 : x < 2 ^ 64 := by
    rcases wOk_cases hw with rfl | rfl | rfl | rfl <;> omega
  refine ⟨h64, by rw [hv]; rfl⟩

theorem link_uint_of_nat (w : Nat) : RustLink (.uint w "of_nat") := by
  simp only [RustLink]
  intro hw a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAs] at h
  obtain ⟨u, hu, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h
  obtain ⟨x, s1, hx, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  cases hxa
  obtain ⟨hv, -⟩ := uintOfNat_eq hw a.val h2
  rw [hv]
  congr 1
  unfold hostUWrap
  rcases wOk_cases hw with rfl | rfl | rfl | rfl
  · simp [N.toU8Wrapping_spec ha, UInt8.toNat_ofNat']
  · simp [N.toU16Wrapping_spec ha, UInt16.toNat_ofNat']
  · simp [N.toU32Wrapping_spec ha, UInt32.toNat_ofNat']
  · simp [N.toU64Wrapping_spec ha]

theorem link_except_ok : RustLink .except_ok := by
  intro a ap p s s' v h
  obtain ⟨hv, -⟩ := arms_except_ok (evalPrim_ok _ _ _ _ _ _ _ h)
  exact hv

theorem link_except_error : RustLink .except_error := by
  intro a ap p s s' v h
  obtain ⟨hv, -⟩ := arms_except_error (evalPrim_ok _ _ _ _ _ _ _ h)
  exact hv

theorem link_list_head : RustLink .list_head := by
  intro xs ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok (x, s1) := hx
  cases e1
  rw [hv, listHead_correct]

theorem link_list_take : RustLink .list_take := by
  intro n xs ap p s s' v hn hl h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨k, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hk, -⟩ := natOf_ok h3
  cases hk
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  rw [listTake_correct hn xs hl]
  rfl

theorem link_list_dropn : RustLink .list_dropn := by
  intro n xs ap p s s' v hn hl h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨k, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hk, -⟩ := natOf_ok h3
  cases hk
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  rw [listDrop_correct hn xs hl]
  rfl

theorem link_list_erase_idx : RustLink .list_erase_idx := by
  intro xs i ap p s s' v hi hl h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨k, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hk, -⟩ := natOf_ok h3
  cases hk
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  rw [listEraseIdx_correct hi xs hl]
  rfl

theorem link_nat_shl : RustLink .nat_shl := by
  intro a b ha hb ap p s s' v h r hr
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  obtain ⟨hyb, -⟩ := natOf_ok hy
  cases hxa; cases hyb
  obtain ⟨hok, hval⟩ := (natShl_spec ha hb).1 r hr
  exact ⟨hok, by rw [hv, hval]; exact congrArg Val.nat (Nat.shiftLeft_eq a.val b.val)⟩

theorem link_nat_shr : RustLink .nat_shr := by
  intro a b ha hb hsize ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  obtain ⟨hyb, -⟩ := natOf_ok hy
  cases hxa; cases hyb
  obtain ⟨hok, hval⟩ := natShr_spec ha hb hsize
  exact ⟨hok, by rw [hv, hval]; exact congrArg Val.nat (Nat.shiftRight_eq_div_pow a.val b.val)⟩

theorem link_array_extract : RustLink .array_extract := by
  intro xs a b ap p s s' v ha hb hl h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨arr, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, -⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p s = .ok (arr, s1) from h1)
  obtain ⟨i, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hi, -⟩ := natOf_ok h3
  cases hi
  obtain ⟨j, s3, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨hj, -⟩ := natOf_ok h5
  cases hj
  obtain ⟨rfl, -⟩ := runM_pure_ok' h6
  rw [listExtract_correct ha hb xs hl]
  show Val.array (xs.toArray.extract a.val b.val) = _
  congr 1
  apply Array.toList_inj.mp
  simp [Array.toList_extract]

theorem link_option_map : RustLink .option_map := by
  intro f o g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨hxo, -⟩ := optOf_ok' hx
  cases hxo
  cases o with
  | none =>
    simp only at h2
    obtain ⟨rfl, -⟩ := runM_pure_ok' h2
    rfl
  | some a =>
    simp only at h2
    obtain ⟨y, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok' h4
    have := hd a (by simp) s1 s2 y h3
    show _ = Val.opt (some (g a))
    rw [this]

theorem rs_fden_canon {r : Float} (hn : rsCanonNaN.isNaN = true) : FDen (rsFloatCanon r) r := by
  unfold rsFloatCanon
  by_cases h : r.isNaN = true
  · rw [if_pos h]; exact Or.inr ⟨hn, h⟩
  · rw [if_neg h]; exact Or.inl rfl

theorem rs_float_add_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .add) [.float a, .float b]) p s = .ok (.float (a + b), s) := by rfl

theorem link_float_add : RustLink (.float .add) := by
  show RustLinkF .add
  simp only [RustLinkF, RFBin]
  intro hn a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_add_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold rsFloatAdd; exact rs_fden_canon hn⟩

theorem rs_float_sub_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .sub) [.float a, .float b]) p s = .ok (.float (a - b), s) := by rfl

theorem link_float_sub : RustLink (.float .sub) := by
  show RustLinkF .sub
  simp only [RustLinkF, RFBin]
  intro hn a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_sub_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold rsFloatSub; exact rs_fden_canon hn⟩

theorem rs_float_mul_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .mul) [.float a, .float b]) p s = .ok (.float (a * b), s) := by rfl

theorem link_float_mul : RustLink (.float .mul) := by
  show RustLinkF .mul
  simp only [RustLinkF, RFBin]
  intro hn a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_mul_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold rsFloatMul; exact rs_fden_canon hn⟩

theorem rs_float_div_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .div) [.float a, .float b]) p s = .ok (.float (a / b), s) := by rfl

theorem link_float_div : RustLink (.float .div) := by
  show RustLinkF .div
  simp only [RustLinkF, RFBin]
  intro hn a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_div_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold rsFloatDiv; exact rs_fden_canon hn⟩

theorem rs_float_abs_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .abs) [.float a]) p s = .ok (.float (Float.abs a), s) := by rfl

theorem link_float_abs : RustLink (.float .abs) := by
  show RustLinkF .abs
  simp only [RustLinkF, RFUn]
  intro hn a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_abs_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold rsFloatAbs; exact rs_fden_canon hn⟩

theorem rs_float_sqrt_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .sqrt) [.float a]) p s = .ok (.float (Float.sqrt a), s) := by rfl

theorem link_float_sqrt : RustLink (.float .sqrt) := by
  show RustLinkF .sqrt
  simp only [RustLinkF, RFUn]
  intro hn a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_sqrt_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold rsFloatSqrt; exact rs_fden_canon hn⟩

theorem rs_float_floor_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .floor) [.float a]) p s = .ok (.float (Float.floor a), s) := by rfl

theorem link_float_floor : RustLink (.float .floor) := by
  show RustLinkF .floor
  simp only [RustLinkF, RFUn]
  intro hn a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_floor_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold rsFloatFloor; exact rs_fden_canon hn⟩

theorem rs_float_ceil_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .ceil) [.float a]) p s = .ok (.float (Float.ceil a), s) := by rfl

theorem link_float_ceil : RustLink (.float .ceil) := by
  show RustLinkF .ceil
  simp only [RustLinkF, RFUn]
  intro hn a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_ceil_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold rsFloatCeil; exact rs_fden_canon hn⟩

theorem rs_float_neg_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .neg) [.float a]) p s = .ok (.float (Float.neg a), s) := by rfl

theorem link_float_neg : RustLink (.float .neg) := by
  show RustLinkF .neg
  simp only [RustLinkF, RFUn]
  intro hn a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_neg_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  refine ⟨_, h.symm, ?_⟩
  unfold rsFloatNeg
  exact rs_fden_canon hn

theorem rs_float_eq_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .eq) [.float a, .float b]) p s = .ok (.bool (Float.beq a b), s) := by rfl

theorem link_float_eq : RustLink (.float .eq) := by
  show RustLinkF .eq
  simp only [RustLinkF, RFRel]
  intro a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_eq_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem rs_float_lt_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .lt) [.float a, .float b]) p s = .ok (.bool (decide (a < b)), s) := by rfl

theorem link_float_lt : RustLink (.float .lt) := by
  show RustLinkF .lt
  simp only [RustLinkF, RFRel]
  intro a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_lt_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem rs_float_le_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .le) [.float a, .float b]) p s = .ok (.bool (decide (a ≤ b)), s) := by rfl

theorem link_float_le : RustLink (.float .le) := by
  show RustLinkF .le
  simp only [RustLinkF, RFRel]
  intro a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_le_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem rs_float_is_nan_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .is_nan) [.float a]) p s = .ok (.bool (a.isNaN), s) := by rfl

theorem link_float_is_nan : RustLink (.float .is_nan) := by
  show RustLinkF .is_nan
  simp only [RustLinkF, RFPred]
  intro a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_is_nan_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem rs_float_is_inf_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .is_inf) [.float a]) p s = .ok (.bool (a.isInf), s) := by rfl

theorem link_float_is_inf : RustLink (.float .is_inf) := by
  show RustLinkF .is_inf
  simp only [RustLinkF, RFPred]
  intro a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_is_inf_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem rs_float_to_bits_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .to_bits) [.float a]) p s = .ok (.uint 64 (Float.toBits a).toNat, s) := by rfl
theorem link_float_to_bits : RustLink (.float .to_bits) := by
  show RustLinkF .to_bits
  simp only [RustLinkF]
  intro a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_to_bits_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem rs_float_of_bits_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (n : Nat) :
    runM (evalPrimArms ap (.float .of_bits) [.uint 64 n]) p s = .ok (.float (Float.ofBits (UInt64.ofNat n)), s) := by rfl
theorem link_float_of_bits : RustLink (.float .of_bits) := by
  show RustLinkF .of_bits
  simp only [RustLinkF]
  intro hn n ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_of_bits_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold rsFloatOfBits; exact rs_fden_canon hn⟩

theorem rs_float_from_uint8_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (n : Nat) :
    runM (evalPrimArms ap (.float .from_uint8) [.uint 8 n]) p s = .ok (.float (rsUToFloat 8 n), s) := by rfl
theorem link_float_from_uint8 : RustLink (.float .from_uint8) := by
  show RustLinkF .from_uint8
  simp only [RustLinkF, RFromU]
  intro n ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_from_uint8_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem rs_float_from_int8_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.float .from_int8) [.sint 8 i]) p s = .ok (.float (rsSToFloat 8 i), s) := by rfl
theorem link_float_from_int8 : RustLink (.float .from_int8) := by
  show RustLinkF .from_int8
  simp only [RustLinkF, RFromS]
  intro i ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_from_int8_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem rs_float_from_uint16_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (n : Nat) :
    runM (evalPrimArms ap (.float .from_uint16) [.uint 16 n]) p s = .ok (.float (rsUToFloat 16 n), s) := by rfl
theorem link_float_from_uint16 : RustLink (.float .from_uint16) := by
  show RustLinkF .from_uint16
  simp only [RustLinkF, RFromU]
  intro n ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_from_uint16_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem rs_float_from_int16_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.float .from_int16) [.sint 16 i]) p s = .ok (.float (rsSToFloat 16 i), s) := by rfl
theorem link_float_from_int16 : RustLink (.float .from_int16) := by
  show RustLinkF .from_int16
  simp only [RustLinkF, RFromS]
  intro i ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_from_int16_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem rs_float_from_uint32_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (n : Nat) :
    runM (evalPrimArms ap (.float .from_uint32) [.uint 32 n]) p s = .ok (.float (rsUToFloat 32 n), s) := by rfl
theorem link_float_from_uint32 : RustLink (.float .from_uint32) := by
  show RustLinkF .from_uint32
  simp only [RustLinkF, RFromU]
  intro n ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_from_uint32_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem rs_float_from_int32_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.float .from_int32) [.sint 32 i]) p s = .ok (.float (rsSToFloat 32 i), s) := by rfl
theorem link_float_from_int32 : RustLink (.float .from_int32) := by
  show RustLinkF .from_int32
  simp only [RustLinkF, RFromS]
  intro i ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_from_int32_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem rs_float_from_uint64_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (n : Nat) :
    runM (evalPrimArms ap (.float .from_uint64) [.uint 64 n]) p s = .ok (.float (rsUToFloat 64 n), s) := by rfl
theorem link_float_from_uint64 : RustLink (.float .from_uint64) := by
  show RustLinkF .from_uint64
  simp only [RustLinkF, RFromU]
  intro n ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_from_uint64_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem rs_float_from_int64_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.float .from_int64) [.sint 64 i]) p s = .ok (.float (rsSToFloat 64 i), s) := by rfl
theorem link_float_from_int64 : RustLink (.float .from_int64) := by
  show RustLinkF .from_int64
  simp only [RustLinkF, RFromS]
  intro i ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [rs_float_from_int64_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- **Every primitive of the table is linked.** -/
theorem rustLink_of_linked {op : Prim} (h : rustLinked op = true) : RustLink op := by
  cases op
  case nat_add => exact link_nat_add
  case nat_sub => exact link_nat_sub
  case nat_mul => exact link_nat_mul
  case nat_div => exact link_nat_div
  case nat_mod => exact link_nat_mod
  case nat_eq => exact link_nat_eq
  case nat_lt => exact link_nat_lt
  case nat_le => exact link_nat_le
  case int_add => exact link_int_add
  case int_sub => exact link_int_sub
  case int_mul => exact link_int_mul
  case int_div => exact link_int_div
  case int_mod => exact link_int_mod
  case int_eq => exact link_int_eq
  case int_lt => exact link_int_lt
  case int_le => exact link_int_le
  case list_nil => exact link_list_nil
  case list_cons => exact link_list_cons
  case bool_not => exact link_bool_not
  case bool_and => exact link_bool_and
  case bool_or => exact link_bool_or
  case prod_mk => exact link_prod_mk
  case prod_fst => exact link_prod_fst
  case prod_snd => exact link_prod_snd
  case string_append => exact link_string_append
  case list_map => exact link_list_map
  case list_foldl => exact link_list_foldl
  case int_of_nat => exact link_int_of_nat
  case int_neg => exact link_int_neg
  case nat_max => exact link_nat_max
  case char_to_nat => exact link_char_to_nat
  case string_length => exact link_string_length
  case list_length => exact link_list_length
  case option_get_d => exact link_option_get_d
  case list_append => exact link_list_append
  case list_head_d => exact link_list_head_d
  case list_filter => exact link_list_filter
  case nat_repr => exact link_nat_repr
  case int_repr => exact link_int_repr
  case nat_min => exact link_nat_min
  case int_to_nat => exact link_int_to_nat
  case nat_pow => exact link_nat_pow
  case string_eq => exact link_string_eq
  case string_push => exact link_string_push
  case char_eq => exact link_char_eq
  case char_lt => exact link_char_lt
  case char_le => exact link_char_le
  case list_all => exact link_list_all
  case list_any => exact link_list_any
  case option_none => exact link_option_none
  case option_some => exact link_option_some
  case list_reverse => exact link_list_reverse
  case list_range => exact link_list_range
  case char_of_nat => exact link_char_of_nat
  case int_nat_abs => exact link_int_nat_abs
  case option_is_none => exact link_option_is_none
  case list_last => exact link_list_last
  case array_push => exact link_array_push
  case array_get_d => exact link_array_get_d
  case list_sum => exact link_list_sum
  case except_ok => exact link_except_ok
  case except_error => exact link_except_error
  case list_head => exact link_list_head
  case list_take => exact link_list_take
  case list_dropn => exact link_list_dropn
  case list_erase_idx => exact link_list_erase_idx
  case nat_shl => exact link_nat_shl
  case nat_shr => exact link_nat_shr
  case array_extract => exact link_array_extract
  case option_map => exact link_option_map
  case string_to_list => exact link_string_to_list
  case panic_unless => exact link_panic_unless
  case list_get_bang => exact link_list_get_bang
  case array_size => exact link_array_size
  case list_is_empty => exact link_list_is_empty
  case char_val => exact link_char_val
  case string_of_list => exact link_string_of_list
  case array_empty => exact link_array_empty
  case array_get => exact link_array_get
  case enum_eq => exact link_enum_eq
  case panic => exact link_panic
  case option_is_some => exact link_option_is_some
  case list_find => exact link_list_find
  case list_partition => exact link_list_partition
  case list_foldr => exact link_list_foldr
  case list_zip => exact link_list_zip
  case list_zip_with => exact link_list_zip_with
  case list_filter_map => exact link_list_filter_map
  case array_set => exact link_array_set
  case array_modify => exact link_array_modify
  case string_intercalate => exact link_string_intercalate
  case uint w op =>
    have hop : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "div" ∨ op = "mod" ∨ op = "eq" ∨
        op = "lt" ∨ op = "le" ∨ op = "to_nat" ∨ op = "of_nat" := by
      simp [rustLinked, rustLinkedPrims] at h
      grind
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact link_uint_add w
    · exact link_uint_sub w
    · exact link_uint_mul w
    · exact link_uint_div w
    · exact link_uint_mod w
    · exact link_uint_eq w
    · exact link_uint_lt w
    · exact link_uint_le w
    · exact link_uint_to_nat w
    · exact link_uint_of_nat w
  case sint w op =>
    have hop : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "div" ∨ op = "mod" ∨ op = "eq" ∨ op = "lt" ∨ op = "le" ∨ op = "neg" ∨ op = "of_nat" ∨ op = "to_sint8" ∨ op = "to_sint16" ∨ op = "to_sint32" ∨ op = "to_sint64" := by
      simp [rustLinked, rustLinkedPrims] at h
      grind
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact link_sint_add w
    · exact link_sint_sub w
    · exact link_sint_mul w
    · exact link_sint_div w
    · exact link_sint_mod w
    · exact link_sint_eq w
    · exact link_sint_lt w
    · exact link_sint_le w
    · exact link_sint_neg w
    · exact link_sint_of_nat w
    · exact link_sint_to_sint8 w
    · exact link_sint_to_sint16 w
    · exact link_sint_to_sint32 w
    · exact link_sint_to_sint64 w
  case float op =>
    have hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .neg ∨ op = .abs ∨ op = .sqrt ∨ op = .floor ∨ op = .ceil ∨ op = .eq ∨ op = .lt ∨ op = .le ∨ op = .is_nan ∨ op = .is_inf ∨ op = .to_bits ∨ op = .of_bits ∨ op = .from_uint8 ∨ op = .from_uint16 ∨ op = .from_uint32 ∨ op = .from_uint64 ∨ op = .from_int8 ∨ op = .from_int16 ∨ op = .from_int32 ∨ op = .from_int64 := by
      cases op <;> simp [rustLinked, rustLinkedPrims] at h ⊢
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact link_float_add
    · exact link_float_sub
    · exact link_float_mul
    · exact link_float_div
    · exact link_float_neg
    · exact link_float_abs
    · exact link_float_sqrt
    · exact link_float_floor
    · exact link_float_ceil
    · exact link_float_eq
    · exact link_float_lt
    · exact link_float_le
    · exact link_float_is_nan
    · exact link_float_is_inf
    · exact link_float_to_bits
    · exact link_float_of_bits
    · exact link_float_from_uint8
    · exact link_float_from_uint16
    · exact link_float_from_uint32
    · exact link_float_from_uint64
    · exact link_float_from_int8
    · exact link_float_from_int16
    · exact link_float_from_int32
    · exact link_float_from_int64
  all_goals simp [rustLinked, rustLinkedPrims] at h

end Correctness.EndToEnd

/-- info: 'Correctness.EndToEnd.rustLink_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.rustLink_of_linked
