import Leanto

/-!
# A `UIntN` as a `Nat` compared with a literal

`x.toNat < 65536` on a `UInt16`: Rust compares the `u64`s
(`u64::from(x) < 65536`), not a `Nat` built for the comparison, which
clippy rejects (`cmp_owned`). tests/rs/tests/uint_compare.rs replays
tests/vectors/uintcompare.json.
-/

namespace Fixtures.UIntCompare

@[leanto] def below16 (x : UInt16) : Bool := x.toNat < 65536
@[leanto] def atLeast (x : UInt8) : Bool := 200 ≤ x.toNat
@[leanto] def is32 (x : UInt32) : Bool := x.toNat == 4000000000
@[leanto] def big64 (x : UInt64) : Bool := x.toNat > 18446744073709551614
@[leanto] def huge (x : UInt64) : Bool := x.toNat < 18446744073709551616

end Fixtures.UIntCompare
