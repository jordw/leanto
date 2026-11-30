import Leanto
import Std.Data.HashMap
open Leanto
/-! Only `Nat53`/`Int53`, strings and maps (a lease and a table of them): the generated Rust
crate must have no bignum dependency at all. bin/test generates it on its own
and checks its Cargo.toml and `cargo tree`. -/

namespace Fixtures.PlainNumbers
@[leanto] structure Lease where
  leaseFrom : Int53
  leaseMs : Nat53
@[leanto] def endsAt (l : Lease) : Int53 := l.leaseFrom + l.leaseMs.toInt53
@[leanto] def live (l : Lease) (now : Int53) : Bool := l.leaseFrom ≤ now && now < endsAt l
@[leanto] def msFor (m : Std.HashMap String Nat53) (k : String) : Nat53 := m.getD k 0 + 1
@[leanto] def bump (m : Std.HashMap String Nat53) (k : String) : Std.HashMap String Nat53 := m.insert k (msFor m k)
end Fixtures.PlainNumbers
