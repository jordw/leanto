import Leanto.Backend.Rust.HostRust

/-!
# Representation types for Rust's `rt::Nat` and `rt::Int`

Split out of `Leanto/Backend/Rust/Rust.lean` so `Leanto/Verification/JS.lean` does
not depend on Rust's arithmetic proofs.
-/
namespace Correctness.Runtime.Rust
open HostRust

/-- `enum N` (rt.rs): `Small(u64)` or `Big(BigUint)`. -/
inductive N where
  | small (x : Nat)
  | big (b : Nat)
  deriving DecidableEq

/-- The invariant: `Big` only holds values above `u64::MAX`; `Small` holds a `u64`. -/
def N.Ok : N → Prop
  | .small x => x < 2 ^ 64
  | .big b => 2 ^ 64 ≤ b

def N.val : N → Nat
  | .small x => x
  | .big b => b

/-- `enum I` (rt.rs): `Small(i64)` or `Big(BigInt)`. -/
inductive Z where
  | small (x : Int)
  | big (b : Int)
  deriving DecidableEq

/-- The invariant: `Big` only holds values outside the `i64` range. -/
def Z.Ok : Z → Prop
  | .small x => I64 x
  | .big b => ¬ I64 b

def Z.val : Z → Int
  | .small x => x
  | .big b => b

end Correctness.Runtime.Rust
