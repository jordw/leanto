import Leanto

/-! Fields named as the generated JSON codecs' own variables (`out`, the
encoder's buffer, and `v`, `j`, `o`, `path`, `e_a`; then the names the Rust
encoder binds fields to, `f0`, `f1`): before 2026-12-05 a constructor field
`out` shadowed the Rust encoder's buffer, which did not compile
(docs/archive/findings-2026-11-27_2026-12-06.md). Every language generates and compiles these codecs;
tests/vectors/CodecNames.lean has Lean's encoding of `samples`. -/

namespace Fixtures.CodecNames

/-- A union whose fields shadow the encoder's and decoder's locals. -/
@[leanto] inductive Sink where
  | buf (out : String) (v : Nat)
  | read (j : Nat) (o : String) (path : List Nat)
  | swap (f1 : Nat) (f0 : String)
  | empty

/-- A structure with the same names. -/
@[leanto] structure Frame where
  out : Nat
  v : String
  j : Bool
  o : List Sink

/-- A generic union with a field named as its parameter's codec (`e_a`). -/
@[leanto] inductive Wrap (α : Type) where
  | one (e_a : α) (out : List α)
  | none

/-- One of each constructor. -/
@[leanto] def sinks (k : Nat) : List Sink := [.buf "x\"y" k, .read (k + 1) "o" [k, 2], .swap 7 "f", .empty]

/-- The values tests/vectors/CodecNames.lean encodes, by index. -/
@[leanto] def samples (k : Nat) : Frame × Wrap Sink :=
  let xs := sinks k
  ({ out := k, v := "v", j := k % 2 == 0, o := xs.drop (k % 3) },
   if k == 0 then .none else .one (.buf "out" k) xs)

end Fixtures.CodecNames
