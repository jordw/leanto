import Leanto
import Std.Data.HashMap

/-! `Default` from every `Inhabited` (samples/Rust friction, entry 3): Rust
had no `impl Default` for `deriving Inhabited`, nor for a hand-written
instance built from a structure literal holding empty maps. Each type's
`default` is checked against Lean's in tests/vectors/InhabitedDefault.lean
(tests/rs/tests/inhabited_default.rs). -/

namespace Fixtures.InhabitedDefault
open Std

@[leanto] structure Room where
  id : Nat
  name : String
  deriving Inhabited

@[leanto] inductive Status where
  | requested
  | cancelled (why : String)
  deriving Inhabited

/-- `deriving Inhabited` over maps, an array, a nested structure and an
enum. -/
@[leanto] structure Derived where
  rooms : HashMap Nat Room
  log : Array Nat
  first : Room
  status : Status
  next : Nat
  deriving Inhabited

/-- A hand-written instance built from a structure literal with empty maps. -/
@[leanto] structure Literal where
  rooms : HashMap Nat Room
  owner : HashMap Nat Nat
  nextId : Nat

instance : Inhabited Literal := ⟨{ rooms := {}, owner := {}, nextId := 1 }⟩

/-- A hand-written instance of an inductive. -/
@[leanto] inductive Mode where
  | off
  | on (level : Nat)

instance : Inhabited Mode := ⟨.on 7⟩

@[leanto] def derivedNext (d : Derived) : Nat := d.next + d.rooms.size + d.log.size
@[leanto] def literalNext (l : Literal) : Nat := l.nextId + l.rooms.size
@[leanto] def modeLevel (m : Mode) : Nat := match m with
  | .off => 0
  | .on k => k

end Fixtures.InhabitedDefault
