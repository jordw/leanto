import Leanto

/-! Unions in `leanto vectors` (proposals/vectors.md): drawn by constructor,
replayed by the TypeScript test; a recursive union is refused. Used by
tests/conformance/run.sh. -/

namespace Fixtures.VectorUnions

@[leanto] inductive Msg where
  | ping
  | text (body : String) (n : Nat)
  | coord (x y : Int) (tag : Char)
  | flag (on : Bool)

@[leanto] def msgSize (m : Msg) : Nat :=
  match m with
  | .ping => 0
  | .text b n => b.length + n
  | .coord x y _ => (x + y).natAbs
  | .flag b => if b then 1 else 0

@[leanto] structure Envelope where
  id : Nat
  msg : Msg

@[leanto] def envId (e : Envelope) : Nat := e.id + msgSize e.msg

@[leanto] def pingMsg (k : Nat) : Msg := if k % 2 == 0 then .ping else .flag (k > 3)

/-- Recursive: its generator would not terminate, so `leanto vectors` refuses it. -/
@[leanto] inductive Tree where
  | leaf
  | node (l r : Tree)

@[leanto] def Tree.size : Tree → Nat
  | .leaf => 1
  | .node l r => l.size + r.size

end Fixtures.VectorUnions
