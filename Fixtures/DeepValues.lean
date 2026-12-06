import Leanto

/-!
# Values deeper than a host's stack

Lean builds, compares, encodes and frees a value of a recursive type a
million levels deep without running out of stack, so the generated code
must too (Rust: audit/rs R3, R19; tests/rs/tests/deep_values.rs replays
tests/vectors/deepvalues.json at those depths).
-/

namespace Fixtures.DeepValues

/-- A chain that holds itself directly (Rust: a `Rec<Nest>` field). -/
@[leanto] inductive Nest where
  | stop
  | more (n : Nat) (rest : Nest)
  deriving BEq, Ord, Hashable

/-- `more 1 (more 2 (… (more n stop)))`, built from the inside out. -/
@[leanto] def Nest.build (n : Nat) : Nest := Id.run do
  let mut acc := Nest.stop
  for i in [0:n] do
    acc := .more (n - i) acc
  return acc

/-- `build n` with its innermost number changed to `0`. -/
@[leanto] def Nest.buildOff (n : Nat) : Nest := Id.run do
  let mut acc := Nest.stop
  for i in [0:n] do
    acc := .more (if i == 0 then 0 else n - i) acc
  return acc

/-- Its length, by tail recursion (a loop). -/
@[leanto] def Nest.lengthFrom : Nest → Nat → Nat
  | .stop, k => k
  | .more _ r, k => Nest.lengthFrom r (k + 1)

@[leanto] def Nest.length (t : Nest) : Nat := t.lengthFrom 0

mutual
/-- Mutual types that hold each other directly. -/
@[leanto] inductive Ping where
  | done
  | ping (n : Nat) (next : Pong)
  deriving BEq
@[leanto] inductive Pong where
  | pong (next : Ping)
  deriving BEq
end

/-- `ping 1 (pong (ping 2 (pong … done)))`, `n` pings. -/
@[leanto] def Ping.build (n : Nat) : Ping := Id.run do
  let mut acc := Ping.done
  for i in [0:n] do
    acc := .ping (n - i) (.pong acc)
  return acc

end Fixtures.DeepValues
