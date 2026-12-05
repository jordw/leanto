import Leanto

/-! Identifier collisions: each declaration below is ordinary Lean that the
generated Java should compile. -/
namespace Probe.Names2

/-- A type named like `java.lang.Character` (`String.push` prints `Character.toString`). -/
@[leanto] structure Character where
  name : String
  hp : Nat

@[leanto] def shout (c : Character) : String := c.name.push '!'

/-- A type named like `java.lang.Long` (boxed `UInt64` prints `Long`). -/
@[leanto] structure Long where
  v : Nat

@[leanto] def firstWord (xs : List UInt64) (l : Long) : UInt64 := xs.headD 0 + l.v.toUInt64

/-- A type named like a type parameter (`α` prints as `A`). -/
@[leanto] structure A where
  x : Nat

@[leanto] def pick {α : Type} (a : A) (y : α) : α × Nat := (y, a.x)

/-- A constructor named like a runtime type: `pair` → record `Pair`, `fn` fields → `Function`. -/
@[leanto] inductive Shape where
  | pair (a b : Nat)
  | both (p : Nat × Nat)
  deriving Inhabited

@[leanto] def area : Shape → Nat
  | .pair a b => a * b
  | .both (a, b) => a + b

/-- Zero-argument definitions named like `Object`'s methods. -/
@[leanto] def hashCode : Nat := 42
@[leanto] def toString : String := "x"

/-- A one-argument definition named like `Object.wait(long)`. -/
@[leanto] def wait (ms : UInt64) : UInt64 := ms + 1

end Probe.Names2
