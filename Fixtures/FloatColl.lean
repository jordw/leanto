import Fixtures.Replay

/-!
# `Float` inside collections

A collection's `BEq` must use IEEE `==` on its `Float` elements wherever a
host boxes them: `0.0 == -0.0` is true, `NaN == NaN` is false, and two
references to the same value must compare equal by value, not by identity.
The cases (`Fixtures/Replay/FloatColl.lean`) exercise `List`/`Array`/`Option`
equality, `contains`/`elem`, `count`, `erase` and `eraseDups` on `Float`
elements; Lean computes the expected result of every case.
-/

namespace Fixtures.FloatColl

open Fixtures.Replay

/-- `0.0 / 0.0` (a `NaN`): a def, so the suite never prints an identical
`x / x` operand pair (Java's Error Prone rejects it). -/
@[leanto] def nan : Float := _root_.Float.nan

-- whole-collection `==` (List and Array `==` compare elementwise with `BEq`)
@[leanto] def listEq (a b : List Float) : Bool := a == b
@[leanto] def arrayEq (a b : Array Float) : Bool := a == b
@[leanto] def optEq (a b : Option Float) : Bool := a == b
-- per-element comparisons through the collection (all use `BEq`)
@[leanto] def contains (xs : List Float) (x : Float) : Bool := xs.contains x
@[leanto] def arrContains (xs : Array Float) (x : Float) : Bool := xs.contains x
@[leanto] def count (xs : List Float) (x : Float) : Nat := xs.count x
@[leanto] def erase (xs : List Float) (x : Float) : List Float := xs.erase x
@[leanto] def eraseDups (xs : List Float) : List Float := xs.eraseDups

-- one value built two ways (`1/3` and `2/6` round to the same double), so a
-- Java `Double` box of each is two *references* to one value: only a value
-- comparison can see them as equal
@[leanto] def third : Float := 1.0 / 3.0
@[leanto] def twoSixths : Float := 2.0 / 6.0

end Fixtures.FloatColl
