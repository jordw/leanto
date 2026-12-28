import Leanto
/-! Lean's functions of numbers that are no operation of the generated code: loops of its own (Leanto/Core/Lib.lean, `Arith`). -/
namespace Small.Fixtures.Arithmetic

@[leanto] def nats (a b : Nat) : List Nat := [a.gcd b, a.lcm b, a &&& b, a ||| b, a ^^^ b, a.log2, a.sqrt, a ^ (b % 9), a <<< (b % 70)]
@[leanto] def ints (a b : Int) : List Int := [a.tdiv b, a.tmod b, a.fdiv b, a.fmod b, a ^ (b.natAbs % 7)]
@[leanto] def u8 (a b : UInt8) : List UInt8 := [a / b, a % b, a &&& b, a ||| b, a <<< b]
@[leanto] def u16 (a b : UInt16) : List UInt16 := [a / b, a % b, a &&& b, a ||| b, a <<< b]
@[leanto] def u32 (a b : UInt32) : List UInt32 := [a / b, a % b, a &&& b, a ||| b, a <<< b]
@[leanto] def u64 (a b : UInt64) : List UInt64 := [a / b, a % b, a &&& b, a ||| b, a <<< b]
/-- One step for each bit of the exponent. -/
@[leanto] def power (b e : Nat) : Nat := b ^ e

def ofInts (n : Nat) : List Int := [(n : Int), -(n : Int), 7, -7, 0]
@[leanto] def report (n : Nat) : String :=
  let m := n * 7919 + 13
  let signs := (ofInts n).flatMap fun a => ([3, -3, 0, 7] : List Int).flatMap fun b => ints a b
  let w8 := [(n, m), (m, n), (255, n), (n, 0)].flatMap fun (a, b) => u8 (.ofNat a) (.ofNat b)
  let w16 := [(n, m), (m, n), (65535, n)].flatMap fun (a, b) => u16 (.ofNat a) (.ofNat b)
  let w32 := [(n, m), (m, n), (4294967295, n)].flatMap fun (a, b) => u32 (.ofNat a) (.ofNat b)
  let w64 := [(n, m), (m, n), (18446744073709551615, n)].flatMap fun (a, b) => u64 (.ofNat a) (.ofNat b)
  toString ((nats n m ++ nats m n ++ nats (m * m) (n * n)).map toString) ++ toString (signs.map toString) ++ toString (w8.map fun x => toString x.toNat) ++
    toString (w16.map fun x => toString x.toNat) ++ toString (w32.map fun x => toString x.toNat) ++ toString (w64.map fun x => toString x.toNat) ++
    toString (power 3 (n * 40) % 1000007) ++ " " ++ toString (power 1000000 2)

end Small.Fixtures.Arithmetic
