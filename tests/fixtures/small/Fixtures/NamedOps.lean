import Leanto
/-! Lean's functions of numbers by their own names, which are the operations; what widens, negates and complements an unsigned number; the
two cases of an `Int`; Euclid's algorithm, whose argument `%` makes smaller; and a string's first and last character. -/
namespace Small.Fixtures.NamedOps
@[leanto] def sum (xs : List Nat) : Nat := xs.foldl Nat.add 0
@[leanto] def nats (a b : Nat) : List Nat := [Nat.add a b, Nat.sub a b, Nat.mul a b, Nat.div a b, Nat.mod a b, Nat.pred a]
@[leanto] def ints (a b : Int) : List Int := [Int.add a b, Int.sub a b, Int.mul a b, Int.ediv a b, Int.emod a b, Int.sign a, Int.neg b]
@[leanto] def parts (i : Int) : Nat × Bool := match i with | Int.ofNat k => (k, true) | Int.negSucc k => (k, false)
@[leanto] def below (a b : Nat) : Int := Int.subNatNat a b
@[leanto] def wide8 (x : UInt8) : UInt16 × UInt32 × UInt64 := (x.toUInt16, x.toUInt32, x.toUInt64)
@[leanto] def wide16 (x : UInt16) : UInt32 × UInt64 := (x.toUInt32, x.toUInt64)
@[leanto] def wide32 (x : UInt32) : UInt64 := x.toUInt64
@[leanto] def not8 (x : UInt8) : List UInt8 := [-x, ~~~x]
@[leanto] def not16 (x : UInt16) : List UInt16 := [-x, ~~~x]
@[leanto] def not32 (x : UInt32) : List UInt32 := [-x, ~~~x]
@[leanto] def not64 (x : UInt64) : List UInt64 := [-x, ~~~x]
@[leanto] def gcd (a b : Nat) : Nat := if h : b = 0 then a else gcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)
@[leanto] def ends (s : String) : Char × Char × Option Char × Option Char := (s.front, s.back, s.front?, s.back?)
@[leanto] def glue (a b : String) : String := String.append a b
@[leanto] def backwards (xs : Array Nat) : Array Nat := xs.reverse

@[leanto] def report (n : Nat) : String :=
  let m := n * 7919 + 13
  let i : Int := (n : Int) - 3
  let (p, q) := parts i
  let (a, b, c) := wide8 (.ofNat m)
  let (d, e) := wide16 (.ofNat m)
  let s := ["", "a", "né", "𝔸z"].getD n "xyz"
  let (f, g, h, k) := ends s
  toString (sum [n, m, 100000000, 7] :: nats m n ++ nats n m ++ [gcd m n, gcd (n * 12) 18, p]) ++ toString q ++
    toString (below n 4 :: ints i 7 ++ ints 7 i ++ ints i (-2)) ++ toString [a.toNat, b.toNat, c.toNat, d.toNat, e.toNat, (wide32 (.ofNat (m * m))).toNat] ++
    toString ((not8 (.ofNat m)).map (·.toNat) ++ (not16 (.ofNat m)).map (·.toNat) ++ (not32 (.ofNat m)).map (·.toNat) ++ (not64 (.ofNat m)).map (·.toNat) ++ (not64 0).map (·.toNat)) ++
    toString [f.toNat, g.toNat, (h.getD 'q').toNat, (k.getD 'q').toNat] ++ glue s "!" ++ toString (backwards #[n, m, 1]).toList
end Small.Fixtures.NamedOps
