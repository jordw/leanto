import Leanto
/-! Randomized differential test: a linear congruential generator written in
Lean picks operands of 0 to ~200 bits (biased to the u64/i64 boundaries);
Lean and the generated Rust compute the same report. -/
namespace Probe.Fuzz

@[leanto] def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

/-- A number of a random size: 0, near 2^63, near 2^64, or up to 2^200. -/
@[leanto] def pick (s : Nat) : Nat × Nat :=
  let s1 := next s
  let s2 := next s1
  let s3 := next s2
  let kind := s1 % 6
  let r := s2 * 2^64 + s3
  let v := if kind == 0 then s2 % 4
    else if kind == 1 then 2^63 - 2 + s2 % 4
    else if kind == 2 then 2^64 - 2 + s2 % 4
    else if kind == 3 then s2
    else if kind == 4 then r % (2^(s3 % 200 + 1))
    else s2 % 1000
  (v, s3)

@[leanto] def pickInt (s : Nat) : Int × Nat :=
  let (v, s') := pick s
  (if s' % 2 == 0 then Int.ofNat v else -Int.ofNat v, next s')

@[leanto] def natLine (a b : Nat) : String :=
  s!"{a + b} {a - b} {a * b} {a / b} {a % b} {a &&& b} {a ||| b} {a ^^^ b} {a >>> (b % 300)} {a <<< (b % 130)} {decide (a < b)} {a == b}"

@[leanto] def intLine (a b : Int) : String :=
  s!"{a + b} {a - b} {a * b} {a / b} {a % b} {decide (a < b)} {a == b} {a.toNat} {a.natAbs} {Int.emod a b} {Int.ediv a b} {a.sign} {-a}"

@[leanto] def run (n s : Nat) (acc : List String) : List String :=
  match n with
  | 0 => acc.reverse
  | k + 1 =>
    let (a, s1) := pick s
    let (b, s2) := pick s1
    let (i, s3) := pickInt s2
    let (j, s4) := pickInt s3
    run k s4 (s!"{a} {b} {i} {j} | {natLine a b} | {intLine i j}" :: acc)

@[leanto] def report : List String := run 3000 42 []

end Probe.Fuzz
