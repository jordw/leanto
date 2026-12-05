import Probe
open Probe.Rb Probe.Fuzz
def M := "Probe::Fuzz"

/-- a deterministic LCG -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64
def rands (seed n : Nat) : List Nat := Id.run do
  let mut s := seed
  let mut out := []
  for _ in [0:n] do
    s := lcg s
    out := (s / 2^33) :: out
  return out.reverse

def alpha : Array String := #["a", "b", "é", "😀", "ab", "a"]
def rstr (rs : List Nat) : String := String.join (rs.map fun r => alpha[r % alpha.size]!)

def checks : List String := Id.run do
  let mut out := []
  for seed in [1:41] do
    let rs := rands seed 300
    let ops := (List.range 100).map fun i => (rs[3*i]!, rs[3*i+1]!, rs[3*i+2]! % 12)
    out := out ++ [chk s!"mapOps seed {seed}" s!"{M}.map_ops({rb ops})" (mapOps ops),
      chk s!"arrOps seed {seed}" s!"{M}.arr_ops({rb ops})" (arrOps ops),
      chk s!"stOps seed {seed}" s!"{M}.st_ops({rb (rs.take 60 |>.map (· % 20))})" (stOps (rs.take 60 |>.map (· % 20)))]
  for seed in [100:700] do
    let rs := rands seed 20
    let s := rstr (rs.take (rs[0]! % 9))
    let p := rstr ((rs.drop 10).take (rs[1]! % 3))
    let a := rs[2]! % 14
    let b := rs[3]! % 14
    out := out ++ [chk s!"split {repr s} {repr p}" s!"{M}.split({rb s}, {rb p})" (split s p),
      chk s!"repl {repr s} {repr p}" s!"{M}.repl({rb s}, {rb p}, \"<>\")" (repl s p "<>"),
      chk s!"findSub {repr s} {repr p}" s!"{M}.find_sub({rb s}, {rb p})" (findSub s p),
      chk s!"extract {repr s} {a} {b}" s!"{M}.extract({rb s}, {a}, {b})" (extract s a b),
      chk s!"nextPrev {repr s} {a}" s!"{M}.next_prev({rb s}, {a})" (nextPrev s a),
      chk s!"dropWhileA {repr s}" s!"{M}.drop_while_a({rb s})" (dropWhileA s),
      chk s!"trimRightB {repr s}" s!"{M}.trim_right_b({rb s})" (trimRightB s),
      chk s!"isPre {repr p} {repr s}" s!"{M}.is_pre({rb p}, {rb s})" (isPre p s)]
  return out
#eval emit checks
