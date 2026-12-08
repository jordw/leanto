import Lean.Data.Json

/-! `Float.sqrt` and `Float.floor` of values whose NaN results depend on the
host's sign bit: on x86-64, `sqrtsd` of a negative number gives the default
NaN, 0xfff8000000000000, with the sign bit set. Lean's `sqrt` and `floor` of
a negative quiet NaN give Lean's one NaN, 0x7ff8000000000000, whatever sign
the host's NaN carries; the Rust runtime must match these bits. Each case is an input's bits, and Lean's
`toBits` of `sqrt` and of `floor` applied to `Float.ofBits` of them (the
inputs are host values the tests pass in directly, not literals a compiler
can fold). One case per line. -/

open Lean

def inputs : List UInt64 :=
  [0xc000000000000000, -- -2.0
   0xbff0000000000000, -- -1.0
   0xbfe0000000000000, -- -0.5
   0xfff0000000000000, -- -inf
   0xffefffffffffffff, -- -max
   0x8000000000000001, -- the smallest negative subnormal
   0x8000000000000000, -- -0.0 (sqrt gives -0.0: no NaN)
   0xfff8000000000000, -- a negative quiet NaN
   0xfff8000000000001, -- a negative quiet NaN with a payload
   0x4000000000000000, -- 2.0
   0x3ff0000000000000, -- 1.0
   0x7ff0000000000000] -- +inf

def case (b : UInt64) : Json :=
  let x := Float.ofBits b
  Json.mkObj [("bits", .str (toString b)),
    ("sqrt", .str (toString (Float.sqrt x).toBits)),
    ("floor", .str (toString (Float.floor x).toBits))]

def main : IO Unit := do
  let out := inputs.map (fun b => (case b).compress)
  IO.println ("[\n" ++ ",\n".intercalate out ++ "\n]")
