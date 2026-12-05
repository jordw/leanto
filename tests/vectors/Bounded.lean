import Fixtures.Bounded

/-! Conformance vectors for `Nat53`/`Int53` given values past their bound by a
host whose numbers are 64-bit (Rust's `u64`/`i64`, Go's, Java's `long`):
Lean's proof that a value is in range has no counterpart there. Such a host
computes each operation of `Fixtures.Bounded.n53Ops`/`i53Ops` as Lean defines
it, on the values as given, and saturates arithmetic results as
`Nat53.ofNat`/`Int53.ofInt` do (Leanto/Bounded.lean); comparisons, `min` and
`max` see the values as given. `n53OpsHost`/`i53OpsHost` write that out over
`Nat`/`Int`, and `main` first checks that on values in range they are exactly
`n53Ops`/`i53Ops`. Each case is `{"fn", "args", "result"}` with decimal
strings, one per line. -/

open Lean Leanto Fixtures.Bounded

def n53OpsHost (a b : Nat) : String :=
  let o (x : Nat) : Nat := (Nat53.ofNat x).val
  s!"add={o (a + b)} sub={o (a - b)} mul={o (a * b)} div={o (a / b)} mod={o (a % b)} " ++
  s!"min={min a b} max={max a b} lt={decide (a < b)} le={decide (a ≤ b)} eq={a == b} " ++
  s!"ne={decide (a ≠ b)} toInt53={(Int53.ofNat a).val} succ={o (a + 1)} pred={o (a - 1)}"

def i53OpsHost (a b : Int) : String :=
  let o (x : Int) : Int := (Int53.ofInt x).val
  s!"add={o (a + b)} sub={o (a - b)} mul={o (a * b)} div={o (a / b)} mod={o (a % b)} " ++
  s!"neg={o (-a)} min={min a b} max={max a b} lt={decide (a < b)} le={decide (a ≤ b)} " ++
  s!"eq={a == b} toNat53={(Nat53.ofNat a.toNat).val} succ={o (a + 1)} pred={o (a - 1)}"

def nats : List Nat :=
  [0, 1, 2, 7, 1000, max53 - 1, max53, max53 + 1, 2 ^ 60, 2 ^ 63, 2 ^ 64 - 2, 2 ^ 64 - 1]

def ints : List Int :=
  [0, 1, -1, 7, -7, max53, -(max53 : Int), max53 + 1, -(max53 : Int) - 1, 2 ^ 62,
   2 ^ 63 - 1, -(2 ^ 63) + 1, -(2 ^ 63)]

def case (fn : String) (args : List Nat ⊕ List Int) (result : String) : Json :=
  let args := match args with
    | .inl ns => ns.map (Json.str ∘ toString)
    | .inr is => is.map (Json.str ∘ toString)
  Json.mkObj [("fn", .str fn), ("args", .arr args.toArray), ("result", .str result)]

def main : IO Unit := do
  -- in range, the host's reading is Lean's own
  for a in nats do
    for b in nats do
      if h : a ≤ max53 ∧ b ≤ max53 then
        unless n53OpsHost a b == n53Ops ⟨a, h.1⟩ ⟨b, h.2⟩ do
          throw (IO.userError s!"n53OpsHost {a} {b} differs from n53Ops")
  for a in ints do
    for b in ints do
      if h : a.natAbs ≤ max53 ∧ b.natAbs ≤ max53 then
        unless i53OpsHost a b == i53Ops ⟨a, h.1⟩ ⟨b, h.2⟩ do
          throw (IO.userError s!"i53OpsHost {a} {b} differs from i53Ops")
  let cases := (nats.flatMap fun a => nats.map fun b => case "n53Ops" (.inl [a, b]) (n53OpsHost a b)) ++
    (ints.flatMap fun a => ints.map fun b => case "i53Ops" (.inr [a, b]) (i53OpsHost a b))
  IO.println ("[\n" ++ ",\n".intercalate (cases.map (·.compress)) ++ "\n]")
