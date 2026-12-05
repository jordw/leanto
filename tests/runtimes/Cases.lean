import Leanto.Json
import Examples.Cart
import Examples.Semver

/-! Lean's results for tests/runtimes (run.sh), one per line, tab-separated:
each host program (Go, Rust, Python, Ruby, Java) reads these lines, recomputes
every result with two separately generated trees (Examples.Cart and
Examples.Semver, `leanto gen --runtime package`) on the one runtime installed
from the repository, and prints the lines again; its output must be this.

- `items <JSON>`: the host decodes the list with the generated codec and
  encodes it again
- `subtotal <n>`: `Examples.Cart.subtotal` of those items (2^64: a `Nat`
  past 64 bits)
- `version <text> <toString>`: `Version.parse`, then `Version.toString`
- `satisfies <range> <version> <true|false>`: `Examples.Semver.satisfies` -/

open Lean Leanto

deriving instance EncodeJson for Examples.Cart.Tier, Examples.Cart.LineItem

def items : List Examples.Cart.LineItem :=
  [{ sku := "a", unitCents := 250, qty := 3 },
   { sku := "b", unitCents := 2 ^ 64, qty := 2 },
   { sku := "é😀", unitCents := 0, qty := 7 }]

def versions : List String :=
  ["1.2.3", "1.2.3-alpha.1", "2.0.0+build.5", "0.0.1-rc.1", "1.10.0"]

def ranges : List String :=
  ["^1.2.0", ">=1.2.3 <2.0.0", "~0.0.1", "<1.0.0 || >=2.0.0", "1.2.3"]

def main : IO Unit := do
  IO.println s!"items\t{encodeJson items}"
  IO.println s!"subtotal\t{Examples.Cart.subtotal items}"
  for s in versions do
    let some v := Examples.Semver.Version.parse s | throw <| IO.userError s!"{s}: not a version"
    IO.println s!"version\t{s}\t{v.toString}"
    for r in ranges do
      IO.println s!"satisfies\t{r}\t{s}\t{Examples.Semver.satisfies r v}"
