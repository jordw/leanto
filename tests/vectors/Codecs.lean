import Leanto.Json
import Std.Data.TreeMap
import Std.Data.TreeSet
import Examples.Cart
import Examples.ORSet
import Examples.Paxos
import Examples.Raft
import Examples.Semver
import Fixtures.Classes
import Fixtures.Lib
import Fixtures.NestedOption
import Fixtures.GenericOption
import Fixtures.Regress
import Fixtures.Semantics
import Fixtures.Spike
import Fixtures.Trees
import Fixtures.JsonNames

/-! Ground truth for the generated JSON codecs (docs/design.md §3.5): Lean
computes values of the fixture and example types and writes them with
`Leanto.EncodeJson` (derived below, independently of leanto's IR). Each case
is `{"kind", "args", "json"}`: tests/ts/codec.test.ts computes the same value
in TypeScript from `kind` and `args`, and checks that its codec decodes
`json` to that value and encodes the value to `json`, character for
character. -/

open Lean Leanto

deriving instance EncodeJson for Examples.Cart.Tier, Examples.Cart.LineItem
deriving instance EncodeJson for Examples.ORSet.Tag, Examples.ORSet.State,
  Examples.ORSet.Replica, Examples.ORSet.Op
deriving instance EncodeJson for Examples.Paxos.Ballot, Examples.Paxos.Msg,
  Examples.Paxos.Packet, Examples.Paxos.Phase, Examples.Paxos.Node, Examples.Paxos.Event,
  Examples.Paxos.Cluster, Examples.Paxos.Config
deriving instance EncodeJson for Examples.Raft.Entry, Examples.Raft.Msg, Examples.Raft.Packet,
  Examples.Raft.Role, Examples.Raft.Node, Examples.Raft.Event, Examples.Raft.Config,
  Examples.Raft.Cluster
deriving instance EncodeJson for Examples.Semver.Ident, Examples.Semver.Version,
  Examples.Semver.Op, Examples.Semver.Comparator
deriving instance EncodeJson for Fixtures.Classes.Money, Fixtures.Lib.Order, Ordering
deriving instance EncodeJson for Fixtures.Regress.Pt, Fixtures.Regress.Wide,
  Fixtures.Regress.Narrow, Fixtures.Regress.Labeled, Fixtures.Regress.Meter, Fixtures.Regress.Mode,
  Fixtures.Regress.Move, Fixtures.Regress.Odd
deriving instance EncodeJson for Fixtures.Semantics.Pt, Fixtures.Semantics.Suit,
  Fixtures.Semantics.Color
deriving instance EncodeJson for Fixtures.Trees.Tree
deriving instance EncodeJson for Fixtures.Trees.Value
deriving instance EncodeJson for Fixtures.Trees.Expr, Fixtures.Trees.Stmt
deriving instance EncodeJson for Fixtures.Spike.Pair, Fixtures.Spike.Shape, Fixtures.Spike.PosNat
deriving instance EncodeJson for Fixtures.NestedOption.Slots
deriving instance EncodeJson for Fixtures.GenericOption.Holder
deriving instance EncodeJson for Fixtures.JsonNames.Rate, Fixtures.JsonNames.Shape, Fixtures.JsonNames.Dir

def case [EncodeJson α] (kind : String) (args : List String) (v : α) : Json :=
  Json.mkObj [("kind", .str kind), ("args", .arr (args.map Json.str).toArray), ("json", .str (encodeJson v))]

def paxosCfgs : List Examples.Paxos.Config :=
  [{ size := 3, dropPct := 0, timeoutPct := 2 }, { size := 5, dropPct := 10, timeoutPct := 5 },
   { size := 7, dropPct := 30, timeoutPct := 10 }]

def raftCfgs : List Examples.Raft.Config := [
  { size := 3, timeoutPct := 3, heartbeatPct := 10, clientPct := 8, crashPct := 0,
    partitionPct := 0, dropPct := 0, dupPct := 0 },
  { size := 5, timeoutPct := 3, heartbeatPct := 8, clientPct := 5, crashPct := 1,
    partitionPct := 1, dropPct := 10, dupPct := 5 }]

/-- Paxos and Raft clusters: every packet, phase and log in flight. -/
def clusters : List Json :=
  (paxosCfgs.zipIdx.flatMap fun (cfg, i) => [7, 123456789, 18446744073709551615].flatMap fun seed =>
    [0, 25, 300].map fun steps =>
      case "paxos.simulate" [toString i, toString seed, toString steps]
        (Examples.Paxos.simulate cfg (UInt64.ofNat seed) steps)) ++
  (raftCfgs.zipIdx.flatMap fun (cfg, i) => [1, 99, 4242].flatMap fun seed =>
    [0, 40, 400].map fun steps =>
      case "raft.simulate" [toString i, toString seed, toString steps]
        (Examples.Raft.simulate cfg (UInt64.ofNat seed) steps))

/-- One Paxos/Raft step from a fresh node: `Node × List Packet`. -/
def steps : List Json :=
  let pn := Examples.Paxos.Node.init 1 [0, 2]
  let rn := Examples.Raft.Node.init 1 [0, 2]
  [case "paxos.step.propose" [] (Examples.Paxos.step pn (.propose "v\"1\"")),
   case "paxos.step.timeout" [] (Examples.Paxos.step pn .timeout),
   case "raft.step.timeout" [] (Examples.Raft.step rn .electionTimeout),
   case "raft.step.request" [] (Examples.Raft.step rn (.clientRequest "set x"))]

def orsetOps : List Examples.ORSet.Op :=
  [.add 0 "a", .add 1 "b", .add 0 "𝄞", .remove 0 "a", .merge 1 0, .add 2 "é", .merge 2 1,
   .remove 2 "b", .add 1 "a", .merge 0 2]

def orset : List Json :=
  (List.range (orsetOps.length + 1)).map fun k =>
    case "orset.run" [toString k] (Examples.ORSet.run 3 (orsetOps.take k))

def semvers : List String :=
  ["1.2.3", "0.0.0", "10.20.30-alpha.1+build.5", "1.0.0-rc.1.x-y", "1.2", "01.2.3",
   "99999999999999999999.0.0"]

def semver : List Json :=
  semvers.map fun s => case "semver.parse" [s] (Examples.Semver.Version.parse s)

/-- Values written out on both sides. -/
def fixed : List Json :=
  open Examples Fixtures in [
  case "cart.items" [] ([{ sku := "a-1", unitCents := 250, qty := 3 }, { sku := "", unitCents := 0, qty := 18446744073709551616 }] : List Cart.LineItem),
  case "cart.tiers" [] [Cart.Tier.basic, .silver, .gold],
  case "trees.full" ["3", "3"] (Trees.Tree.full 3 3 "n"),
  case "trees.path" ["200"] (Trees.Tree.path 200),
  case "trees.value" ["3"] (Trees.Value.sample 3),
  case "trees.expr" ["4"] (Trees.Expr.chain 4),
  case "spike.pair" [] (Spike.swap ({ fst := "x", snd := "y" } : Spike.Pair String)),
  case "spike.pairNat" [] (Spike.swap ({ fst := 1, snd := 2 } : Spike.Pair Nat)),
  case "spike.shapes" [] [Spike.Shape.circle 2, .rect 3 4, .empty],
  case "spike.posnat" [] Spike.PosNat.one,
  case "regress.labeled" [] [Regress.mkItem "t", .blank],
  case "regress.wide" [] (Regress.narrow (Regress.bumpA { a := 1, b := 2, c := 3 }), Regress.bumpA { a := 1, b := 2, c := 3 }),
  case "regress.pt" [] ([{ x := 0, y := -5 }, { x := 7, y := 123456789012345678901234567890 }] : List Regress.Pt),
  case "regress.widths" [] (Regress.widths 4294967295),
  case "regress.meters" ["5"] (Regress.meters 5),
  case "regress.odd" [] Regress.oddSample,
  case "semantics.pt" [] ({ x := -1, y := 1 } : Semantics.Pt),
  case "semantics.enums" [] (Semantics.Suit.spades, [Semantics.Color.red, .blue]),
  case "lib.split" [] (Lib.split [{ id := "o1", cents := 5, paid := true }, { id := "o\n2", cents := 0, paid := false }]),
  case "classes.money" [] ([⟨0⟩, ⟨12345⟩] : List Classes.Money),
  case "classes.order" [] [Classes.order 1 2, Classes.order 2 2, Classes.order 3 2],
  case "builtin.strings" [] ["", "\"quoted\" \\ back", "tab\tnl\ncr\rff\x0cbs\x08nul\x00us\x1f del\x7f", "é 𝄞   "],
  case "builtin.chars" [] ['a', '"', '\x00', 'é', '𝄞', '￿'],
  case "builtin.except" [] ([.ok 3, .error "bad"] : List (Except String Nat)),
  case "builtin.optionUnit" [] ([none, some ()] : List (Option Unit)),
  case "builtin.options" [] ([none, some 0] : List (Option Nat)),
  case "builtin.nestedOptions" [] ([none, some none, some (some 0)] : List (Option (Option Nat))),
  case "builtin.optionMap" [] (Std.HashMap.ofList [("a", none), ("b", some 2)] : Std.HashMap String (Option Nat)),
  case "nested.slots" ["x", "t"] (Fixtures.NestedOption.mkSlots none true),
  case "nested.slots" ["-", "f"] (Fixtures.NestedOption.mkSlots (some none) false),
  case "nested.slots" ["4", "t"] (Fixtures.NestedOption.mkSlots (some (some 4)) true),
  -- a generic structure at an `Option` type: a copy of it, `v` boxed
  case "generic.holder" [""] (Fixtures.GenericOption.mkHolder (Fixtures.GenericOption.parseOpts "")),
  case "generic.holder" ["3,-"] (Fixtures.GenericOption.mkHolder (Fixtures.GenericOption.parseOpts "3,-")),
  case "generic.holder" ["-,3"] (Fixtures.GenericOption.mkHolder (Fixtures.GenericOption.parseOpts "-,3")),
  -- the copy of `Holder` that keeps a type parameter (`Holder (Option β)` in
  -- generic code), at `β := Nat`
  case "generic.holderOpts" [""] (Fixtures.GenericOption.holderOfOpts (Fixtures.GenericOption.parseOpts "")),
  case "generic.holderOpts" ["3,-"] (Fixtures.GenericOption.holderOfOpts (Fixtures.GenericOption.parseOpts "3,-")),
  case "generic.holderOpts" ["-,3"] (Fixtures.GenericOption.holderOfOpts (Fixtures.GenericOption.parseOpts "-,3")),
  case "builtin.uints" [] ((255 : UInt8), (65535 : UInt16), (4294967295 : UInt32), (18446744073709551615 : UInt64)),
  case "builtin.ints" [] ([0, -1, 1, -18446744073709551617] : List Int),
  -- numbers longer than Python's 4300-digit `int`/`str` limit, and than the
  -- chunks Java, Go and Rust convert directly (zeros at a chunk's start)
  case "builtin.bigNats" ["20000"] ([7 ^ 20000, 10 ^ 20000 + 1] : List Nat),
  case "builtin.bigInts" ["20000"] ([-(7 ^ 20000), -(10 ^ 20000) - 1] : List Int),
  case "builtin.map" [] (Std.HashMap.ofList [(("b", 2), true), (("a", 10), false), (("a", 9), true)] : Std.HashMap (String × Nat) Bool),
  case "builtin.set" [] (Std.HashSet.ofList ["z", "é", "𝄞", "", "a"] : Std.HashSet String),
  -- ordered maps and sets: key order, the last value of a repeated key (docs/design.md §3.3.1)
  case "builtin.treeMap" [] (Std.TreeMap.ofList [("z", 1), ("", 2), ("é", 3), ("😀", 4), ("a", 5), ("a", 6)] : Std.TreeMap String Nat),
  case "builtin.treeSet" [] (Std.TreeSet.ofList [3, -1, 2, 3] : Std.TreeSet Int),
  -- names that are not identifiers everywhere: JSON keys and tags are Lean's
  case "names.rate" ["7"] (Fixtures.JsonNames.mkRate 7),
  case "names.shapes" ["7"] (Fixtures.JsonNames.mkShapes 7),
  case "names.dir" ["0"] (Fixtures.JsonNames.mkDir 0),
  case "names.dir" ["1"] (Fixtures.JsonNames.mkDir 1),
  case "names.dir" ["2"] (Fixtures.JsonNames.mkDir 2),
  case "builtin.unit" [] ()]

def main : IO Unit :=
  IO.println (Json.arr (clusters ++ steps ++ orset ++ semver ++ fixed).toArray).pretty
