import Fixtures.Cases

/-! Conformance vectors for `Fixtures.Cases`: `{which, arg, result}` with
Lean's own result. The deep recursions run 20,000 deep (twice JavaScript's
call stack, twenty times Python's); not deeper, because building a list one
`::` at a time is quadratic on the hosts' arrays (docs/archive/findings-2026-11-27_2026-12-06.md). -/

open Lean Fixtures.Cases

def strings : List String :=
  ["", "0", "5", "05", "587", "-587", "-0", "-", "+5", " 5", "5 ", "2+3", "0xff", "1_000",
   "100_000_000", "_1", "1_", "1__0", "-_1", "-0_1", "١٢", "18446744073709551616",
   "-340282366920938463463374607431768211456", "12a", "--5"]

def main : IO Unit := do
  let deep := ["sumList", "doubleAll", "maxList", "alternate", "evens", "addDigits", "triangle", "isort", "joinWith"].flatMap
    fun w => [0, 1, 7, 1000, 20000].map fun k => (s!"deep.{w}", toString k)
  -- tree and mutual recursion (`Fixtures.TreeRec`): degenerate trees and
  -- nested terms 100,000 deep, mutual tail calls 1,000,000 deep; complete
  -- trees and Fibonacci small (they are exponential in `arg`)
  let recs := (["left", "right", "zigzag", "sumTo", "leftSum", "cmds", "evenSum"].flatMap
      fun w => [0, 1, 2, 3, 4, 7, 100000].map fun k => (s!"rec.{w}", toString k)) ++
    ([0, 1, 2, 3, 10].map fun k => ("rec.complete", toString k)) ++
    ([0, 1, 2, 3, 10, 20].map fun k => ("rec.fib", toString k)) ++
    ([0, 1, 2, 7, 1000000, 1000001].map fun k => ("rec.evenOdd", toString k))
  let parse := ["toNat?", "toInt?", "isNat", "isInt"].flatMap fun w => strings.map (w, ·)
  let affixes := ["startsWith", "endsWith"].flatMap fun w =>
    [("", ""), ("abc", ""), ("abc", "a"), ("abc", "c"), ("abc", "abc"), ("abc", "abcd"), ("ab", "b"),
     ("héllo", "hé"), ("héllo", "lo"), ("😀x", "😀"), ("x😀", "😀"), ("aaa", "aa"),
     ("abc", "c"), ("cba", "c"), ("é", "é"), ("😀", "😀"), ("", "x")].map fun (s, a) => (w, s!"{s}|{a}")
  let jps := ["", "0", "7", "123456789012345678901234567890"].flatMap fun o =>
    ["a", "b"].flatMap fun m => ["-5", "0", "3", "100"].flatMap fun x => ["0", "4", "1000"].map fun c =>
      ("joinPoints", s!"{o},{m},{x},{c}")
  let actions := ["stop", "wake", "move", "close", "pause"]
  let enums := actions.flatMap fun a => actions.map fun b => ("enumEq", s!"{a},{b}")
  let max := 2 ^ 53 - 1
  let nats : List Nat := [0, 1, 2, 7, 1700000000000, max - 1, max, max + 1, max + 5, 10 ^ 20]
  let ints : List Int := [0, 1, -1, 7, -7, 1700000000000, max, -max, (max : Int) + 1, -(max : Int) - 1, 10 ^ 20, -(10 ^ 20)]
  let n53s := nats.flatMap fun a => nats.map fun b => ("n53", s!"{a},{b}")
  let i53s := ints.flatMap fun a => ints.map fun b => ("i53", s!"{a},{b}")
  let leases := [((1700000000000 : Int), (30000 : Nat)), (0, 0), (-5, 10), (max, 1), (-max, max), (max - 3, 10)].map
    fun (f, ms) => ("lease", s!"{f},{ms}")
  let fins := ([0, 1, 3, 4, 6, 7, 11, 1000].flatMap fun a => [0, 2, 4, 6, 9].map fun b => ("fin", s!"{a},{b}"))
    ++ ([0, 1, 2, 3, 4, 9].map fun i => ("finIdx", toString i))
    ++ ([0, 1, 2, 5].map fun i => ("vec", toString i))
    ++ (["a", "b", "c", ""].map fun k => ("assoc", k))
  -- nested and mutual types; paths 300 deep (recursion through `attach.map`
  -- and other lambdas still uses the host's stack); the mutual `Even`/`Odd`
  -- and the `Chain` far deeper (loops: Leanto/Machine.lean, Unrecurse)
  let trees := [("trees.full", "0,0"), ("trees.full", "1,1"), ("trees.full", "2,2"), ("trees.full", "3,3"),
    ("trees.full", "2,8"), ("trees.full", "5,4"), ("trees.path", "0"), ("trees.path", "1"),
    ("trees.path", "300"), ("trees.value", "0"), ("trees.value", "1"), ("trees.value", "2"),
    ("trees.value", "6"), ("trees.expr", "0"), ("trees.expr", "1"), ("trees.expr", "2"),
    ("trees.expr", "300"), ("trees.even", "0"), ("trees.even", "1"), ("trees.even", "10"),
    ("trees.even", "150"), ("trees.even", "50000"), ("trees.chain", "0"), ("trees.chain", "200"),
    ("trees.chain", "100000"), ("trees.held", "0"), ("trees.held", "1"), ("trees.held", "200")]
  -- nested `Option`s: `x` is `none`, `-` is `some none` (`Fixtures.NestedOption`)
  let opts := ["x", "-", "0", "5"]
  let nested := opts.map ("nested.ops", ·) ++
    opts.flatMap (fun a => opts.map fun b => ("nested.eq", s!"{a},{b}")) ++
    ["t,0", "f,0", "t,2", "f,3"].map ("nested.unit", ·) ++
    ["", "-", "3", "-,7,0", "0,-,9", "6,-", "2,4"].map ("nested.list", ·) ++
    ["k0", "-,k0", "3,k0", "0,k0", "3,-,k1", "3,-,k2", "-,5,k1"].map ("nested.map", ·) ++
    ["x,t", "-,f", "4,t"].map ("nested.slots", ·)
  -- slicing and patterns (`Fixtures.Strs`): `s|p|r|n`; astral characters
  -- (😀, 𝄞) catch UTF-16 slips, `é` UTF-8 ones
  let strArgs := ["|||0", "abc|||0", "abc|a|-|1", "abc|c|-|2", "abc|abc|xy|3", "abc|abcd|x|5", "aaa|aa|b|1",
    "aaaaa|aa|b|2", "ababab|ab|_|4", "abab|b|$&|1", "héllo|hé|é|2", "héllo|lo|L|4", "😀x😀|😀|:)|1",
    "x𝄞y𝄞|𝄞|-|3", "𝄞|𝄞||1", "12ab34|1|#|2", "007|0|1|1", "a\\1b|\\1|r|0", "x|é|é|9", "abc||-|0"]
  let trims := ["", "  ", " a ", "\t\n a b \r\n", "\x0b a \x0c", "\u00a0a\u00a0", " 😀 ", "a  b"].map
    fun s => s!"{s}|||0"
  let strOps := ["take", "drop", "takeEnd", "dropEnd", "takeWhile", "dropWhile", "takeEndWhile", "dropEndWhile",
    "dropPrefix?", "dropSuffix?", "dropPrefix", "dropSuffix", "startsWith", "endsWith", "isPrefixOf", "contains",
    "any", "all", "replace", "slices", "lists", "helpers"]
  let strs := strOps.flatMap (fun op => strArgs.map (s!"strs.{op}", ·)) ++ (trims ++ strArgs).map ("strs.trim", ·) ++
    ["Hello World|Hello|, |1", "A z\t9_~@[|a|-|0", "Éé ÿ\n|Éé|+|3", "MID|MIDDLE||2"].map ("strs.helpers", ·)
  -- string positions (`Fixtures.StrPos`): `s|p|n`, UTF-8 byte offsets on
  -- 1-, 2-, 3- and 4-byte characters (é, €, ∃, 😀, 𝒫), so that `n` and the
  -- `raw` walks land mid-character and past the end
  let posStrs := ["", "a", "é", "€", "😀", "aé€😀b", "L∃∀N", "𝒫(A)", "x,1é,€2,😀,", "a,,b,", "12ab34", "😀😀", "héllo, wörld"]
  let posPats := [",", "", "é", "😀", "ab", "l"]
  let posPatArgs := posStrs.flatMap fun s => posPats.map fun p => s!"{s}|{p}|0"
  -- (`""` too: a search for the empty pattern from every position)
  let posNumArgs := posStrs.flatMap fun s => [",", "😀", ""].flatMap fun p => [0, 1, 2, 3, 5, 100, 4294967297, 18446744073709551616].map fun n => s!"{s}|{p}|{n}"
  -- the operations that ignore the pattern and the number run once per string
  let posOnce := posStrs.map fun s => s!"{s}|,|0"
  let pos := (["raw", "extract", "walk", "pos", "bangs"].flatMap fun w => posOnce.map (s!"pos.{w}", ·)) ++
    (["find?", "find", "revFind?", "fields", "split", "splitInclusive", "splitArray"].flatMap
      fun w => posPatArgs.map (s!"pos.{w}", ·)) ++
    (["getBang", "arith", "posOps", "posFind", "slice", "substring"].flatMap fun w => posNumArgs.map (s!"pos.{w}", ·))
  -- `for` over an `Array` (`Fixtures.ArrayLoops`)
  let arrays := ["sum", "firstBig", "sumUntil", "check", "pairs"].flatMap
      (fun w => ["", "0", "3", "1,2,3", "4,6,9,2", "7,0,3", "2,4,6,0,5", "1,3,8,1"].map (s!"arrays.{w}", ·)) ++
    ["1,2,3,4,1,3", "5,6,7,0,3", "1,2,0,0", "9,9,2,9"].map ("arrays.sumRange", ·) ++
    ["", "a", "ab,c,def", "😀,héllo,x"].map ("arrays.stats", ·)
  -- generic code at an `Option` type (`Fixtures.GenericOption`): `-` is `none`
  let generic := ["last", "acc", "lookup", "two", "unit", "holder", "opts", "opts2", "twoOpts", "someLast",
      "someLast3", "lookupOpt", "holderOpts", "boxes", "pickLast", "pickMapped",
      "trail", "trailKeep", "trailLoop", "hasSome", "tree"].flatMap
    fun w => ["", "-", "3", "3,-", "-,3", "1,-,2", "-,-", "4,5,6"].map (s!"generic.{w}", ·)
  -- function values applied to too few or too many arguments (`Fixtures.Partial`)
  let partials := ["filterBy", "filterMod", "mapBy", "curry3", "overApply", "eraseDups", "eraseDupsStr",
      "eraseDupsPt", "force"].flatMap
    fun w => ["", "0", "3", "1,2,1,3,2", "5,4,3,2,1,0", "7,7,7"].map (s!"partial.{w}", ·)
  -- `USize` arithmetic, which wraps at 2^64 (`Fixtures.USizes`): pairs of
  -- edge values, and arrays with a factor
  let edges : List Nat := [0, 1, 7, 2 ^ 32, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 5, 3 * 10 ^ 19]
  let usizes := (["add", "sub", "mul", "divMod", "bits", "compare"].flatMap fun w =>
      edges.flatMap fun a => edges.map fun b => (s!"usize.{w}", s!"{a},{b}")) ++
    (["ofNat", "toNat", "lit", "widths"].flatMap fun w => edges.map fun a => (s!"usize.{w}", toString a)) ++
    (["sumScaled", "sizeTimes", "getAt", "loopAndSize", "sizeAsState"].flatMap fun w =>
      ["0", "1", "3,4,5", s!"{2 ^ 63},2,3", s!"{2 ^ 64 - 1},1,2,3", s!"{2 ^ 64 + 2},10,20,30"].map (s!"usize.{w}", ·))
  -- TypeScript printer edge cases (`Fixtures.Printing`)
  let prints := (["t,t", "t,f", "f,t", "f,f", "x,t", "x,f"].map ("print.getD", ·)) ++
    (["takeOne", "onSent", "allFirst", "underscores", "allAllowed", "restarted", "headOr"].flatMap fun w =>
      ["", "3", "1,2", "1,3,5", "5,4,3,3,1", "0,1,2,9"].map (s!"print.{w}", ·))
  let globals := ["", "4", "1,2,3", "9,8,7,6"].map ("globals.all", ·) ++
    (["both", "box", "two"].flatMap fun w => ["", "x", "héllo"].map (s!"collide.{w}", ·)) ++
    (["0", "3", "12"].map ("nest.both", ·))
  -- old maps and arrays read after an update (`Fixtures.Aliasing`)
  let aliases := ["after", "branches", "inList", "closure", "snapshots", "field", "nested", "set", "union",
    "foldInit", "foldOther", "foldReads", "loopParam", "loopSet", "listAppend", "consShared",
    "consFold", "consReads", "consBoth", "consClosure", "double", "strShared", "strReads", "strFold",
    "strClosure", "fieldKeep", "fieldTwice", "fieldLoop", "fieldFold", "fieldAlias", "fieldClosure",
    "fieldBoth", "fieldRead", "fieldNested", "fieldInList", "fieldConst", "fieldHold", "eqArr", "eqTally",
    "inMap", "arrInList", "joinSet", "backEdge", "pushSelf", "selfAppend", "selfAppendField", "pushClosure",
    "pushHolder", "pushInto", "pushElem", "setClosure", "pushReads", "strSelf"].flatMap fun w =>
      [0, 1, 5].map fun k => (s!"alias.{w}", toString k)
  -- the scaling benchmarks at small sizes (`Fixtures.Perf`; the names are
  -- tests/perf/benches.tsv's)
  let perfs := ["consLoop", "consShared", "consRec", "matchRec", "tailHelper", "dropLoop", "parserRest", "loopRest", "prependLoop", "listGet", "forLet", "forRead",
    "pushLoop", "pushShared", "setLoop", "setFor", "recShare", "pushCalls", "pushField", "setField", "fieldPush", "stepLoop", "hostStep", "pairFold", "pairSplit", "pairTwins", "pairSnapshots", "pairNested", "pairLoop", "revFlat", "revFlatLoop", "runEffects", "nestedField",
    "fieldShared", "strPush", "strAppend", "strLength", "posWalk", "posOpt", "posFields", "posFresh", "posFindStr", "mapInsert",
    "mapShared", "mapTwoVersions", "mapGetPresent", "mapGetDInsert", "mapAlterPush", "mapModifyPush",
    "tmapInsertSorted", "tmapInsertReverse", "tmapInsertRandom", "tmapGet", "tmapContains", "tmapErase", "tmapToList",
    "tmapFold"].flatMap fun w => [0, 1, 7].map fun k => (s!"perf.{w}", toString k)
  -- hash tables in locals keyed by value (`Fixtures.MapKeys`)
  let keys := ["struct", "nested", "enum", "decEq", "pair", "strings", "loop", "lists"].flatMap fun w =>
    ["", "a", "ab,ab", "abc,xyz,abc,de", "héllo,😀,hello,𝄞x,ab,abcdefg,abc", "x,y,x,yy,zzz,y"].map (s!"keys.{w}", ·)
  let perfs := perfs ++ ["treeDeep", "treeSmall", "treeBalanced", "mutualDeep", "evalDeep", "evalSmall"].flatMap
    fun w => [0, 1, 7, 30].map fun k => (s!"perf.{w}", toString k)
  -- `UIntN` literals typed by their context (`Fixtures.Literals`)
  let lits := ["list", "array", "map", "struct", "generic", "map2", "cons"].flatMap fun w =>
    [0, 5, 255, 300].map fun k => (s!"lits.{w}", toString k)
  -- closures built in a loop, each over its own iteration (`Fixtures.LoopClosures`)
  let loopfns := ["index", "local", "acc"].flatMap fun w =>
    [0, 1, 5, 200].map fun k => (s!"loopfn.{w}", toString k)
  -- `Array.modify` in loops (`Fixtures.Modify`)
  let modifies := ["nats", "strs"].flatMap fun w => [0, 1, 4].map fun k => (s!"modify.{w}", toString k)
  -- `Option.getD` with an empty default (`Fixtures.Defaults`)
  let defaults := ["list", "str", "map"].flatMap fun w => [0, 3].map fun k => (s!"defaults.{w}", toString k)
  let cases := (deep ++ recs ++ parse ++ affixes ++ jps ++ enums ++ n53s ++ i53s ++ leases ++ fins ++ trees ++ nested ++ strs ++ pos ++ arrays ++ generic ++ partials ++ usizes ++ prints ++ globals ++ aliases ++ keys ++ perfs ++ lits ++ loopfns ++ modifies ++ defaults).map fun (w, a) =>
    Json.mkObj [("which", .str w), ("arg", .str a), ("result", .str (run w a))]
  IO.println (Json.arr cases.toArray).pretty
