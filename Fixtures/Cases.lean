import Fixtures.Deep
import Fixtures.TreeRec
import Fixtures.Bounded
import Fixtures.Finite
import Fixtures.Trees
import Fixtures.NestedOption
import Fixtures.Strs
import Fixtures.StrPos
import Fixtures.ArrayLoops
import Fixtures.GenericOption
import Fixtures.Partial
import Fixtures.USizes
import Fixtures.Printing
import Fixtures.Globals
import Fixtures.Collide
import Fixtures.PyOnly.Pkg.Child
import Fixtures.Aliasing
import Fixtures.Perf
import Fixtures.MapKeys
import Fixtures.Literals
import Fixtures.LoopClosures
import Fixtures.Modify
import Fixtures.Defaults

/-! Cases every language replays by name: `run which arg` returns a string,
compared with Lean's own (tests/vectors/Cases.lean → cases.json), so one
small harness per language covers them all.

* `deep.*`: the non-tail recursions of `Fixtures.Deep` on inputs `arg` deep;
* `rec.*`: tree and mutual recursion (`Fixtures.TreeRec`), as deep;
* `toNat?`, `toInt?`, `isNat`, `isInt`, `startsWith`, `endsWith`: Lean's
  string functions that go through `String.Slice`, translated through
  `Leanto.Impl`;
* `joinPoints`: several matches and ifs in a row, which Lean's compiler
  turns into join points that jump to one another;
* `enumEq`: `=`, `≠` and `==` on an enum with derived equality;
* `fin`, `finIdx`, `vec`, `assoc`: `Fin n` arithmetic and indexing, `Vector`,
  a structure with an instance parameter (`Fixtures.Finite`);
* `trees.*`: nested and mutual inductive types (`Fixtures.Trees`);
* `n53`, `i53`, `lease`: `Leanto.Nat53`/`Int53` arithmetic on edge values
  (saturation at ±(2^53 - 1), truncated subtraction, Euclidean division);
* `nested.*`: nested `Option`s (`Fixtures.NestedOption.runNested`);
* `strs.*`: slicing and pattern functions on strings (`Fixtures.Strs`);
* `pos.*`: string positions, searching and splitting (`Fixtures.StrPos`);
* `arrays.*`: `for` loops over an `Array` (`Fixtures.ArrayLoops`);
* `generic.*`: generic code used at an `Option` type (`Fixtures.GenericOption`);
* `partial.*`: function values applied to too few or too many arguments (`Fixtures.Partial`);
* `usize.*`: `USize` arithmetic, which wraps at 2^64 (`Fixtures.USizes`);
* `print.*`: TypeScript printer edge cases (`Fixtures.Printing`);
* `globals.*`: declarations named like JavaScript globals (`Fixtures.Globals`);
* `collide.*`: names that collide once printed (`Fixtures.Collide`);
* `nest.*`: a module and its child module declaring the same name (`Fixtures.PyOnly.Pkg.Child`);
* `alias.*`: old maps and arrays read after an update (`Fixtures.Aliasing`);
* `keys.*`: hash tables in locals keyed by value (`Fixtures.MapKeys`);
* `perf.*`: the scaling benchmarks (`Fixtures.Perf`, tests/perf/). -/

namespace Fixtures.Cases

open Fixtures.Deep Fixtures.Bounded Fixtures.Finite Fixtures.Trees Leanto

inductive Mode | a | b

/-- An enum with derived equality: `=`, `≠` and `==` on it are the host's
own comparison (`===` in TypeScript, `==` in Rust), not a match. -/
inductive Action | stop | wake | move | close | pause
  deriving DecidableEq, BEq

@[leanto] def isClose (a : Action) : Bool := if a = .close then true else false
@[leanto] def differ (a b : Action) : Bool := a ≠ b
@[leanto] def same (a b : Action) : Bool := a == b

@[leanto] def action? (s : String) : Option Action :=
  if s == "stop" then some .stop else if s == "wake" then some .wake
  else if s == "move" then some .move else if s == "close" then some .close
  else if s == "pause" then some .pause else none

structure Result where
  d : Int
  total : Int
  due : Nat
  paid : Bool

/-- Matches and ifs in sequence (the shape that once failed to translate:
"a jump past an enclosing join point"). -/
@[leanto] def joinPoints (o : Option Nat) (m : Mode) (x : Int) (credit : Nat) : Result × Nat :=
  let d := match o with
    | some k => (k : Int)
    | none => 0
  let y := x - d
  let total := match m with
    | .a => y + 1
    | .b => y
  let applied := if total > 0 then min credit total.toNat else 0
  let due := total.toNat - applied
  let credit' := credit - applied + (-total).toNat
  ({ d, total, due, paid := due = 0 }, credit')

@[leanto] def showOpt (o : Option String) : String :=
  match o with
  | some s => s!"some {s}"
  | none => "none"

/-- The nested and mutual types of `Fixtures.Trees`: `w` is the operation,
`arg` its numbers (`width,depth` for a full tree). -/
@[leanto] def trees (w arg : String) : String :=
  let ns := (arg.splitOn ",").map fun x => x.toNat?.getD 0
  let a := ns.headD 0
  let b := (ns.drop 1).headD 0
  if w == "full" then
    let t := Tree.full a b "n"
    let ls := t.labels
    let t2 := t.mapLabels (· ++ "!")
    s!"size={t.size} depth={t.depth} labels={ls.length} first={ls.headD ""} last={ls.getLastD ""} " ++
      s!"render={if t.size ≤ 40 then t2.render else "…"}"
  else if w == "path" then
    let t := Tree.path a
    s!"size={t.size} depth={t.depth} labels={t.labels.length}"
  else if w == "value" then
    let v := Value.sample a
    s!"sum={v.sum} n={((v.get? "n").map Value.render).getD "-"} len={v.render.length} " ++
      s!"render={if a ≤ 2 then v.render else "…"}"
  else if w == "expr" then
    let e := Expr.chain (a + 1)
    s!"eval={e.eval []} len={e.render.length} render={if a ≤ 2 then e.render else "…"}"
  else if w == "chain" then s!"sum={(Chain.down a).sum}"
  else if w == "held" then s!"sum={(Held.down a).sum}"
  else if w == "even" then
    let (a, b) := (Even.ofNat (2 * a)).count
    s!"path={a} alts={b}"
  else "unknown"

/-- The `Fixtures.Deep` recursions on inputs `n` deep. -/
@[leanto] def deep (which : String) (n : Nat) : String :=
  let xs := (List.range n).map fun i => (i * 7919) % 1000
  if which == "sumList" then toString (sumList xs)
  else if which == "doubleAll" then describe (doubleAll xs)
  else if which == "maxList" then toString (maxList xs)
  else if which == "alternate" then toString (alternate xs true)
  else if which == "evens" then describe (evens xs)
  else if which == "addDigits" then
    -- 99…9 (n nines) + 1: a carry through every digit, then one more digit
    describe (addDigits (List.replicate n 9) [1] 0)
  else if which == "triangle" then toString (triangle n)
  else if which == "isort" then describe (isort (List.range n))
  else if which == "joinWith" then
    let s := joinWith "," ((List.range n).map toString)
    s!"len={s.length} start={String.ofList (s.toList.take 12)}"
  else "unknown"

@[leanto] def run (which arg : String) : String :=
  match which.splitOn "." with
  | ["deep", w] => deep w (arg.toNat?.getD 0)
  | ["rec", w] => Fixtures.TreeRec.runRec w (arg.toNat?.getD 0)
  | ["trees", w] => trees w arg
  | ["nested", w] => Fixtures.NestedOption.runNested w arg
  | ["strs", w] => Fixtures.Strs.runStrs w arg
  | ["pos", w] => Fixtures.StrPos.runPos w arg
  | ["arrays", w] => Fixtures.ArrayLoops.runArrays w arg
  | ["generic", w] => Fixtures.GenericOption.runGeneric w arg
  | ["partial", w] => Fixtures.Partial.runPartial w arg
  | ["usize", w] => Fixtures.USizes.runUSize w arg
  | ["print", w] => Fixtures.Printing.runPrinting w arg
  | ["globals", w] => Fixtures.Globals.runGlobals w arg
  | ["collide", w] => Fixtures.Collide.runCollide w arg
  | ["nest", "both"] => Fixtures.PyOnly.Pkg.Child.bothLabels (arg.toNat?.getD 0)
  | ["alias", w] => Fixtures.Aliasing.runAlias w (arg.toNat?.getD 0)
  | ["keys", w] => Fixtures.MapKeys.runKeys w arg
  | ["perf", w] => Fixtures.Perf.runPerf w (arg.toNat?.getD 0)
  | ["lits", w] => Fixtures.Literals.runLits w (arg.toNat?.getD 0)
  | ["loopfn", w] => Fixtures.LoopClosures.runLoopFns w (arg.toNat?.getD 0)
  | ["modify", w] => Fixtures.Modify.runModify w (arg.toNat?.getD 0)
  | ["defaults", w] => Fixtures.Defaults.runDefaults w (arg.toNat?.getD 0)
  | _ =>
  if which == "startsWith" || which == "endsWith" then
    -- `s|affix`
    match arg.splitOn "|" with
    | [s, a] =>
      -- with a `String` pattern, and with its first character as a `Char` pattern
      let c := a.toList.headD ' '
      let byStr := if which == "startsWith" then s.startsWith a else s.endsWith a
      let byChar := if which == "startsWith" then s.startsWith c else s.endsWith c
      s!"{byStr} char={byChar}"
    | _ => "bad arg"
  else if which == "toNat?" then showOpt (arg.toNat?.map toString)
  else if which == "toInt?" then showOpt (arg.toInt?.map toString)
  else if which == "isNat" then toString arg.isNat
  else if which == "isInt" then toString arg.isInt
  else if which == "n53" || which == "i53" || which == "lease" then
    match arg.splitOn "," with
    | [x, y] =>
      if which == "n53" then n53Ops (Nat53.ofNat (x.toNat?.getD 0)) (Nat53.ofNat (y.toNat?.getD 0))
      else if which == "i53" then i53Ops (Int53.ofInt (x.toInt?.getD 0)) (Int53.ofInt (y.toInt?.getD 0))
      else
        let l : Lease := { leaseFrom := Int53.ofInt (x.toInt?.getD 0), leaseMs := Nat53.ofNat (y.toNat?.getD 0) }
        s!"endsAt={l.endsAt.val} liveAtStart={l.live l.leaseFrom} liveAtEnd={l.live l.endsAt} total={(totalMs ((∅ : Std.HashMap String Nat53).insert "a" l.leaseMs |>.insert "b" 3) ["a", "b", "c", "a"]).val}"
    | _ => "bad arg"
  else if which == "fin" then
    -- `a,b`: as `Fin 7` and `Fin 5` (reduced modulo the bound)
    match arg.splitOn "," with
    | [x, y] =>
      let a := x.toNat?.getD 0
      let b := y.toNat?.getD 0
      let a7 : Fin 7 := ⟨a % 7, Nat.mod_lt _ (by decide)⟩
      let b7 : Fin 7 := ⟨b % 7, Nat.mod_lt _ (by decide)⟩
      let a5 : Fin 5 := ⟨a % 5, Nat.mod_lt _ (by decide)⟩
      let b5 : Fin 5 := ⟨b % 5, Nat.mod_lt _ (by decide)⟩
      let (mul, sub, last, lt) := finOps a5 b5
      s!"add={(finAdd a7 b7).val} mul={mul} sub={sub} last={last} lt={lt} sumFin={sumFin a}"
    | _ => "bad arg"
  else if which == "finIdx" then
    let xs : Array String := #["zero", "one", "two", "three"]
    let i := (arg.toNat?.getD 0) % xs.size
    at? xs ⟨i, Nat.mod_lt _ (by decide)⟩
  else if which == "vec" then
    -- `i`: an index into `vec`, modulo 3
    let i : Fin 3 := ⟨(arg.toNat?.getD 0) % 3, Nat.mod_lt _ (by decide)⟩
    let (total, atI) := vecOps vec i
    s!"total={total} at={atI} map={(vecMap vec).toArray.toList} size={vec.size}"
  else if which == "assoc" then
    match assocTest arg with
    | some v => s!"some {v}"
    | none => "none"
  else if which == "enumEq" then
    match arg.splitOn ",", (arg.splitOn ",").map action? with
    | [_, _], [some a, some b] => s!"isClose={isClose a} differ={differ a b} same={same a b}"
    | _, _ => "bad arg"
  else if which == "joinPoints" then
    -- `o,m,x,credit`, with `o` empty for `none` and `m` one of `a`, `b`
    match arg.splitOn "," with
    | [o, m, x, c] =>
      let (r, c') := joinPoints o.toNat? (if m == "a" then .a else .b) (x.toInt?.getD 0) (c.toNat?.getD 0)
      s!"d={r.d} total={r.total} due={r.due} paid={r.paid} credit={c'}"
    | _ => "bad arg"
  else "unknown"

end Fixtures.Cases
