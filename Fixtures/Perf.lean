import Leanto
import Fixtures.TreeRec
import Fixtures.HostStep
import Fixtures.PairFold
import Fixtures.MapUpdate
import Fixtures.NestedFold
import Fixtures.OrderedMapPerf
import Fixtures.ListLoopPerf
import Fixtures.MinimalCoreBench

/-! Scaling benchmarks: one per row of docs/costs.md that names one. Each
`perf.<name>` (`runPerf`) does about `n` operations of one kind and returns
a small checksum. `bin/test --perf` (tests/perf/) times them at several `n`
in Lean and in every language, and compares how the time grows: a language
whose time grows faster than Lean's on a benchmark has a primitive that
costs more than Lean's. Inputs are built with operations that are linear in
every language (`List.range`, `List.map`, `List.replicate`), so only the
operation under test can grow faster. Replayed for correctness at small `n`
as `perf.*` (tests/vectors/Cases.lean). -/

namespace Fixtures.Perf

/-- `⌊log₂ n⌋` (`Nat.log2` has no leanto primitive). -/
def log2 (n : Nat) (acc : Nat := 0) : Nat :=
  if n < 2 then acc else log2 (n / 2) (acc + 1)

open Fixtures.TreeRec in
/-- Tree and mutual recursion (plain host calls): deep, and shallow but
called often. -/
def recBench (w : String) (n : Nat) : Nat :=
  match w with
  -- one path `n` deep
  | "treeDeep" => (BTree.leftPath n).size
  -- `n / 7` trees of 7 nodes
  | "treeSmall" => (List.range (n / 7)).foldl (fun acc i => acc + (BTree.complete 3 i).sum) 0
  -- one complete tree of about `n / 2` nodes (`n` is 2000 · 2^k)
  | "treeBalanced" => (BTree.complete (log2 n) 1).sum
  -- mutual tail calls `n` deep, and mutual calls with work after them
  | "mutualDeep" => (if isEven n then 1 else 0) + evenSum n
  -- a term nested `n` deep, and `n / 4` small terms
  | "evalDeep" => ((Term.sumTo n).eval []).toNat
  | "evalSmall" => (List.range (n / 4)).foldl (fun acc i => acc + ((Term.leftSum (i % 4)).eval []).natAbs) 0
  | _ => 0

/-! ### Lists -/

/-- `k :: acc`, `n` times (a loop). -/
def consGo (acc : List Nat) : Nat → List Nat
  | 0 => acc
  | k + 1 => consGo (k :: acc) k

/-- `k :: acc` while `prev` still holds `acc`: Lean's lists share their
tails, so this costs no more than `consGo`. -/
@[leanto_cost_lint "perf benchmark: a shared list consed onto with lengths read (docs/costs.md)"] def consSharedGo (acc prev : List Nat) : Nat → Nat
  | 0 => acc.length + prev.length
  | k + 1 => consSharedGo (k :: acc) acc k

/-- A map written by hand: not a loop, so it builds its result with `::` as
the recursion unwinds. -/
def double : List Nat → List Nat
  | [] => []
  | x :: xs => 2 * x :: double xs

/-- A sum written by hand (not a tail call): takes the list apart with a
`match` on every step. -/
def sumRec : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumRec xs

/-- The tail of a list, in its own function: a `match` outside a loop. -/
def rest : List Nat → List Nat
  | [] => []
  | _ :: t => t

/-- Walks a list through `rest`, `fuel` steps at most. -/
def countRest : Nat → List Nat → Nat → Nat
  | 0, _, c => c
  | f + 1, xs, c => if xs.isEmpty then c else countRest f (rest xs) (c + 1)

/-- Walks a list through `List.drop 1`. -/
def countDrop : Nat → List Nat → Nat → Nat
  | 0, _, c => c
  | f + 1, xs, c => if xs.isEmpty then c else countDrop f (xs.drop 1) (c + 1)

/-- Skips spaces and returns the rest: a loop whose result is what is left
of its list (a parser's shape). -/
def skipSpaces : List Char → List Char
  | ' ' :: t => skipSpaces t
  | xs => xs

/-- Counts the words of `xs` by calling `skipSpaces` once per word. -/
def countWords : Nat → List Char → Nat → Nat
  | 0, _, c => c
  | f + 1, xs, c =>
    match skipSpaces xs with
    | [] => c
    | _ :: t => countWords f t (c + 1)

/-- Skips the elements below `k` and returns the rest. -/
def skipBelow (k : Nat) (xs : List Nat) : List Nat :=
  match xs with
  | x :: t => if x < k then skipBelow k t else xs
  | [] => []

/-- Calls `skipBelow` once per element at least 1. -/
def countSkips : Nat → List Nat → Nat → Nat
  | 0, _, c => c
  | f + 1, xs, c =>
    match skipBelow 1 xs with
    | [] => c
    | _ :: t => countSkips f t (c + 1)

/-- `[k] ++ acc`, `n` times. -/
def prependGo (acc : List Nat) : Nat → List Nat
  | 0 => acc
  | k + 1 => prependGo ([k] ++ acc) k

/-! ### Arrays -/

/-- `arr.push k`, `n` times, with nothing else holding `arr`. -/
def pushGo (arr : Array Nat) : Nat → Array Nat
  | 0 => arr
  | k + 1 => pushGo (arr.push k) k

/-- `arr.push k` while `prev` still holds the array before the push: Lean
copies it on every step too. -/
@[leanto_cost_lint "perf benchmark: the shared case Lean also copies (docs/costs.md)"] def pushSharedGo (arr prev : Array Nat) : Nat → Nat
  | 0 => arr.size + prev.size
  | k + 1 => pushSharedGo (arr.push k) arr k

/-- `arr.set! i k` on every step. -/
def setGo (arr : Array Nat) : Nat → Array Nat
  | 0 => arr
  | k + 1 => setGo (arr.set! (k % (arr.size + 1)) k) k

/-- `arr := arr.set! i (i + 1)` in a `for` loop: the bounds check reads the
array before the update moves it (audit R1). -/
def setFor (n : Nat) : Nat := Id.run do
  let mut arr := Array.replicate n 0
  for i in [0:n] do
    arr := arr.set! i (i + 1)
  return arr.size + arr[n / 2]!

/-- `pushGo arr 1`, `n` times: a loop entered once per element. -/
def pushCallsGo (arr : Array Nat) : Nat → Array Nat
  | 0 => arr
  | k + 1 => pushCallsGo (pushGo arr 1) k

structure Log where
  log : Array Nat
  count : Nat

/-- One step of a state machine whose state holds an array. -/
def step (l : Log) (i : Nat) : Log :=
  { l with log := l.log.push i, count := l.count + 1 }

/-- One step that overwrites an element of the state's array. -/
def setStep (l : Log) (i : Nat) : Log :=
  { l with log := l.log.set! (i % (l.log.size + 1)) i, count := l.count + 1 }

/-- `{ l with log := l.log.push k }`, `n` times: a structure's field pushed
onto in a loop. -/
def fieldPushGo (l : Log) : Nat → Log
  | 0 => l
  | k + 1 => fieldPushGo { l with log := l.log.push k, count := l.count + 1 } k

/-- `setStep`, a step function that sets an element of its state's field,
called in a loop. -/
def stepLoopGo (l : Log) : Nat → Log
  | 0 => l
  | k + 1 => stepLoopGo (setStep l k) k

/-- A field pushed onto while `prev` still holds the state before the push:
Lean copies the array on every step too. -/
@[leanto_cost_lint "perf benchmark: the shared case Lean also copies (docs/costs.md)"] def fieldSharedGo (l prev : Log) : Nat → Nat
  | 0 => l.log.size + prev.log.size
  | k + 1 => fieldSharedGo { l with log := l.log.push k } l k

structure Inner where
  buf : Array Nat
  hits : Nat

structure Outer where
  inner : Inner
  name : String

/-- `{ o with inner := { o.inner with buf := o.inner.buf.push k } }`, `n`
times: a field of a field. -/
def nestedGo (o : Outer) : Nat → Outer
  | 0 => o
  | k + 1 => nestedGo { o with inner := { o.inner with buf := o.inner.buf.push k, hits := o.inner.hits + 1 } } k

/-! ### Strings -/

/-- `s.push 'a'`, `n` times. -/
def pushStrGo (s : String) : Nat → String
  | 0 => s
  | k + 1 => pushStrGo (s.push 'a') k

/-- `s ++ "ab"`, `n` times. -/
@[leanto_cost_lint "perf benchmark measuring string append in a loop (docs/costs.md)"] def appendStrGo (s : String) : Nat → String
  | 0 => s
  | k + 1 => appendStrGo (s ++ "ab") k

/-- `s.length`, `n` times, on one string. -/
def lengthGo (s : String) (acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 => lengthGo s (acc + s.length) k

/-! ### String positions -/

/-- The digits of `s`, walking its valid positions with `get` and `next`. -/
def digitsGo (s : String) (p : s.Pos) (acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 =>
    if h : p = s.endPos then acc
    else digitsGo s (p.next h) (if (p.get h).isDigit then acc + 1 else acc) k

/-- The digits of `s`, walked with the `Option` forms of positions
(`p.get?`, `p.next?`): `Leanto.Impl` functions, whose string parameter Rust
borrows (it was cloned per call). -/
def optGo (s : String) (p : s.Pos) (acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 =>
    match p.get?, p.next? with
    | some c, some q => optGo s q (if c.isDigit then acc + 1 else acc) k
    | _, _ => acc

/-- The total size of the comma-separated fields of `s`, each found with
`Pos.find` from the end of the last (a parser's loop). -/
def fieldsGo (s : String) (p : s.Pos) (acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 =>
    let q := p.find ','
    let acc := acc + (s.extract p q).length
    if h : q = s.endPos then acc else fieldsGo s (q.next h) acc k

/-- `utf8ByteSize` and a position read of five strings in turn (passed
round in the parameters), more than the TypeScript, Java and Python
runtimes keep the UTF-8 form of. -/
def freshGo (a b c d e : String) (acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 =>
    let size := acc + a.utf8ByteSize + (String.Pos.Raw.get a ⟨1⟩).toNat
    freshGo b c d e a size k

/-! ### Maps -/

abbrev M := Std.HashMap Nat Nat

/-- `m.insert k k` while `prev` still holds the map before the insert. -/
def insertSharedGo (m prev : M) : Nat → Nat
  | 0 => m.size + prev.size
  | k + 1 => insertSharedGo (m.insert k k) m k

def build (n : Nat) : M :=
  (List.range n).foldl (fun m i => m.insert i i) {}

/-! ### Recursive types -/

inductive Spine where
  | stop
  | step (n : Nat) (rest : Spine)

/-- `.step k acc`, `n` times (a loop). -/
def spineGo (acc : Spine) : Nat → Spine
  | 0 => acc
  | k + 1 => spineGo (.step k acc) k

def spineIsStop : Spine → Bool
  | .stop => true
  | _ => false

/-- Reads each tail twice: an O(1) test, then the recursion. Lean shares
the tail (a reference count); Rust held it in a `Box`, so passing it to the
test copied the rest of the spine (audit/rs R3). -/
def countSteps : Spine → Nat
  | .stop => 0
  | .step _ r => (if spineIsStop r then 0 else 1) + countSteps r

@[leanto] def runPerf (w : String) (n : Nat) : String :=
  toString <| match w with
  -- the minimal-core trial (docs/spikes/minimal-core/benches.tsv)
  | "mcFilter" | "mcFind" | "mcAny" | "mcRaft" => Fixtures.MinimalCoreBench.check w n
  -- lists
  | "consLoop" => (consGo [] n).length
  | "consShared" => consSharedGo [] [] n
  | "consRec" => (double (List.range n)).length
  | "matchRec" => sumRec (List.range n)
  | "tailHelper" => countRest (n + 1) (List.range n) 0
  | "dropLoop" => countDrop (n + 1) (List.range n) 0
  | "parserRest" =>
    countWords (n + 1) ((List.range (2 * n)).map fun i => if i % 2 == 0 then 'a' else ' ') 0
  | "loopRest" => countSkips (n + 1) ((List.range (2 * n)).map (· % 2)) 0
  | "prependLoop" => (prependGo [] n).length
  -- a list walked by position (Fixtures/ListLoopPerf.lean)
  | "listGet" => Fixtures.ListLoopPerf.run w n
  | "forLet" => Fixtures.ListLoopPerf.run w n
  | "forRead" => Fixtures.ListLoopPerf.run w n
  -- arrays
  | "pushLoop" => (pushGo #[] n).size
  | "pushShared" => pushSharedGo #[] #[] n
  | "setLoop" => (setGo (Array.replicate n 0) n).size
  | "setFor" => setFor n
  | "recShare" => countSteps (spineGo .stop n)
  | "pushCalls" => (pushCallsGo #[] n).size
  | "pushField" =>
    let l := (List.range n).foldl step { log := #[], count := 0 }
    l.log.size + l.count
  | "setField" =>
    let l := (List.range n).foldl setStep { log := Array.replicate n 0, count := 0 }
    l.log.size + l.count
  | "fieldPush" => (fieldPushGo { log := #[], count := 0 } n).log.size
  | "stepLoop" =>
    let l := stepLoopGo { log := Array.replicate n 0, count := 0 } n
    l.log.size + l.count
  -- a state machine driven one event at a time: here Lean's loop; the
  -- TypeScript runner (tests/ts/perf.ts) drives `stepConsume` from host code
  | "hostStep" =>
    let s := (List.range n).foldl (fun s i => Fixtures.HostStep.step s (i + 1)) { log := #[], count := 0 }
    s.log.size + s.count
  -- a fold whose accumulator is a pair holding arrays (Fixtures/PairFold.lean)
  | "pairFold" => Fixtures.PairFold.check w n
  | "pairSplit" | "pairTwins" | "pairSnapshots" | "pairNested" | "pairLoop" => Fixtures.PairFold.check w n
  | "revFlat" => Fixtures.NestedFold.check w n
  | "revFlatLoop" => Fixtures.NestedFold.check w n
  | "runEffects" => Fixtures.NestedFold.check w n
  | "fieldShared" => fieldSharedGo { log := #[], count := 0 } { log := #[], count := 0 } n
  | "nestedField" => (nestedGo { inner := { buf := #[], hits := 0 }, name := "o" } n).inner.buf.size
  -- tree and mutual recursion
  | "treeDeep" | "treeSmall" | "treeBalanced" | "mutualDeep" | "evalDeep" | "evalSmall" => recBench w n
  -- strings
  | "strPush" => (pushStrGo "" n).length
  | "strAppend" => (appendStrGo "" n).length
  -- not Latin-1: Ruby counts an ASCII string's characters, and Java a
  -- Latin-1 one's, in constant time
  | "strLength" => lengthGo (String.ofList ('ā' :: List.replicate n 'a')) 0 n
  -- string positions, on text with 2- and 3-byte characters
  | "posWalk" =>
    let s := String.ofList ((List.range n).map fun i => if i % 3 == 0 then '7' else if i % 3 == 1 then 'é' else '€')
    digitsGo s s.startPos 0 (n + 1)
  | "posOpt" =>
    let s := String.ofList ((List.range n).map fun i => if i % 3 == 0 then '7' else if i % 3 == 1 then 'é' else '€')
    optGo s s.startPos 0 (n + 1)
  | "posFields" =>
    let s := ",".intercalate ((List.range n).map fun i => if i % 2 == 0 then "é1" else "€")
    fieldsGo s s.startPos 0 (n + 1)
  | "posFresh" =>
    let t (i : Nat) := String.ofList ('é' :: List.replicate n (Char.ofNat (97 + i)))
    freshGo (t 0) (t 1) (t 2) (t 3) (t 4) 0 n
  -- a string pattern searched for in a non-ASCII string, the worst case of
  -- a byte-by-byte search: it nearly matches at every one of the n offsets
  | "posFindStr" =>
    let s := String.ofList ('é' :: List.replicate n 'a')
    let p := String.ofList (List.replicate (n / 4) 'a' ++ ['b'])
    (s.find p).offset.byteIdx
  -- maps
  | "mapInsert" => (build n).size
  | "mapShared" => insertSharedGo {} {} n
  -- an array inside a map appended to (Fixtures/MapUpdate.lean)
  | "mapGetDInsert" => Fixtures.MapUpdate.run w n
  | "mapAlterPush" => Fixtures.MapUpdate.run w n
  | "mapModifyPush" => Fixtures.MapUpdate.run w n
  | "mapTwoVersions" =>
    let m1 := build n
    let m2 := m1.insert n n
    (List.range n).foldl (fun acc i => acc + m1.getD i 0 + m2.getD (i + 1) 0) 0
  -- `m[k]` with a proof that `k` is present (`map_get_present`)
  | "mapGetPresent" =>
    let m := build n
    (List.range (n + 1)).foldl (fun acc k => if h : k ∈ m then acc + m[k] else acc) 0
  -- ordered maps (`Std.TreeMap`, Fixtures/OrderedMapPerf.lean)
  | "tmapInsertSorted" => Fixtures.OrderedMapPerf.run w n
  | "tmapInsertReverse" => Fixtures.OrderedMapPerf.run w n
  | "tmapInsertRandom" => Fixtures.OrderedMapPerf.run w n
  | "tmapGet" => Fixtures.OrderedMapPerf.run w n
  | "tmapContains" => Fixtures.OrderedMapPerf.run w n
  | "tmapErase" => Fixtures.OrderedMapPerf.run w n
  | "tmapToList" => Fixtures.OrderedMapPerf.run w n
  | "tmapFold" => Fixtures.OrderedMapPerf.run w n
  | _ => 0

end Fixtures.Perf
