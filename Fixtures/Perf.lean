import Leanto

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

/-! ### Lists -/

/-- `k :: acc`, `n` times (a loop). -/
def consGo (acc : List Nat) : Nat → List Nat
  | 0 => acc
  | k + 1 => consGo (k :: acc) k

/-- `k :: acc` while `prev` still holds `acc`: Lean's lists share their
tails, so this costs no more than `consGo`. -/
def consSharedGo (acc prev : List Nat) : Nat → Nat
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
def pushSharedGo (arr prev : Array Nat) : Nat → Nat
  | 0 => arr.size + prev.size
  | k + 1 => pushSharedGo (arr.push k) arr k

/-- `arr.set! i k` on every step. -/
def setGo (arr : Array Nat) : Nat → Array Nat
  | 0 => arr
  | k + 1 => setGo (arr.set! (k % (arr.size + 1)) k) k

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
def fieldSharedGo (l prev : Log) : Nat → Nat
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
def appendStrGo (s : String) : Nat → String
  | 0 => s
  | k + 1 => appendStrGo (s ++ "ab") k

/-- `s.length`, `n` times, on one string. -/
def lengthGo (s : String) (acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 => lengthGo s (acc + s.length) k

/-! ### Maps -/

abbrev M := Std.HashMap Nat Nat

/-- `m.insert k k` while `prev` still holds the map before the insert. -/
def insertSharedGo (m prev : M) : Nat → Nat
  | 0 => m.size + prev.size
  | k + 1 => insertSharedGo (m.insert k k) m k

def build (n : Nat) : M :=
  (List.range n).foldl (fun m i => m.insert i i) {}

@[leanto] def runPerf (w : String) (n : Nat) : String :=
  toString <| match w with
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
  -- arrays
  | "pushLoop" => (pushGo #[] n).size
  | "pushShared" => pushSharedGo #[] #[] n
  | "setLoop" => (setGo (Array.replicate n 0) n).size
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
  | "fieldShared" => fieldSharedGo { log := #[], count := 0 } { log := #[], count := 0 } n
  | "nestedField" => (nestedGo { inner := { buf := #[], hits := 0 }, name := "o" } n).inner.buf.size
  -- strings
  | "strPush" => (pushStrGo "" n).length
  | "strAppend" => (appendStrGo "" n).length
  -- not Latin-1: Ruby counts an ASCII string's characters, and Java a
  -- Latin-1 one's, in constant time
  | "strLength" => lengthGo (String.ofList ('ā' :: List.replicate n 'a')) 0 n
  -- maps
  | "mapInsert" => (build n).size
  | "mapShared" => insertSharedGo {} {} n
  | "mapTwoVersions" =>
    let m1 := build n
    let m2 := m1.insert n n
    (List.range n).foldl (fun acc i => acc + m1.getD i 0 + m2.getD (i + 1) 0) 0
  | _ => 0

end Fixtures.Perf
