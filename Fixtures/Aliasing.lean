import Leanto

/-! Values an update must leave as they were. Lean updates a map or an array
in place only when nothing else holds it; the generated code's maps keep
versions and its arrays are updated in place only when no other variable
can see them (docs/design.md §3.4, "Map updates"; Leanto/InPlace.lean).
Each case keeps an old value alive, through a variable, a list, a structure,
a closure or another map, and reads it after the update. Replayed by
`Fixtures.Cases.run` as `alias.*` (tests/vectors/Cases.lean). -/

namespace Fixtures.Aliasing

abbrev M := Std.HashMap String Nat

def build (n : Nat) : M :=
  (List.range n).foldl (fun m i => m.insert (toString i) i) {}

def showMap (m : M) : String :=
  let ks := ((List.range 12).map toString).filter m.contains
  s!"{m.size}:{",".intercalate (ks.map fun k => s!"{k}={m.getD k 0}")}"

structure Holder where
  claims : M
  tags : Std.HashSet String
  log : Array Nat

/-- Pushes `0 … n-1` onto `arr` in a loop (a tail call, so a loop variable). -/
def pushN (arr : Array Nat) : Nat → Array Nat
  | 0 => arr
  | k + 1 => pushN (arr.push k) k

/-- Sets every index to `v`, in a loop. -/
def setAll (arr : Array Nat) (v : Nat) (i : Nat) : Array Nat :=
  if h : i < arr.size then setAll (arr.set i v) v (i + 1) else arr
termination_by arr.size - i
decreasing_by simp_all [Array.size_set]; omega

/-- `ys` appended one element at a time onto `acc`. -/
@[leanto_cost_lint "deliberate aliasing case: the old value is kept on purpose, to test that an update leaves it unchanged (this file's header)"]
def appendEach (acc : List Nat) : List Nat → List Nat
  | [] => acc
  | y :: ys => appendEach (acc ++ [y]) ys

/-- Conses `0 … n-1` onto `acc` in a loop: `acc` is built in reverse, in
place (Leanto/InPlace.lean, "Lists built by `::`"). -/
def consN (acc : List Nat) : Nat → List Nat
  | 0 => acc
  | k + 1 => consN (k :: acc) k

/-- Conses its own length: a read that does not depend on the order. -/
@[leanto_cost_lint "deliberate aliasing case: the old value is kept on purpose, to test that an update leaves it unchanged (this file's header)"]
def consLen (acc : List Nat) : Nat → List Nat
  | 0 => acc
  | k + 1 => consLen (acc.length :: acc) k

/-- Reads its head: not built in reverse. -/
def consHead (acc : List Nat) : Nat → List Nat
  | 0 => acc
  | k + 1 => consHead ((acc.headD 0 + k) :: acc) k

/-- Returns the list twice, once reversed. -/
def consBoth (acc : List Nat) : Nat → List Nat × List Nat
  | 0 => (acc, acc.reverse)
  | k + 1 => consBoth (k :: acc) k

/-- A map by hand: conses onto the result of its recursive call. -/
def incr : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: incr xs

/-- Pushes `n` characters onto `s` in a loop: built in place (Leanto/InPlace.lean,
"Strings built by `push` and `++`"). -/
def pushS (s : String) : Nat → String
  | 0 => s
  | k + 1 => pushS (s.push (Char.ofNat (97 + k % 26))) k

/-- Reads the string it appends to: stays a string. -/
@[leanto_cost_lint "deliberate aliasing case: the old value is kept on purpose, to test that an update leaves it unchanged (this file's header)"]
def pushLen (s : String) : Nat → String
  | 0 => s
  | k + 1 => pushLen (s ++ toString s.length) k

/-- Returns the string twice. -/
@[leanto_cost_lint "deliberate aliasing case: the old value is kept on purpose, to test that an update leaves it unchanged (this file's header)"]
def pushBoth (s : String) : Nat → String × String
  | 0 => (s, s ++ "!")
  | k + 1 => pushBoth (s ++ toString k) k

/-! ### Arrays in structure fields (Leanto/Own.lean)

A state threaded through step functions is updated in place when nothing
else holds the old state. Each case below keeps an old state, or a part of
one, and reads it after a step. -/

structure St where
  log : Array Nat
  votes : Array Nat
  items : List Nat
  n : Nat

structure Box where
  st : St
  tag : String

def initSt : St := { log := #[], votes := #[0, 0, 0], items := [], n := 0 }

/-- One step: a push onto one field, a set in another, an append to a list. -/
def stepSt (s : St) (i : Nat) : St :=
  { s with log := s.log.push i, votes := s.votes.set! (i % 3) i, items := s.items ++ [i], n := s.n + 1 }

/-- `k` steps, threading the state (a loop). -/
def runSt (s : St) : Nat → St
  | 0 => s
  | k + 1 => runSt (stepSt s k) k

/-- A step only when `i` is even: otherwise the state as it was. -/
def maybeStep (s : St) (i : Nat) : St :=
  if i % 2 == 0 then stepSt s i else s

/-- A push onto the state inside a box: a nested field. -/
def stepBox (b : Box) (i : Nat) : Box :=
  { b with st := { b.st with log := b.st.log.push i } }

/-- The state after a step, and the one before it. -/
def stepBoth (s : St) (i : Nat) : St × St := (stepSt s i, s)

/-- A step that reads the field it updates after the update. -/
def stepRead (s : St) (i : Nat) : St × Nat :=
  let t := { s with log := s.log.push i }
  (t, s.log.size + t.log.size)

def showSt (s : St) : String := s!"{s.log}/{s.votes}/{s.items}/{s.n}"

/-- What host code passes is never updated in place: `Hold` values come
from the host (tests/*/regress tests call these twice on one value). -/
@[leanto] structure Hold where
  log : Array Nat
  tags : List String
  n : Nat

def holdGo (h : Hold) : Nat → Hold
  | 0 => h
  | k + 1 => holdGo { h with log := h.log.push k, tags := h.tags ++ [toString k], n := h.n + 1 } k

/-- `k` pushes onto the host's value's fields, in a loop. -/
@[leanto] def holdRun (h : Hold) (k : Nat) : Hold := holdGo h k

/-- One push and one set on the host's value. -/
@[leanto] def holdStep (h : Hold) (i : Nat) : Hold :=
  { h with log := (h.log.push i).set! 0 i, n := h.n + 1 }

/-! ### An update whose other arguments hold the array it updates

An in-place update evaluates its other arguments first, so they may read
the array (`a.push a.size`), but not keep it: appending a list to itself,
or pushing a closure, a structure or the array itself that holds it, must
leave what they hold as it was (Leanto/Own.lean, `readUses`). -/

/-- `a ++ a`, `k` times. -/
@[leanto_cost_lint "deliberate aliasing case: the old value is kept on purpose, to test that an update leaves it unchanged (this file's header)"]
def selfAppend (a : List Nat) : Nat → List Nat
  | 0 => a
  | k + 1 => selfAppend (a ++ a) k

/-- `a ++ a` on a field. -/
def selfAppendField (s : St) : Nat → St
  | 0 => s
  | k + 1 => selfAppendField { s with items := s.items ++ s.items } k

/-- Pushes a closure that reads the array's size later. -/
def pushClosure (a : Array (Unit → Nat)) : Nat → Array (Unit → Nat)
  | 0 => a
  | k + 1 => pushClosure (a.push (fun _ => a.size)) k

/-- Pushes a structure that holds the array. -/
@[leanto_cost_lint "deliberate aliasing case: the old value is kept on purpose, to test that an update leaves it unchanged (this file's header)"]
def pushHolder (a : Array Nat) (hs : List St) : Nat → Array Nat × List St
  | 0 => (a, hs)
  | k + 1 =>
    let h : St := { log := a, votes := #[], items := [], n := k }
    pushHolder (a.push k) (h :: hs) k

/-- A structure holding the array, built in the push itself. -/
@[leanto_cost_lint "deliberate aliasing case: the old value is kept on purpose, to test that an update leaves it unchanged (this file's header)"]
def pushInto (s : St) : Nat → St × List St
  | 0 => (s, [])
  | k + 1 =>
    let (t, rest) := pushInto { s with log := s.log.push k } k
    (t, s :: rest)

/-- Pushes an element of the array, and its size, onto it. -/
@[leanto_cost_lint "deliberate aliasing case: the old value is kept on purpose, to test that an update leaves it unchanged (this file's header)"]
def pushElem (a : Array (Array Nat)) : Nat → Array (Array Nat)
  | 0 => a
  | k + 1 => pushElem (a.push (a.getD 0 #[]) |>.push #[a.size]) k

def hundred (_ : Unit) : Nat := 100

/-- Sets an element to a closure that reads the array later. -/
@[leanto_cost_lint "deliberate aliasing case: the old value is kept on purpose, to test that an update leaves it unchanged (this file's header)"]
def setClosure (a : Array (Unit → Nat)) : Nat → Array (Unit → Nat)
  | 0 => a
  | k + 1 => setClosure (a.set! 0 (fun _ => a.size + k)) k

/-- Reads only: a size, an element, a fold (updated in place). -/
def pushReads (a : Array Nat) : Nat → Array Nat
  | 0 => a
  | k + 1 => pushReads (a.push (a.size + a.getD 0 0 + a.foldl (· + ·) 0)) k

/-- `s ++ s` on a string built in a loop. -/
@[leanto_cost_lint "deliberate aliasing case: the old value is kept on purpose, to test that an update leaves it unchanged (this file's header)"]
def strSelf (s : String) : Nat → String
  | 0 => s
  | k + 1 => strSelf ((s ++ s).push (Char.ofNat (97 + k))) k

/-! ### Arrays compared and stored after updates in place

In Python an array updated in place is a list, which never equals the tuple
it stands for: each case below compares or stores one its owner built in
place (Leanto/Own.lean, "Python"). -/

structure Tally where
  hits : Array Nat
  names : List Nat
  deriving BEq

/-- Pushes until the array equals `target`: compared at every step. -/
def pushUntil (arr target : Array Nat) : Nat → Nat
  | 0 => arr.size
  | k + 1 => if arr == target then arr.size else pushUntil (arr.push arr.size) target k

/-- `k` steps pushing onto both fields, in a loop. -/
def tallyGo (t : Tally) : Nat → Tally
  | 0 => t
  | k + 1 => tallyGo { t with hits := t.hits.push k, names := t.names ++ [k * 2] } k

def noTally : Tally := { hits := #[], names := [] }

/-- Built in place on one branch only: after the join, nothing owns `a`. -/
def joinSet (b : Bool) (other : Array Nat) (k : Nat) : Array Nat :=
  let a := if b then pushN #[] k else other
  a.set! 0 7

/-- Sets a copy of `a`: its own array must be a tuple here. -/
def setCopy (a : Array Nat) (i : Nat) : Nat :=
  let b := a.set! 0 i
  b.foldl (· + ·) 0

/-- Pushes a value computed from the array it pushes onto (passed to a
function, not only read): no update in place in Python. -/
@[leanto_cost_lint "deliberate aliasing case: the old value is kept on purpose, to test that an update leaves it unchanged (this file's header)"]
def pushSelf (arr : Array Nat) : Nat → Array Nat
  | 0 => arr
  | k + 1 => pushSelf (arr.push (setCopy arr k)) k

/-- `arr` built in place on one way back to the loop's head only. -/
def mixGo (arr other : Array Nat) : Nat → Array Nat
  | 0 => arr
  | k + 1 => if k % 2 == 0 then mixGo other other k else mixGo (pushN #[] k) other k

/-- The cases of `runAlias` that compare or store arrays built in place. -/
def runCompared (w : String) (n : Nat) : String :=
  match w with
  | "eqArr" =>
    let a := pushN #[] n
    s!"{pushUntil #[] #[0, 1, 2] n} {pushUntil #[] #[0, 5] n} {a == pushN #[] n} {a == #[0]} {pushN a 1 == a}"
  | "eqTally" =>
    let a := tallyGo noTally n
    let b := tallyGo noTally n
    let c := tallyGo a 1
    s!"{a == b} {a == c} {c == tallyGo b 1} {a.hits == b.hits} {a.names == c.names} {a.hits}"
  | "inMap" =>
    let a := tallyGo noTally n
    let m : Std.HashMap String Tally := ({} : Std.HashMap String Tally).insert "a" a
    let a2 := tallyGo a 2
    let m2 := m.insert "b" a2
    s!"{((m2.get? "a").map (·.hits)).getD #[9]} {(m2.getD "b" a).names} {m.getD "a" a2 == a} {m2.getD "b" a == a2}"
  | "arrInList" =>
    let a := pushN #[] n
    let xs := [pushN #[] n, #[7]]
    let ts := [tallyGo noTally n]
    s!"{xs.contains a} {xs.contains (pushN #[1] n)} {ts.contains (tallyGo noTally n)} {xs}"
  | "joinSet" =>
    let o := #[1, 2]
    s!"{joinSet true o n} {joinSet false o n} {o}"
  | "pushSelf" =>
    let o := #[1, 2]
    s!"{pushSelf #[] n} {pushSelf o n} {o}"
  | "backEdge" =>
    let o := #[1, 2]
    s!"{(mixGo #[] o n).set! 0 7} {(mixGo #[3] o (n + 1)).set! 1 8} {o}"
  | _ => "unknown"

@[leanto, leanto_cost_lint "dispatches the deliberate aliasing cases above, replayed at small n"] def runAlias (w : String) (n : Nat) : String :=
  match w with
  -- maps
  | "after" =>
    let m := build n
    let m2 := m.insert "x" 7
    s!"{showMap m} {showMap m2} {m.contains "x"}"
  | "branches" =>
    let m := build n
    let a := m.insert "a" 1
    let b := (m.erase "0").insert "b" 2
    let c := m.insert "a" 3
    s!"{showMap m} {showMap a} {showMap b} {showMap c} {a.getD "a" 0}"
  | "inList" =>
    let m := build n
    let ms := [m, m.insert "1" 100, m]
    let m3 := (ms.headD {}).insert "0" 50
    s!"{(ms.map showMap)} {showMap m3}"
  | "closure" =>
    let m := build n
    let has := fun k => m.contains k
    let m2 := m.insert "new" 1
    s!"{has "new"} {m2.contains "new"} {showMap m}"
  | "snapshots" =>
    -- every third version kept, then all read at the end: old versions far
    -- behind the newest
    let (_, snaps) := (List.range (n * 3)).foldl (fun (m, snaps) i =>
      let m := if i % 4 == 3 then m.erase (toString (i - 2)) else m.insert (toString i) i
      (m, if i % 3 == 0 then m :: snaps else snaps)) (({} : M), ([] : List M))
    s!"{snaps.map showMap}"
  | "field" =>
    let h : Holder := { claims := build n, tags := {}, log := #[n] }
    let h2 := { h with claims := h.claims.insert "z" 1, tags := h.tags.insert "t", log := h.log.push 1 }
    let h3 := { h2 with claims := h2.claims.erase "0" }
    s!"{showMap h.claims} {h.tags.size} {h.log.size} {showMap h2.claims} {h2.tags.contains "t"} {showMap h3.claims}"
  | "nested" =>
    let inner := build n
    let outer : Std.HashMap String M := ({} : Std.HashMap String M).insert "i" inner
    let outer2 := outer.insert "i" ((outer.getD "i" {}).insert "deep" 9)
    s!"{showMap (outer.getD "i" {})} {(outer2.getD "i" {}).contains "deep"} {showMap inner}"
  | "set" =>
    let s : Std.HashSet Nat := (List.range n).foldl (fun s i => s.insert i) {}
    let s2 := s.insert 1000
    let s3 := s.erase 0
    s!"{s.size} {s.contains 1000} {s2.size} {s3.contains 0} {s.contains 0}"
  | "union" =>
    let a := build n
    let u := a.insertMany [("u", 5), ("1", 11)]
    let u2 := u.insert "v" 6
    let s : Std.HashSet String := ({} : Std.HashSet String).insertMany ["p", "q"]
    let s2 := s.insertMany ["r"]
    s!"{showMap a} {showMap u} {u2.contains "v"} {u.contains "v"} {s.size} {s2.size}"
  -- arrays and lists (the in-place updates of Leanto/InPlace.lean)
  | "foldInit" =>
    let base := #[100, 200]
    let a := (List.range n).foldl (fun acc i => acc.push i) base
    s!"{base} {a.size}"
  | "foldOther" =>
    let other := #[9, 9]
    let a := (List.range n).foldl (fun acc i => if i == 2 then other else acc.push i) #[]
    let b := a.push 5
    s!"{other} {a} {b}"
  | "foldReads" =>
    let a := (List.range n).foldl (fun acc i => acc.push (acc.size * 10 + i)) #[]
    s!"{a}"
  | "loopParam" =>
    let base := #[1]
    let r := pushN base n
    let r2 := pushN r 2
    s!"{base} {r} {r2}"
  | "loopSet" =>
    let a := #[0, 1, 2, 3]
    let b := setAll a n 0
    s!"{a} {b}"
  | "listAppend" =>
    let base := [7]
    let l := (List.range n).foldl (fun acc i => acc ++ [i]) base
    let l2 := appendEach base (List.range n)
    s!"{base} {l} {l2}"
  -- lists built by `::`, strings built by `push` and `++`
  | "consShared" =>
    let t := [100, 200]
    let a := consN t n
    let b := consN t (n + 1)
    let c := consN a 2
    s!"{t} {a} {b} {c}"
  | "consFold" =>
    let base := [7, 8]
    let a := (List.range n).foldl (fun acc i => i :: acc) base
    let b := (List.range n).foldl (fun acc i => if i == 1 then [] else i :: acc) base
    let r := a.reverse
    s!"{base} {a} {b} {r} {a.length} {r.reverse}"
  | "consReads" =>
    s!"{consLen [] n} {consLen [5] n} {consHead [1] n}"
  | "consBoth" =>
    let (a, b) := consBoth [9] n
    s!"{a} {b}"
  | "consClosure" =>
    let fs := (List.range n).foldl (fun acc i => (fun (x : Nat) => x + i) :: acc) []
    let held := (List.range n).foldl (fun acc i =>
      let f := fun (_ : Nat) => acc.length
      (f 0 + i) :: acc) []
    s!"{fs.map (· 1)} {held}"
  | "double" =>
    let xs := List.range n
    let ys := incr xs
    let zs := incr ys
    s!"{xs} {ys} {zs}"
  | "strShared" =>
    let s := "ab"
    let a := pushS s n
    let b := pushS s (n + 2)
    let c := pushS a 1
    s!"{s} {a} {b} {c}"
  | "strReads" =>
    let (p, q) := pushBoth "y" n
    s!"{pushLen "x" n} {p} {q}"
  | "strFold" =>
    let s := (List.range n).foldl (fun s i => if i == 3 then "" else s ++ toString i) "<"
    let t := (List.range n).foldl (fun acc i => acc.push (Char.ofNat (65 + i))) "z"
    let base := "q"
    let u := (List.range n).foldl (fun s _ => s ++ base) base
    s!"{s}|{t}|{u}|{base}"
  | "strClosure" =>
    let fs := (List.range n).foldl (fun s i => s ++ toString i) ""
    let g := fun (k : Nat) => fs ++ toString k
    let h := (List.range n).foldl (fun s i =>
      let f := fun (_ : Nat) => s.length
      s ++ toString (f 0 + i)) ""
    s!"{g 1} {g 2} {fs} {h}"
  -- arrays in structure fields
  | "fieldKeep" =>
    let s0 := runSt initSt n
    let s1 := stepSt s0 7
    let s2 := stepSt s1 8
    s!"{showSt s0} {showSt s1} {showSt s2}"
  | "fieldTwice" =>
    let s0 := runSt initSt n
    let a := stepSt s0 1
    let b := stepSt s0 2
    s!"{showSt s0} {showSt a} {showSt b}"
  | "fieldLoop" =>
    let base := runSt initSt 2
    let r := runSt base n
    let r2 := runSt base 1
    s!"{showSt base} {showSt r} {showSt r2}"
  | "fieldFold" =>
    let base := runSt initSt 1
    let r := (List.range n).foldl maybeStep base
    let r2 := (List.range n).foldl stepSt initSt
    s!"{showSt base} {showSt r} {showSt r2} {showSt initSt}"
  | "fieldAlias" =>
    let s0 := runSt initSt n
    let l := s0.log
    let s1 := stepSt s0 9
    s!"{l} {showSt s1}"
  | "fieldClosure" =>
    let s0 := runSt initSt n
    let f := fun (k : Nat) => s0.log.size + k
    let s1 := runSt s0 3
    s!"{f 0} {showSt s1} {showSt s0}"
  | "fieldBoth" =>
    let (a, b) := stepBoth (runSt initSt n) 5
    let c := stepSt b 6
    s!"{showSt a} {showSt b} {showSt c}"
  | "fieldRead" =>
    let (t, k) := stepRead (runSt initSt n) 4
    s!"{showSt t} {k}"
  | "fieldNested" =>
    let b0 : Box := { st := runSt initSt n, tag := "t" }
    let b1 := (List.range n).foldl stepBox b0
    let b2 := stepBox b1 1
    s!"{showSt b0.st} {showSt b1.st} {showSt b2.st} {b2.tag}"
  | "fieldInList" =>
    let s0 := runSt initSt n
    let ss := [s0, stepSt s0 1]
    let s3 := stepSt (ss.headD initSt) 2
    s!"{ss.map showSt} {showSt s3}"
  | "fieldConst" =>
    let a := runSt initSt n
    let b := runSt initSt 1
    s!"{showSt a} {showSt b} {showSt initSt}"
  | "fieldHold" =>
    let h : Hold := { log := #[n], tags := ["t"], n := 0 }
    let a := holdRun h n
    let b := holdStep a 3
    let c := holdRun a 1
    s!"{h.log}{h.tags} {a.log}{a.tags} {b.log} {c.log}{c.tags}"
  -- an update whose other arguments hold the array
  | "selfAppend" =>
    let base := [1, 2]
    s!"{base} {selfAppend base n} {selfAppend [] n} {(selfAppend [3] n).length}"
  | "selfAppendField" =>
    let s := selfAppendField { initSt with items := [4, 5] } n
    s!"{showSt s}"
  | "pushClosure" =>
    let a := pushClosure #[] n
    s!"{a.toList.map (· ())}"
  | "pushHolder" =>
    let (a, hs) := pushHolder #[7] [] n
    s!"{a} {hs.map showSt}"
  | "pushInto" =>
    let (t, ss) := pushInto initSt n
    s!"{showSt t} {ss.map showSt}"
  | "pushElem" =>
    s!"{pushElem #[#[1]] n} {pushElem #[] n}"
  | "setClosure" =>
    let a := setClosure #[hundred] n
    s!"{a.toList.map (· ())}"
  | "pushReads" =>
    s!"{pushReads #[1] n}"
  | "strSelf" =>
    let (a, b) := (List.range n).foldl (fun (s, t) i => (s ++ s ++ toString i, t ++ s)) ("x", "")
    s!"{strSelf "ab" n} {a} {b}"
  | _ => runCompared w n

end Fixtures.Aliasing
