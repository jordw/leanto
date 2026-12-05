import Leanto
import Std.Data.HashMap
import Std.Data.HashSet

/-! Hash tables that only live in a local (built from `∅`, `{}` or
`emptyWithCapacity`, never in a signature), keyed by types whose `BEq` is
equality by value: derived instances on structures, nested structures and
enums, `deriving DecidableEq`, `String`, `Nat`, pairs. leanto checks the keys
of every table operation (W1, audit/java/REPORT.md); these must still be
accepted and agree with Lean. `List` operations that take a `BEq`
(`contains`, `erase`, `lookup`, `idxOf`) keep using a hand-written one.
Replayed by `Fixtures.Cases.run` as `keys.*` (tests/vectors/Cases.lean): the
argument is a comma-separated list of words. -/

namespace Fixtures.MapKeys

open Std

structure Pt where
  x : Int
  y : Int
  deriving BEq, Hashable

inductive Kind | short | medium | long
  deriving BEq, Hashable

structure Tag where
  pt : Pt
  label : String
  kind : Kind
  deriving BEq, Hashable

structure Id2 where
  a : Nat
  b : String
  deriving DecidableEq, Hashable

/-- Equal when the lengths are: a hand-written `BEq`, only for lists. -/
structure ByLen where
  s : String

instance : BEq ByLen := ⟨fun a b => a.s.length == b.s.length⟩

def kindOf (w : String) : Kind :=
  if w.length < 3 then .short else if w.length < 6 then .medium else .long

def ptOf (w : String) : Pt := ⟨w.length, (w.toList.headD 'a').toNat - 100⟩

def showOpt : Option Nat → String
  | some n => toString n
  | none => "-"

def struct (ws : List String) : String :=
  let m := ws.foldl (fun (m : HashMap Pt Nat) w => m.insert (ptOf w) (m.getD (ptOf w) 0 + 1)) ∅
  let probes := ws.map fun w => m.getD ⟨w.length, (w.toList.headD 'a').toNat - 100⟩ 0
  let gone := (ws.take 1).foldl (fun m w => m.erase (ptOf w)) m
  s!"{m.size} {probes} {gone.size} {ws.map (gone.contains ∘ ptOf)} {(m.get? ⟨0, -3⟩).isSome}"

def nested (ws : List String) : String :=
  let tag (w : String) (i : Nat) : Tag :=
    ⟨ptOf w, w ++ "", if i % 2 == 0 then kindOf w else .long⟩
  let m : HashMap Tag Nat := ws.zipIdx.foldl (fun m (w, i) => m.insert (tag w i) i) (HashMap.emptyWithCapacity 4)
  let hits := ws.zipIdx.map fun (w, i) => showOpt m[tag w i]?
  let misses := ws.zipIdx.map fun (w, i) => m.contains (tag w (i + 1))
  s!"{m.size} {hits} {misses}"

def enum (ws : List String) : String :=
  let m := ws.foldl (fun (m : HashMap Kind Nat) w => m.insert (kindOf w) (m.getD (kindOf w) 0 + w.length)) {}
  s!"{m.size} {m.getD .short 0} {m.getD .medium 0} {m.getD .long 0} {(m.erase .long).contains .long}"

def decEq (ws : List String) : String :=
  let s := ws.foldl (fun (s : HashSet Id2) w => s.insert ⟨w.length, w⟩) ∅
  let s2 := (ws.take 2).foldl (fun s w => s.erase ⟨w.length, w⟩) s
  s!"{s.size} {s2.size} {ws.map fun w => s2.contains ⟨w.length, w⟩} {s.contains ⟨0, "zz"⟩}"

def pair (ws : List String) : String :=
  let m : HashMap (Int × String) Nat :=
    ws.zipIdx.foldl (fun m (w, i) => m.insert ((i : Int) - 2, w) w.length) (HashMap.emptyWithCapacity 2)
  let hits := ws.zipIdx.map fun (w, i) => m.getD ((i : Int) - 1 - 1, w ++ "") 99
  s!"{m.size} {hits} {m.contains (-2, "")} {(m.erase (-2, ws.headD "")).size}"

def strings (ws : List String) : String :=
  let m := ws.foldl (fun (m : HashMap String Nat) w => m.insert w (m.getD w 0 + 1)) ∅
  let lens := ws.foldl (fun (s : HashSet Nat) w => s.insert w.length) ∅
  s!"{m.size} {ws.map (m.getD · 0)} {lens.size} {(List.range 8).filter lens.contains}"

def loop (ws : List String) : Nat × Nat × Bool := Id.run do
  let mut m : HashMap Pt String := {}
  let mut seen : HashSet Kind := {}
  for w in ws do
    m := m.insert (ptOf w) w
    seen := seen.insert (kindOf w)
  return (m.size, seen.size, seen.contains .medium)

def lists (ws : List String) (x : String) : String :=
  let bs := ws.map ByLen.mk
  s!"{bs.contains ⟨x⟩} {(bs.erase ⟨x⟩).length} {showOpt ((bs.zip (List.range bs.length)).lookup ⟨x⟩)} {bs.idxOf ⟨x⟩}"

@[leanto] def runKeys (w arg : String) : String :=
  let ws := if arg.isEmpty then [] else arg.splitOn ","
  match w with
  | "struct" => struct ws
  | "nested" => nested ws
  | "enum" => enum ws
  | "decEq" => decEq ws
  | "pair" => pair ws
  | "strings" => strings ws
  | "loop" => toString (loop ws)
  | "lists" => lists ws "abc"
  | _ => "unknown"

end Fixtures.MapKeys
