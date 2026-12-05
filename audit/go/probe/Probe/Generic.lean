import Leanto
import Std.Data.HashMap
/-! Generic code shapes for the Go printer's inference (see Typing.lean). -/
namespace Probe.Generic
open Std

def sl (xs : List Nat) : String := "[" ++ ",".intercalate (xs.map toString) ++ "]"

@[leanto] inductive Opt2 (α : Type) where
  | nothing
  | just (v : α)

-- generic, non-recursive, over a generic inductive
def Opt2.isJust {α : Type} : Opt2 α → Bool
  | .nothing => false
  | .just _ => true
def Opt2.getD {α : Type} (o : Opt2 α) (d : α) : α := match o with | .nothing => d | .just v => v
@[leanto] def useOpt2 (n : Nat) : String :=
  let o : Opt2 Nat := if n % 2 == 0 then .just n else .nothing
  s!"{o.isJust} {o.getD 7}"

@[leanto] structure Handler (α : Type) where
  run : α → Nat
  name : String
def runAll {α : Type} (hs : List (Handler α)) (x : α) : Nat := hs.foldl (fun acc h => acc + h.run x) 0
@[leanto] def useHandlers (n : Nat) : Nat := runAll [⟨(· + 1), "a"⟩, ⟨(· * 2), "b"⟩] n

def mkEmpty {α : Type} : Array α := #[]
@[leanto] def useMkEmpty (n : Nat) : Nat := let x : Array Nat := mkEmpty; (x.push n).size + (mkEmpty : Array String).size

def tryGet {α : Type} (xs : List α) (i : Nat) : Except String α :=
  match xs[i]? with
  | some v => .ok v
  | none => .error s!"no {i}"
@[leanto] def useTryGet (n : Nat) : String :=
  match tryGet [10, 20] n with
  | .ok v => s!"ok {v}"
  | .error e => e

def countBy {α : Type} (f : α → Nat) (xs : List α) : HashMap Nat Nat :=
  xs.foldl (fun m x => m.insert (f x) (m.getD (f x) 0 + 1)) {}
@[leanto] def useCountBy (n : Nat) : Nat := (countBy (· % 3) (List.range n)).getD 1 0

@[leanto] structure Wrap (α : Type) where
  o : Opt2 α
  xs : List α
def Wrap.size {α : Type} (w : Wrap α) : Nat := (if w.o.isJust then 1 else 0) + w.xs.length
@[leanto] def useWrap (n : Nat) : Nat := (Wrap.mk (Opt2.just n) [n, n]).size

class HasArea (α : Type) where
  area : α → Nat
@[leanto] structure Sq where
  s : Nat
instance : HasArea Sq := ⟨fun q => q.s * q.s⟩
def totalArea {α : Type} [HasArea α] (xs : List α) : Nat := xs.foldl (fun acc x => acc + HasArea.area x) 0
@[leanto] def useArea (n : Nat) : Nat := totalArea [Sq.mk n, Sq.mk 2]

@[leanto] structure Ver where
  major : Nat
  minor : Nat
  deriving Ord, BEq
@[leanto] def sortVers (n : Nat) : String :=
  let vs := [Ver.mk (n % 3) 1, Ver.mk 1 (n % 4), Ver.mk 0 9]
  let s := vs.mergeSort (fun a b => compare a b != .gt)
  " ".intercalate (s.map fun v => s!"{v.major}.{v.minor}")

def optTree {α : Type} (o : Option (Opt2 α)) : Nat := match o with | none => 0 | some t => if t.isJust then 2 else 1
@[leanto] def useOptTree (n : Nat) : Nat := optTree (if n == 0 then none else some (if n == 1 then .nothing else .just n))

def pairUp {α β : Type} (a : α) (b : β) : α × Opt2 β := (a, .just b)
@[leanto] def usePair (n : Nat) : String := let (a, b) := pairUp n "x"; s!"{a} {b.getD "-"}"

def mapOpt2 {α β : Type} (f : α → β) : Opt2 α → Opt2 β
  | .nothing => .nothing
  | .just v => .just (f v)
@[leanto] def useMapOpt2 (n : Nat) : String := (mapOpt2 toString (Opt2.just n)).getD "-"

@[leanto] def line (i : Nat) : String :=
  s!"{useOpt2 i} {useHandlers i} {useMkEmpty i} {useTryGet (i % 3)} {useCountBy i} {useWrap i} {useArea i} {sortVers i} {useOptTree (i % 3)} {usePair i} {useMapOpt2 i}"

#eval show IO Unit from do
  IO.FS.writeFile "expected/generic.txt" (String.intercalate "\n" ((List.range 20).map line) ++ "\n")
end Probe.Generic
