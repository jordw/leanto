import Leanto
import Std.Data.HashMap
import Std.Data.HashSet
/-! Equality, ordering and hashing that is not structural: user `BEq`,
`Hashable`, `Ord`, `Inhabited` instances, and compound map keys. -/
namespace Probe.Eq
open Std

/-- Case-insensitive on ASCII: a hand-written `BEq` and a matching `Hashable`. -/
@[leanto] structure Key where
  name : String

def lower (s : String) : String := String.ofList (s.toList.map Char.toLower)

instance : BEq Key := ⟨fun a b => lower a.name == lower b.name⟩
instance : Hashable Key := ⟨fun k => hash (lower k.name)⟩

@[leanto] def keyEq (a b : Key) : Bool := a == b

@[leanto] def listHas (ks : List Key) (k : Key) : Bool := ks.contains k

/-- An `Inhabited` instance that is not the derived one. -/
@[leanto] structure Cfg where
  retries : Nat
  name : String

instance : Inhabited Cfg := ⟨{ retries := 3, name := "dflt" }⟩

@[leanto] def pick (cs : Array Cfg) (i : Nat) : String :=
  let c := cs[i]!
  s!"{c.name}/{c.retries}"

@[leanto] def headCfg (cs : List Cfg) : String := (cs.head!).name

/-- `Nat` with a non-default `Inhabited`. -/
@[leanto] def natBang (xs : Array Nat) (i : Nat) : Nat := xs[i]! + 1

@[leanto] def optBang (o : Option Nat) : Nat := o.get! + 1

@[leanto] def panicky (n : Nat) : Nat := if n > 5 then panic! "too big" else n

/-- Pair and structure keys in a map. -/
@[leanto] structure P where
  a : Nat
  b : String
  deriving BEq, Hashable

@[leanto] def pairKeys (xs : List (Nat × String)) : Nat :=
  (xs.foldl (fun (m : HashMap (Nat × String) Nat) k => m.insert k (k.1 + 1)) {}).size

@[leanto] def structKeys (xs : List P) (q : P) : Nat :=
  (xs.foldl (fun (m : HashMap P Nat) k => m.insert k k.a) {}).getD q 99

/-- A user `Ord`: reversed. Used by `max` and `compare`. -/
@[leanto] structure Rev where
  v : Nat
  deriving BEq

instance : Ord Rev := ⟨fun a b => compare b.v a.v⟩
instance : LT Rev := ltOfOrd
instance : LE Rev := leOfOrd
instance : Max Rev := maxOfLe
instance : DecidableRel (α := Rev) (· < ·) := fun a b => inferInstanceAs (Decidable (compare a b = .lt))

@[leanto] def revMax (a b : Rev) : Nat := (max a b).v
@[leanto] def revLt (a b : Rev) : Bool := decide (a < b)

@[leanto] def report : List String :=
  [toString (keyEq ⟨"Ab"⟩ ⟨"aB"⟩), toString (listHas [⟨"Q"⟩] ⟨"q"⟩),
   pick #[{ retries := 1, name := "a" }] 0, pick #[] 4, headCfg [],
   toString (natBang #[1] 5), toString (optBang none), toString (panicky 9),
   toString (pairKeys [(1, "a"), (1, "a"), (2, "a")]),
   toString (structKeys [⟨1, "a"⟩, ⟨2, "b"⟩] ⟨2, "b"⟩),
   toString (revMax ⟨1⟩ ⟨2⟩), toString (revLt ⟨1⟩ ⟨2⟩)]

end Probe.Eq
