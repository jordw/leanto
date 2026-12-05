import Std.Data.HashMap

/-! `UIntN` literals where the printer must take the type from the context:
the elements of a list or array literal, a map's key and value, a generic
function's argument, a structure literal's list field, a list mapped by a
closure (Rust audit R4: these printed as `Nat::from(n)`). Replayed as
`lits.*` (tests/vectors/Cases.lean). -/

namespace Fixtures.Literals
open Std

def inList : List UInt8 := [1, 2, 255]
def inArray : Array UInt32 := #[1, 2, 4000000000]
def mapKey (m : HashMap UInt8 Nat) : HashMap UInt8 Nat := m.insert 5 1
def mapVal (m : HashMap Nat UInt8) : HashMap Nat UInt8 := m.insert 5 1
def mapGet (m : HashMap UInt8 Nat) : Nat := m.getD 5 0

structure Bytes where
  tag : UInt8
  body : List UInt8

def mkBytes : Bytes := { tag := 1, body := [2, 3] }
def twice {α : Type} (x : α) : List α := [x, x]
def twiceAt : List UInt8 := twice 3
def bumped : List UInt8 := [1, 2, 255].map (· + 1)
def cons16 (xs : List UInt16) : List UInt16 := 65535 :: xs

def runLits (w : String) (k : Nat) : String :=
  let u : UInt8 := UInt8.ofNat k
  match w with
  | "list" => toString ((inList.map (· + u)).map (·.toNat))
  | "array" => toString ((inArray.push (UInt32.ofNat k)).toList.map (·.toNat))
  | "map" =>
    let a := mapKey ((∅ : HashMap UInt8 Nat).insert u k)
    let b := mapVal ((∅ : HashMap Nat UInt8).insert k u)
    s!"{mapGet a} {a.size} {(b.getD 5 0).toNat} {b.size}"
  | "struct" => let b := mkBytes; s!"{b.tag.toNat + k} {b.body.map (·.toNat)}"
  | "generic" => toString ((twiceAt ++ twice u).map (·.toNat))
  | "map2" => toString (bumped.map (·.toNat + k))
  | "cons" => toString ((cons16 [UInt16.ofNat k]).map (· + 1) |>.map (·.toNat))
  | _ => "bad which"

end Fixtures.Literals
