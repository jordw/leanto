import Leanto
import Std.Data.HashMap
import Std.Data.HashSet
open Std
namespace Probe.Json

@[leanto] inductive Kind | small | big
  deriving BEq, Hashable, Repr

@[leanto] structure Item where
  name : String
  qty : Nat
  delta : Int
  kind : Kind
  tag : String
  c : Char
  b : UInt8
  w : UInt64
  deriving BEq, Hashable, Repr

@[leanto] inductive Ev
  | add (it : Item) (tag : Nat)
  | remove (name : String)
  | batch (evs : List Ev)
  | nop
  deriving Repr

@[leanto] structure Doc where
  items : List Item
  byName : HashMap String Nat
  tags : HashSet String
  maybe : Option (Option Nat)
  res : Except String (Option Nat)
  pair : Nat × String
  unit : Option Unit
  evs : Array Ev

@[leanto] def docItems (d : Doc) : Nat := d.items.length
@[leanto] def evCount : Ev → Nat
  | .batch evs => 1 + (evs.attach.map fun ⟨e, _⟩ => evCount e).sum
  | _ => 1
@[leanto] def evDepth (n : Nat) : Ev := match n with
  | 0 => .nop
  | n + 1 => .batch [evDepth n]
@[leanto] def mkItem (s : String) (n : Nat) : Item := ⟨s, n, -(n : Int), .big, s, 'é', 255, 2^64 - 1⟩
@[leanto] def mkDoc (ks : List String) : Doc :=
  { items := ks.map (mkItem · 1), byName := HashMap.ofList (ks.map (·, 1)), tags := HashSet.ofList ks,
    maybe := some none, res := .ok none, pair := (1, "x"), unit := some (), evs := #[.nop, .remove "a", .add (mkItem "z" 2) 7] }

end Probe.Json
