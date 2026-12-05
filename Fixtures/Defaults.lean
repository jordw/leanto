import Std.Data.HashMap

/-! `Option.getD` with an empty collection as the default (Rust audit R12:
`o.unwrap_or(List::new())` failed clippy's `unwrap_or_default` under
`-D warnings`, which bin/test runs on the generated crate). Replayed as
`defaults.*` (tests/vectors/Cases.lean). -/

namespace Fixtures.Defaults
open Std

def listOr (o : Option (List Nat)) : List Nat := o.getD []
def strOr (o : Option String) : String := o.getD ""
def mapOr (o : Option (HashMap String Nat)) : HashMap String Nat := o.getD {}
def matchOr (o : Option (List Nat)) : List Nat := match o with
  | some l => l
  | none => []

def runDefaults (w : String) (n : Nat) : String :=
  let o : Option Nat := if n == 0 then none else some n
  match w with
  | "list" => toString (listOr (o.map (List.range ·)) ++ matchOr (o.map ([·])))
  | "str" => strOr (o.map toString) ++ "|"
  | "map" => toString ((mapOr (o.map fun k => (∅ : HashMap String Nat).insert "k" k)).getD "k" 0)
  | _ => "bad which"

end Fixtures.Defaults
