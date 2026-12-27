import Leanto
/-! A type made of itself, with a type parameter that is used at two types: its constructors can't tell which is meant, so a function
looks at what the first value has where the parameter is (tests/fixtures/small/Fixtures/RecursiveTwoTypes-check.sh). -/
namespace Small.Fixtures.RecursiveTwoTypes

inductive Tree (α : Type) | leaf | node (l : Tree α) (key : α) (r : Tree α)
/-- One that holds trees, and is not made of itself. -/
structure Wood (α : Type) where
  name : String
  tree : Tree α
  rings : Array Nat
/-- One with more of it in an array. -/
inductive Rose (α : Type) | mk (key : α) (more : Array (Rose α))
/-- One that has arrays of what its parameter is too: no function goes through them, which each would do again. -/
inductive Page (α : Type) | last | sheet (left : Page α) (key : α) (more : Array α) (sizes : Array Nat)
/-- One that is used with a list too, so that the host has an array in its place. -/
inductive Path (α : Type) | here | step (key : α) (rest : Path α)

@[leanto] def sumTree : Tree Nat → Nat
  | .leaf => 0
  | .node l k r => sumTree l + k + sumTree r
@[leanto] def joinTree : Tree String → String
  | .leaf => ""
  | .node l k r => joinTree l ++ k ++ joinTree r
@[leanto] def sumAll (ts : Array (Tree Nat)) : Nat := ts.foldl (fun n t => n + sumTree t) 0
@[leanto] def sumWood (w : Wood Nat) : Nat := sumTree w.tree
@[leanto] def joinWood (w : Wood String) : String := w.name ++ joinTree w.tree

/-- One ring, of any number of them: the array was checked where the value was made. -/
@[leanto] def ring (w : Wood Nat) (i : Nat) : Nat := w.rings[i]?.getD 0
@[leanto] def lastRing (w : Wood String) (i : Nat) : Nat := w.rings[i]?.getD 0
@[leanto] def moreNumber (p : Page Nat) (i : Nat) : Nat := match p with | .last => 0 | .sheet _ _ m s => m[i]?.getD 0 + s[i]?.getD 0
@[leanto] def moreText (p : Page String) (i : Nat) : String := match p with | .last => "" | .sheet _ k m _ => k ++ m[i]?.getD ""
/-- A tree of what has arrays in it. -/
@[leanto] def rootRing : Tree (Wood Nat) → Nat → Nat | .leaf, _ => 0 | .node _ w _, i => w.rings[i]?.getD 0
/-- Constructors whose fields have the same names, or none, which is the same: one of a name can be looked at, and the other can't. -/
inductive Expr (α : Type) | lit : α → Expr α | add : Expr α → Expr α → Expr α
inductive Bin (α : Type) | tip (v : Array Nat) | one (v : α) (rest : Bin α)
@[leanto] def exprNumber : Expr Nat → Nat | .lit a => a | .add _ _ => 0
@[leanto] def exprText : Expr String → String | .lit a => a | .add _ _ => ""
@[leanto] def binNumber (b : Bin Nat) (i : Nat) : Nat := match b with | .tip v => v[i]?.getD 0 | .one v _ => v
@[leanto] def binText : Bin String → String | .tip _ => "" | .one v _ => v
/-- What is in an array is checked for no more than it was: Java, which has nothing to ask of an option of a tree, doesn't go through it. -/
structure Shelf where
  slots : Array (Option (Tree Nat))
  size : Nat
@[leanto] def shelfSize (s : Shelf) : Nat := s.size
@[leanto] def rootNumber : Rose Nat → Nat | .mk k _ => k
@[leanto] def rootText : Rose String → String | .mk k _ => k
@[leanto] def firstNumber : Path Nat → Nat | .here => 0 | .step k _ => k
@[leanto] def firstText : Path String → String | .here => "" | .step k _ => k
@[leanto] def firstLength : Path (List Nat) → Nat | .here => 0 | .step k _ => k.length

end Small.Fixtures.RecursiveTwoTypes
