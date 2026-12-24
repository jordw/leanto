import Leanto
/-! Types with fields of their own type, as people write them: what the first of them (RecursiveTypes.lean) happened not to have. -/
namespace Small.Fixtures.RecursiveShapes

/-- A search tree: a loop that goes down one field or the other. -/
inductive Tree where
  | leaf
  | node (left : Tree) (key : Nat) (right : Tree)
  deriving DecidableEq

@[leanto] def has (k : Nat) : Tree → Bool
  | .leaf => false
  | .node l x r => if k < x then has k l else if x < k then has k r else true
/-- Three fields, two of them of the type itself. -/
@[leanto] def same (a b : Tree) : Bool := a == b
/-- A list that is built on the way. -/
def keys : Tree → List Nat → List Nat
  | .leaf, acc => acc
  | .node l k r, acc => keys l (k :: keys r acc)
@[leanto] def sorted (t : Tree) : List Nat := keys t []
/-- A call inside of a condition whose result is still used. -/
@[leanto] def weigh : Tree → Nat
  | .leaf => 0
  | .node l k r => k + (if k < 3 then weigh l else weigh r)
/-- A deep value that a loop makes: nothing that a caller passes says how deep. -/
def grow : Nat → Tree → Tree
  | 0, t => t
  | n + 1, t => grow n (.node t n .leaf)
@[leanto] def grown (n : Nat) : Bool := grow n .leaf == .leaf

/-- A list beside it, of the function's own. -/
inductive Rule where
  | role (name : String)
  | and (a b : Rule)
  | not (r : Rule)
@[leanto] def allows (roles : List String) : Rule → Bool
  | .role n => roles.contains n
  | .and a b => allows roles a && allows roles b
  | .not r => !allows roles r

/-- Patterns inside of patterns, whose arms go on with different fields. -/
inductive Exp where
  | lit (n : Nat)
  | add (l r : Exp)
@[leanto] def fold : Exp → Nat
  | .add (.add (.lit a) (.lit b)) (.add c _) => a + b + fold c
  | .add l (.lit 3) => fold l
  | .add _ r => fold r + 1
  | .lit n => n

/-- Helpers with the names of the variables that a file's checks could have. -/
def v (xs : List String) : Nat := xs.length
def i (r : Rule) : Bool := match r with | .not _ => true | _ => false
@[leanto] def named (xs : List String) (r : Rule) : Nat := if i r then v xs else 0

end Small.Fixtures.RecursiveShapes
