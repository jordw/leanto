import Leanto
/-! Types with fields of their own type, in all six languages. -/
namespace Small.Fixtures.RecursiveTypes

/-- Who may approve a payment. -/
inductive Rule where
  | role (name : String)
  | above (cents : Nat)
  | and (a b : Rule)
  | or (a b : Rule)
  | not (r : Rule)
  deriving DecidableEq

structure Who where
  role : String
  cents : Nat

@[leanto] def allows (w : Who) : Rule → Bool
  | .role n => w.role == n
  | .above c => c < w.cents
  | .and a b => allows w a && allows w b
  | .or a b => allows w a || allows w b
  | .not r => !allows w r

/-- Without a `not` of a `not`. -/
@[leanto] def simplify : Rule → Rule
  | .not (.not r) => simplify r
  | .not r => .not (simplify r)
  | .and a b => .and (simplify a) (simplify b)
  | .or a b => .or (simplify a) (simplify b)
  | r => r

@[leanto] def depth : Rule → Nat
  | .and a b | .or a b => max (depth a) (depth b) + 1
  | .not r => depth r + 1
  | _ => 1

@[leanto] def same (a b : Rule) : Bool := a == b

@[leanto] def text : Rule → String
  | .role n => n
  | .above c => ">" ++ toString c
  | .and a b => "(" ++ text a ++ " & " ++ text b ++ ")"
  | .or a b => "(" ++ text a ++ " | " ++ text b ++ ")"
  | .not r => "!" ++ text r

/-- In a structure, an option and a list. -/
structure Named where
  name : String
  rule : Rule
@[leanto] def first (w : Who) (rs : List Named) : Option Rule := (rs.find? fun r => allows w r.rule).map (·.rule)

/-- With lists beside it: the host has arrays there. -/
inductive Query where
  | tags (names : List String)
  | both (a b : Query)
@[leanto] def names : Query → List String
  | .tags ns => ns
  | .both a b => names a ++ names b
@[leanto] def swap : Query → Query
  | .both a b => .both (swap b) (swap a)
  | q => q

/-- With a parameter; and an insertion, which shares the parts that stay. -/
inductive Tree (α : Type) where
  | leaf
  | node (left : Tree α) (key : α) (right : Tree α)
def Tree.insert (k : Nat) : Tree Nat → Tree Nat
  | .leaf => .node .leaf k .leaf
  | .node l x r => if k < x then .node (insert k l) x r else if x < k then .node l x (insert k r) else .node l x r
@[leanto] def insert (k : Nat) (t : Tree Nat) : Tree Nat := t.insert k
@[leanto] def sum : Tree Nat → Nat
  | .leaf => 0
  | .node l x r => sum l + x + sum r

/-- A chain, which is gone through by a loop. -/
inductive Path where
  | done
  | step (name : String) (rest : Path)
@[leanto] def last (d : String) : Path → String
  | .done => d
  | .step n p => last n p

end Small.Fixtures.RecursiveTypes
