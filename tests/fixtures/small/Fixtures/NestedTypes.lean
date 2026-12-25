import Leanto
/-! Types that are made of themselves inside of a list, an option, an array or a pair, and types that are made of each other. -/
namespace Small.Fixtures.NestedTypes

/-- A comment and its replies. -/
inductive Comment where
  | mk (text : String) (score : Nat) (replies : List Comment)

mutual
def Comment.count : Comment → Nat
  | .mk _ _ rs => countAll rs + 1
def Comment.countAll : List Comment → Nat
  | [] => 0
  | r :: rs => r.count + countAll rs
end
@[leanto] def count (c : Comment) : Nat := c.count

/-- By the list's own functions. -/
def Comment.total : Comment → Nat
  | .mk _ n rs => (rs.map total).foldl (· + ·) n
@[leanto] def total (c : Comment) : Nat := c.total
def Comment.above (k : Nat) : Comment → Comment
  | .mk t n rs => .mk t n ((rs.filter fun r => match r with | .mk _ m _ => k ≤ m).map (above k))
@[leanto] def above (k : Nat) (c : Comment) : Comment := c.above k
@[leanto] def reply (c : Comment) (text : String) : Comment :=
  match c with | .mk t n rs => .mk t n (rs ++ [.mk text 0 []])

/-- A structure, with an option of itself and an array beside it. -/
structure Folder where
  name : String
  parent : Option Folder
  files : Array String
def Folder.path (f : Folder) : String := match f with
  | ⟨n, some p, _⟩ => p.path ++ "/" ++ n
  | ⟨n, none, _⟩ => n
@[leanto] def path (f : Folder) : String := f.path
@[leanto] def sub (f : Folder) (name : String) : Folder := { name, parent := some f, files := #[] }
@[leanto] def parentName (f : Folder) : String := match f.parent with | none => "" | some p => p.name

/-- In every way at once. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : Array Json)
  | obj (fields : List (String × Json))
def Json.get (k : String) : Json → Option Json
  | .obj fs => (fs.find? (·.1 == k)).map (·.2)
  | _ => none
@[leanto] def get (j : Json) (k : String) : Option Json := j.get k
mutual
def Json.nodes : Json → Nat
  | .arr xs => nodesOf xs.toList + 1
  | .obj fs => nodesIn fs + 1
  | _ => 1
termination_by j => sizeOf j
decreasing_by all_goals (try cases xs); simp_wf; try omega
def Json.nodesOf : List Json → Nat
  | [] => 0
  | x :: xs => x.nodes + nodesOf xs
termination_by xs => sizeOf xs
def Json.nodesIn : List (String × Json) → Nat
  | [] => 0
  | (_, x) :: xs => x.nodes + nodesIn xs
termination_by xs => sizeOf xs
end
@[leanto] def nodes (j : Json) : Nat := j.nodes

mutual
/-- Made of each other. -/
inductive Expr where
  | lit (n : Nat)
  | block (s : Stmt)
inductive Stmt where
  | done
  | add (e : Expr) (rest : Stmt)
  | all (es : List Expr)
end
mutual
def Expr.run : Expr → Nat
  | .lit n => n
  | .block s => s.run
def Stmt.run : Stmt → Nat
  | .done => 0
  | .add e s => e.run + s.run
  | .all es => es.length
end
@[leanto] def run (e : Expr) : Nat := e.run
@[leanto] def wrap (n : Nat) : Expr := .block (.add (.lit n) (.all [.lit 1, .block .done]))

/-- With a parameter. -/
inductive Rose (α : Type) where
  | node (value : α) (kids : List (Rose α))
def Rose.sum : Rose Nat → Nat
  | .node v ks => (ks.map sum).foldl (· + ·) v
@[leanto] def sum (r : Rose Nat) : Nat := r.sum
@[leanto] def first (r : Rose String) : String := match r with
  | .node v [] => v
  | .node v (.node w _ :: _) => v ++ w

/-- With a parameter, and lists of it, compared. -/
inductive Index (α : Type) where
  | leaf
  | node (left : Index α) (key : α) (more : List α) (right : Index α)
  deriving DecidableEq
def Index.add (k : Nat) : Index Nat → Index Nat
  | .leaf => .node .leaf k [] .leaf
  | .node l x more r =>
    if k < x then .node (l.add k) x more r else if x < k then .node l x more (r.add k) else .node l x (k :: more) r
@[leanto] def indexOf (xs : List Nat) : Index Nat := xs.foldl (fun t k => t.add k) .leaf
@[leanto] def same (a b : Index Nat) : Bool := a == b

end Small.Fixtures.NestedTypes
