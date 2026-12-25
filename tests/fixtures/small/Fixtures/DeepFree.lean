import Leanto
/-! A type for each way of being made of itself, for freeing values that are very deep: DeepFreeCheck/host.rs builds them in Rust.
The loops here build deep values in generated code; `report`, for report-run.sh, is what structure updates give. -/
open Leanto
namespace Small.Fixtures.DeepFree

/-- In fields of its own. -/
inductive Rule where
  | leaf (n : Nat)
  | not (r : Rule)
  | and (a b : Rule)

/-- Through an option and a pair. -/
inductive Step where
  | stop
  | go (next : Option (Nat × Step))

/-- Through a list. -/
inductive Thread where
  | mk (replies : List Thread)

/-- Through a map. -/
inductive Folder where
  | file (size : Nat)
  | dir (entries : Map String Folder)

mutual
/-- Made of each other, through an array and `Except` too. -/
inductive Expr where
  | lit (n : Nat)
  | block (s : Stmt)
inductive Stmt where
  | done
  | add (e : Expr) (rest : Stmt)
  | all (es : List Expr)
  | each (xs : Array Stmt)
  | tried (r : Except String Expr)
end

/-- Every constructor holds an `α`, so Rust has no value to write down: a leaf stands in while one is freed. -/
inductive Chain (α : Type) where
  | last (x : α)
  | link (x : α) (next : Chain α)
  | fork (x : α) (a b : Chain α)

/-- With a parameter, through a list. -/
inductive Rose (α : Type) where
  | node (value : α) (kids : List (Rose α))

mutual
/-- With a parameter, made of each other, with nothing to leave behind: no `Even` has to have a leaf that is one. Freeing these
still nests, and gen says so. -/
inductive Odd (α : Type) where
  | one (x : α)
  | down (x : α) (e : Even α)
inductive Even (α : Type) where
  | up (x : α) (o : Odd α)
  | both (x : α) (a b : Even α)
end

mutual
/-- Made of each other, with no constructor of `Ask` or `Tell` that has none of them inside: what is left in the place of a part has
parts itself, whose places are filled again. -/
inductive Ask where
  | tell (t : Tell)
  | last (e : End)
inductive Tell where
  | ask (a : Ask)
  | last (e : End)
inductive End where
  | done
  | more (a : Ask)
end

/-- A structure that is made of itself: its updates copy each field, as one with `impl Drop` can't be moved out of. -/
structure Account where
  name : String
  limit : Nat
  cents : Nat
  parent : Option Account

@[leanto] def isLeaf (r : Rule) : Bool := match r with | .leaf _ => true | _ => false
@[leanto] def stops (s : Step) : Bool := match s with | .stop => true | .go _ => false
@[leanto] def replied (t : Thread) : Bool := match t with | .mk [] => false | _ => true
@[leanto] def isFile (f : Folder) : Bool := match f with | .file _ => true | .dir _ => false
@[leanto] def isLit (e : Expr) : Bool := match e with | .lit _ => true | _ => false
@[leanto] def isDone (s : Stmt) : Bool := match s with | .done => true | _ => false
@[leanto] def isLast (c : Chain String) : Bool := match c with | .last _ => true | _ => false
@[leanto] def alone (r : Rose Nat) : Bool := match r with | .node _ [] => true | _ => false
@[leanto] def tells (a : Ask) : Bool := match a with | .tell _ => true | .last _ => false
@[leanto] def asks (t : Tell) : Bool := match t with | .ask _ => true | .last _ => false
@[leanto] def isOne (o : Odd Nat) : Bool := match o with | .one _ => true | _ => false

def nots : Nat → Rule → Rule
  | 0, r => r
  | n + 1, r => nots n (.not r)
def steps : Nat → Step → Step
  | 0, s => s
  | n + 1, s => steps n (.go (some (n, s)))
def threads : Nat → Thread → Thread
  | 0, t => t
  | n + 1, t => threads n (.mk [t])
def folders : Nat → Folder → Folder
  | 0, f => f
  | n + 1, f => folders n (.dir (Map.empty.insert "a" f))
def blocks : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => blocks n (.block (.add e .done))
/-- A deep value that the host is given, and frees. -/
@[leanto] def negations (n : Nat) : Rule := nots n (.leaf 0)
@[leanto] def stepping (n : Nat) : Step := steps n .stop
@[leanto] def blocked (n : Nat) : Expr := blocks n (.lit 0)
/-- Deep values that generated code makes and frees itself. -/
@[leanto] def threaded (n : Nat) : Bool := match threads n (.mk []) with | .mk [] => true | _ => false
@[leanto] def foldered (n : Nat) : Bool := match folders n (.file 0) with | .file _ => true | _ => false

/-- A loop builds a deep value of a type that gets no `impl Drop`: gen says that freeing it nests. -/
def odds : Nat → Odd Nat → Odd Nat
  | 0, o => o
  | n + 1, o => odds n (.down n (.up n o))
@[leanto] def oddly (n : Nat) : Bool := match odds n (.one 0) with | .one _ => true | _ => false

def Account.rename (a : Account) (s : String) : Account := { a with name := s }
def Account.raise (a : Account) : Account := match a.parent with
  | none => { a with limit := a.limit + 1 }
  | some p => { p with limit := p.limit + a.limit }
def Account.under (a : Account) : Account := { a with parent := some a }
def Account.shown : Account → String
  | ⟨n, l, c, none⟩ => n ++ " " ++ toString l ++ " " ++ toString c
  | ⟨n, l, c, some p⟩ => n ++ " " ++ toString l ++ " " ++ toString c ++ " < " ++ p.shown
@[leanto] def report (n : Nat) : String :=
  let a : Account := { name := "a", limit := n, cents := 1, parent := none }
  let b := ((a.under).rename "b").under
  "; ".intercalate [(a.rename "c").shown, b.shown, b.raise.shown, a.raise.shown, (b.raise.rename "d").shown]

end Small.Fixtures.DeepFree
