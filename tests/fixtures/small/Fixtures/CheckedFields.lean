import Leanto
/-! What is in a list or an array that a record or a union holds: types with lists, types that generated code makes too (it makes them in
loops, so that a check of each would take long), and types that only a host makes. -/
namespace Small.Fixtures.CheckedFields

/-- Has a list: a host has a form of its own of it. -/
structure Order where
  items : List Nat
  notes : Array String

inductive Action where
  | pay (parts : List Nat)
  | log (codes : Array Nat)
  | stop

@[leanto] def total (o : Order) : Nat := o.items.foldl (· + ·) 0 + o.notes.size
@[leanto] def size : Action → Nat
  | .pay parts => parts.foldl (· + ·) 0
  | .log codes => codes.foldl (· + ·) 0
  | .stop => 0
@[leanto] def paid (as : List Action) : Nat := (as.map size).foldl (· + ·) 0

/-- Generated code makes this one, in a loop. -/
structure Grid where
  cells : Array Nat
  at_ : Nat

@[leanto] def step (g : Grid) : Grid := { g with at_ := g.at_ + 1 }
@[leanto] def steps (g : Grid) : Nat → Grid
  | 0 => g
  | n + 1 => steps { g with at_ := g.at_ + 1 } n
@[leanto] def sum (g : Grid) : Nat := g.cells.foldl (· + ·) g.at_

inductive Event where
  | add (codes : Array Nat) (more : Array Nat)
  | rows (rows : Array (Array Nat))
  | none
  | grid (g : Grid)

@[leanto] def next : Event → Event
  | .add codes more => .add more codes
  | .rows rows => .add (rows.getD 0 #[]) #[]
  | .none => .none
  | .grid g => .grid (step g)
@[leanto] def weigh : Event → Nat
  | .add codes _ => codes.foldl (· + ·) 0
  | .rows rows => rows.size
  | .none => 0
  | .grid g => sum g
@[leanto] def weighAll (es : Array Event) : Nat := es.foldl (fun n e => n + weigh e) 0

/-- Holds what generated code makes; only a host makes this. -/
structure Board where
  grids : Array Grid
  best : Option (Array Nat)
  pair : Nat × Array Nat
  last : Option Grid

@[leanto] def score (b : Board) : Nat :=
  b.grids.foldl (fun n g => n + sum g) 0 + (match b.best with | some xs => xs.size | none => 0) + b.pair.1 + b.pair.2.size +
    (match b.last with | some g => sum g | none => 0)

/-- Written once: what its uses don't agree on, its constructor can't check. -/
structure Box (α : Type) where
  value : α
  many : Array α

@[leanto] def count (b : Box Nat) : Nat := b.value + b.many.foldl (· + ·) 0
@[leanto] def letters (b : Box String) : Nat := b.value.length + b.many.size

/-- With one use, whose element type only the functions know. -/
inductive Crate (α : Type) where
  | full (items : Array α) (label : String)
  | lists (rows : List α)
  | empty

@[leanto] def weighCrate : Crate Nat → Nat
  | .full items label => items.foldl (· + ·) label.length
  | .lists rows => rows.foldl (· + ·) 0
  | .empty => 0

/-- As `Crate`, and generated code makes it. -/
structure Tray (α : Type) where
  slots : Array α
  turn : Nat

@[leanto] def turn (t : Tray Nat) : Tray Nat := { t with turn := t.turn + t.slots.size }

/-- Made of itself, and made by generated code. -/
inductive Rope where
  | leaf (cells : Array Nat)
  | node (left right : Rope)

@[leanto] def flip : Rope → Rope
  | .leaf cells => .leaf cells
  | .node l r => .node (flip r) (flip l)
@[leanto] def weight : Rope → Nat
  | .leaf cells => cells.foldl (· + ·) 0
  | .node l r => weight l + weight r

end Small.Fixtures.CheckedFields
