import Leanto
/-! Type parameters: names that no language has as they are, and types that are used at one type that has null among its values and at one
that hasn't, with an option of the parameter in them. -/
namespace Small.Fixtures.TypeParameters

/-! ## Names -/

inductive Tree (ν : Type) | leaf | node (l : Tree ν) (key : ν) (r : Tree ν)
structure Both (κ ν : Type) where
  key : κ
  val : ν
structure Two (μ ν : Type) where
  one : μ
  two : ν
structure Same (α A : Type) where
  first : α
  second : A
structure Sub (α₁ α₂ : Type) where
  first : α₁
  second : α₂
@[leanto] def size : Tree Nat → Nat | .leaf => 0 | .node l _ r => size l + 1 + size r
@[leanto] def both (b : Both Nat String) : Nat := b.key + b.val.length
@[leanto] def two (t : Two Nat String) : Nat := t.one + t.two.length
@[leanto] def same (s : Same Nat String) : Nat := s.first + s.second.length
@[leanto] def sub (s : Sub Nat String) : Nat := s.first + s.second.length

/-! ## An option of the parameter -/

/-- Only the option has it. -/
structure Cell (α : Type) where
  v : Option α
@[leanto] def cell (c : Cell Nat) : Nat := match c.v with | none => 0 | some n => n + 1
@[leanto] def cellOpt (c : Cell (Option Nat)) : Nat := match c.v with | none => 0 | some none => 1 | some (some n) => n + 2
@[leanto] def cellMake (n : Nat) : Cell (Option Nat) := ⟨if n = 0 then none else if n = 1 then some none else some (some n)⟩

/-- The parameter itself too, and one that is only itself. -/
structure Limit (α β : Type) where
  least : α
  most : Option α
  name : β
@[leanto] def limit (l : Limit Nat String) : Nat := l.least + l.most.getD 7 + l.name.length
@[leanto] def limitOpt (l : Limit (Option Nat) Nat) : Nat := l.least.getD 5 + (match l.most with | none => 0 | some none => 1 | some (some n) => n + 2) + l.name
@[leanto] def limitMake (n : Nat) : Limit (Option Nat) Nat := ⟨some n, if n = 0 then none else some none, n⟩

/-- By way of other types, in an array and in a pair, and made of itself. -/
structure Outer (α : Type) where
  cell : Cell α
  limits : Array (Limit α α)
  pair : Option α × Nat
inductive Chain (α : Type) | done | more (p : Option α) (rest : Chain α)
@[leanto] def outer (o : Outer Nat) : Nat := cell o.cell + o.limits.size + o.pair.1.getD 3 + o.pair.2
@[leanto] def outerOpt (o : Outer (Option Nat)) : Nat := cellOpt o.cell + o.limits.size + (o.pair.1.getD (some 4)).getD 3 + o.pair.2
@[leanto] def outerMake (n : Nat) : Outer (Option Nat) := ⟨cellMake n, #[⟨none, some none, some n⟩], (some none, n)⟩
@[leanto] def chain : Chain Nat → Nat | .done => 0 | .more p r => p.getD 1 + chain r
@[leanto] def chainOpt : Chain (Option Nat) → Nat | .done => 0 | .more none r => 1 + chainOpt r | .more (some none) r => 2 + chainOpt r | .more (some (some n)) r => n + 3 + chainOpt r

/-- An option of what an option holds. -/
structure Deep (α : Type) where
  v : Option (Option α)
@[leanto] def deep (d : Deep Nat) : Nat := match d.v with | none => 0 | some none => 1 | some (some n) => n + 2
@[leanto] def deepOpt (d : Deep (Option Nat)) : Nat := match d.v with | none => 0 | some none => 1 | some (some none) => 2 | some (some (some n)) => n + 3

/-- At a list, which the host has as an array. -/
structure Page (α : Type) where
  first : α
  next : Option α
@[leanto] def page (p : Page Nat) : Nat := p.first + p.next.getD 1
@[leanto] def pageList (p : Page (List Nat)) : Nat := p.first.length + match p.next with | none => 0 | some l => l.length + 10
@[leanto] def pageMake (n : Nat) : Page (List Nat) := ⟨[n], if n = 0 then none else some [n, n]⟩

/-! ## Records with a parameter, in arrays -/

structure Box (α : Type) where
  v : α
inductive Either (α : Type) | left (a : α) | right (n : Nat) (more : Option α)
@[leanto] def sum (xs : Array (Box Nat)) : Nat := xs.foldl (fun s b => s + b.v) 0
@[leanto] def join (xs : Array (Box String)) : String := xs.foldl (fun s b => s ++ b.v) ""
@[leanto] def pairs (xs : Array (Box Nat × Nat)) : Nat := xs.foldl (fun s b => s + b.1.v * b.2) 0
@[leanto] def lefts (xs : Array (Either Nat)) : Nat := xs.foldl (fun s b => match b with | .left a => s + a | .right n m => s + n + m.getD 1) 0
@[leanto] def leftTexts (xs : Array (Either String)) : Nat := xs.foldl (fun s b => match b with | .left a => s + a.length | .right n _ => s + n) 0
@[leanto] def inLists (xs : List (Box Nat)) : Nat := xs.foldl (fun s b => s + b.v) 0

def nums (ns : List Nat) : String := ",".intercalate (ns.map toString)
@[leanto] def report (n : Nat) : String :=
  let t : Tree Nat := .node (.node .leaf 1 .leaf) n .leaf
  nums [size t, both ⟨n, "ab"⟩, two ⟨n, "abc"⟩, same ⟨n, "a"⟩, sub ⟨n, ""⟩] ++ ";" ++
  nums [cell ⟨none⟩, cell ⟨some n⟩, cellOpt ⟨some (some n)⟩, cellOpt (cellMake 0), cellOpt (cellMake 1), cellOpt (cellMake n)] ++ ";" ++
  nums [limit ⟨n, none, "x"⟩, limit ⟨n, some 2, "x"⟩, limitOpt (limitMake 0), limitOpt (limitMake n), limitOpt ⟨none, some (some n), 1⟩] ++ ";" ++
  nums [outer ⟨⟨some n⟩, #[], (none, 1)⟩, outerOpt (outerMake 0), outerOpt (outerMake n), outerOpt ⟨⟨none⟩, #[], (some (some n), 2)⟩] ++ ";" ++
  nums [chain (.more none (.more (some n) .done)), chainOpt (.more none (.more (some none) (.more (some (some n)) .done)))] ++ ";" ++
  nums [deep ⟨some none⟩, deep ⟨some (some n)⟩, deepOpt ⟨some (some none)⟩, deepOpt ⟨some (some (some n))⟩, deepOpt ⟨some none⟩] ++ ";" ++
  nums [page ⟨n, none⟩, page ⟨n, some 4⟩, pageList (pageMake 0), pageList (pageMake n), pageList ⟨[], some []⟩] ++ ";" ++
  nums [sum #[⟨n⟩, ⟨2⟩], (join #[⟨"a"⟩, ⟨"bc"⟩]).length, pairs #[(⟨n⟩, 3)], lefts #[.left n, .right 2 none, .right 3 (some n)], leftTexts #[.left "ab", .right n (some "c")], inLists [⟨n⟩]]

end Small.Fixtures.TypeParameters
