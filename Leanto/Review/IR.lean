import Lean

/-!
# `leanto review`: the intermediate representation

A spec's elaborated proposition (`Lean.Expr`) is read into this small tree
(`Leanto.Review.Extract`), and the tree is written as English
(`Leanto.Review.Render`). Interpretation and formatting are separate: nothing
here knows any English.

Every constructor stands for one thing Lean's own elaborated term says. What
the extraction does not recognise is kept as `Term.lean` / `Form.lean`: the
Lean, pretty-printed, in place. Nothing is ever dropped from a statement:
a subterm is either read into a constructor with exactly its meaning, or
kept as Lean.
-/

namespace Leanto.Review

/-- A type, as a binder's domain or a cast's target. -/
inductive Ty where
  | nat | int | bool | string | char | prop | sort
  | list (t : Ty)
  | option (t : Ty)
  | prod (a b : Ty)
  /-- `Fin n`, with `n` as Lean text. -/
  | fin (n : String)
  /-- A named type (a structure, an inductive type or a type variable). -/
  | named (s : String)
  /-- A type kept as Lean. -/
  | lean (s : String)
  deriving Inhabited, BEq

/-- The terminology a `@[leanto_vocab]` annotation supplies for a function:
a display name and, per explicit parameter, a label and a unit. Validated
when the annotation is elaborated (`Leanto.Vocab`). -/
structure VocabEntry where
  /-- The function's display name (user-supplied). -/
  name : String
  /-- Per parameter name: its label and optional unit (user-supplied). -/
  params : Array (String × String × Option String)
  deriving Inhabited, BEq

/-- A function symbol: its name as shown, its Lean name, and the vocabulary
that applies to it, if any. -/
structure Fn where
  shown : String
  const : Lean.Name
  /-- The explicit parameters' names, in order (for labels). -/
  paramNames : Array String := #[]
  vocab : Option VocabEntry := none
  deriving Inhabited

/-- Arithmetic whose meaning on `Nat` or `Int` is stated in the English. -/
inductive Arith where
  | add | mul
  /-- `Int` subtraction. -/
  | intSub
  /-- `Nat` subtraction: truncated at 0. -/
  | natSub
  /-- `Nat` division: rounded down, and `x / 0 = 0`. -/
  | natDiv
  /-- `Nat` remainder: `x % 0 = x`. -/
  | natMod
  /-- Exponentiation of a `Nat` or `Int` by a `Nat`. -/
  | pow
  /-- `++` on two lists or two strings. -/
  | append
  /-- `a :: l`: `a` added at the front of the list `l`. -/
  | cons
  deriving BEq, Inhabited

inductive Term where
  | var (name : String)
  | natLit (n : Nat)
  | strLit (s : String)
  | charLit (c : Char)
  /-- `(a, b)`. -/
  | pair (a b : Term)
  | boolLit (b : Bool)
  | app (f : Fn) (args : Array Term)
  /-- `x.field`: a structure projection. -/
  | field (t : Term) (name : String)
  | arith (op : Arith) (a b : Term)
  | neg (t : Term)
  /-- A `Nat` read as an `Int` (a coercion). -/
  | natToInt (t : Term)
  /-- `Int.toNat`: negative values become 0. -/
  | intToNat (t : Term)
  | listLit (xs : Array Term)
  /-- A subterm kept as Lean. -/
  | lean (s : String)
  deriving Inhabited

inductive Cmp where
  | eq | ne | le | lt | ge | gt
  deriving BEq, Inhabited

/-- A quantifier's variable: the name shown and its type. -/
structure Binder where
  name : String
  ty : Ty
  deriving Inhabited

inductive Form where
  | tru | fls
  /-- `∀ x : T, body`; `scope` is the variables bound outside it. -/
  | all (b : Binder) (body : Form)
  /-- `∃ x : T, body`; `scope` is the variables an outer quantifier bound
  before it (what the witness may depend on). -/
  | ex (b : Binder) (scope : Array String) (body : Form)
  /-- `a → b`; the name, if the proof of `a` is mentioned in `b`. -/
  | imp (hyp : Option String) (a b : Form)
  | iff (a b : Form)
  | and (a b : Form)
  | or (a b : Form)
  | not (a : Form)
  | cmp (op : Cmp) (a b : Term)
  /-- A `Bool` term, stated to be `true` or `false` (`t = true`). -/
  | boolIs (t : Term) (val : Bool)
  /-- `x ∈ l`. -/
  | mem (x l : Term)
  /-- A predicate applied to arguments (a `Prop`-valued function). -/
  | pred (f : Fn) (args : Array Term)
  /-- A proposition kept as Lean. -/
  | lean (s : String)
  deriving Inhabited

/-- Rendering status of one spec. -/
inductive Rendering where
  /-- Every part of the proposition is read into the IR. -/
  | complete
  /-- Some parts are kept as Lean, in place. -/
  | partly
  /-- The statement's conclusion is kept as Lean. -/
  | unsupported
  deriving BEq, Inhabited

def Rendering.label : Rendering → String
  | .complete => "complete"
  | .partly => "partial"
  | .unsupported => "unsupported"

/-! ## What stayed Lean -/

partial def Term.fallbacks : Term → Array String
  | .lean s => #[s]
  | .app _ as | .listLit as => as.foldl (· ++ ·.fallbacks) #[]
  | .field t _ | .neg t | .natToInt t | .intToNat t => t.fallbacks
  | .arith _ a b | .pair a b => a.fallbacks ++ b.fallbacks
  | _ => #[]

partial def Form.fallbacks : Form → Array String
  | .lean s => #[s]
  | .all _ b | .ex _ _ b | .not b => b.fallbacks
  | .imp _ a b | .iff a b | .and a b | .or a b => a.fallbacks ++ b.fallbacks
  | .cmp _ a b | .mem a b => a.fallbacks ++ b.fallbacks
  | .boolIs t _ => t.fallbacks
  | .pred _ as => as.foldl (· ++ ·.fallbacks) #[]
  | .tru | .fls => #[]

/-- The statement without its leading quantifiers and hypotheses. -/
partial def Form.conclusion : Form → Form
  | .all _ b | .ex _ _ b => b.conclusion
  | .imp _ _ b => b.conclusion
  | f => f

def Form.rendering (f : Form) : Rendering :=
  if f.fallbacks.isEmpty then .complete
  else match f.conclusion with
    | .lean _ => .unsupported
    | _ => .partly

end Leanto.Review
