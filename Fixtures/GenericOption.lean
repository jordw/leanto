import Leanto

/-! Generic code used at an `Option` type. In TypeScript, Ruby and Python an
`Option` of a type parameter does not box its value, so a call of a generic
function with an `Option` (or `Unit`) type argument goes to a copy of the
function at that type, where `some none` is boxed like any nested `Option`
(docs/design.md §3.3). `Fixtures.Cases.run` replays these as `generic.*`. -/

namespace Fixtures.GenericOption

/-- `some x` with `x : α`: at `α := Option Nat`, `some none`. -/
def lastOf : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: xs => lastOf xs

/-- Tail-recursive, with an accumulator of type `Option α`. -/
def lastAcc (acc : Option α) : List α → Option α
  | [] => acc
  | x :: xs => lastAcc (some x) xs

/-- Two type parameters, one of them instantiated with an `Option`. -/
def lookup [BEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | (a, b) :: rest => if a == k then some b else lookup k rest

/-- Generic code calling generic code with its own type parameter. -/
def lastTwo (xs : List α) : Option α × Option α :=
  (lastOf xs, lastOf (xs.drop 1).reverse)

/-- Comparing `Option α`s builds their `BEq` from `α`'s (in Rust a
closure, which needs `α: Send + Sync + 'static`). -/
def hasSome [BEq α] (x : α) (xs : List (Option α)) : Bool := xs.contains (some x)

/-- A generic caller of `hasSome`, which needs the same of its `α`. -/
def hasSomeLast [BEq α] (xs : List α) (ys : List (Option α)) : Bool :=
  match lastOf xs with
  | some x => hasSome x ys
  | none => false

def showOpt : Option Nat → String
  | some n => toString n
  | none => "-"

def showNested : Option (Option Nat) → String
  | some o => s!"some {showOpt o}"
  | none => "none"

/-- A structure with a field `Option α`. -/
structure Holder (α : Type) where
  v : Option α
  all : List α

/-- Generic over `Holder`. -/
def holderLast (h : Holder α) : Holder α := { h with v := lastOf h.all }

@[leanto] def mkHolder (xs : List (Option Nat)) : Holder (Option Nat) :=
  holderLast { v := none, all := xs }

@[leanto] def showHolder (h : Holder (Option Nat)) : String :=
  s!"v={showNested h.v} all={h.all.map showOpt}"

/-! Generic code at an `Option` of its own type parameter. The copy of the
callee is at a type that still mentions the caller's parameter
(`lastOf._boxed.OptionT`, at `α := Option β`), which becomes a parameter of
the copy: generic code only ever runs at non-nullable type arguments, so
`Option β` is `β | null` and `some (x : Option β)` boxes like any nested
`Option`. -/

/-- `lastOf (α := Option β)` inside generic code over `β`. -/
def lastOfOpts (xs : List (Option β)) : Option (Option β) := lastOf xs

/-- A second generic layer over the first, and `lastAcc` (tail recursive,
with an accumulator `Option (Option γ)`) at `α := Option γ`. -/
def lastOfOpts2 (xs : List (Option γ)) : Option (Option γ) :=
  match lastOfOpts xs with
  | some (some x) => some (some x)
  | some none => lastAcc none (xs.drop 1)
  | none => none

/-- Generic code calling generic code (`lastTwo`, which calls `lastOf`) at an
`Option` of its parameter: a copy of a copy. -/
def lastTwoOpts (xs : List (Option β)) : Option (Option β) × Option (Option β) := lastTwo xs

/-- The `Option` is made by the generic code itself; at `β := Option Nat` the
result nests three `Option`s. -/
def someLast (xs : List β) : Option (Option β) := lastOf (xs.map some)

/-- Two type parameters, the second wrapped (`lookup (β := Option δ)`). -/
def lookupOpt [BEq κ] (k : κ) (ps : List (κ × Option δ)) : Option (Option δ) := lookup k ps

/-- `Holder (Option β)` inside generic code over `β`: a copy of `Holder` that
keeps `β` as its parameter. -/
def holderOpts (xs : List (Option β)) : Holder (Option β) := holderLast { v := none, all := xs }

/-- Public: its result type is that copy, generic. -/
@[leanto] def holderOfOpts (xs : List (Option β)) : Holder (Option β) := holderOpts xs

/-- A generic structure with a field of type `Holder (Option β)`. -/
structure Boxes (β : Type) where
  inner : Holder (Option β)
  count : Nat

def mkBoxes (xs : List (Option β)) : Boxes β := { inner := holderOpts xs, count := xs.length }

/-- A function passed through generic code. -/
def pick (sel : List α → Option α) (xs : List α) : Option α := sel xs

/-- `lastOf` itself passed as a value, at `α := Option β`. -/
def pickLast (xs : List (Option β)) : Option (Option β) := pick lastOf xs

/-- A lambda at `α := Option γ`, and one over `β → γ` inside it. -/
def pickMapped (f : β → γ) (xs : List (Option β)) : Option (Option γ) :=
  pick (fun ys => lastAcc none ys) (xs.map (·.map f))

/-- A generic state whose array field a step pushes onto (Leanto/Own.lean),
with a field `Option α`: at `α := Option β` both the type and the step are
copies at `Option T`, and the step's owned variant is the copy's. -/
structure Trail (α : Type) where
  log : Array α
  last : Option α

def trailStep (t : Trail α) (x : α) : Trail α :=
  { t with log := t.log.push x, last := some x }

/-- The copy of `trailStep` folded over `xs`: its state is owned, so the
log is pushed in place. -/
def trailOpts (xs : List (Option β)) : Trail (Option β) :=
  xs.foldl trailStep { log := #[], last := none }

/-- A tail-recursive loop over the copy, from a state the caller passes. -/
def trailLoop (t : Trail (Option β)) : List (Option β) → Trail (Option β)
  | [] => t
  | x :: xs => trailLoop (trailStep t x) xs

def showTrail (t : Trail (Option Nat)) : String :=
  s!"{t.log.toList.map showOpt} {showNested t.last}"

def showNested3 : Option (Option (Option Nat)) → String
  | some o => s!"some {showNested o}"
  | none => "none"

def showBoxes (b : Boxes Nat) : String :=
  s!"count={b.count} v={showNested b.inner.v} all={b.inner.all.map showOpt}"

/-! A generic inductive and generic functions over it. In Go it is a sealed
interface: a type argument is inferred through it only from its method set,
so its marker method takes the type parameters (audit/go G1). -/

inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (v : α) (r : Tree α)

def Tree.insert : Tree Nat → Nat → Tree Nat
  | .leaf, x => .node .leaf x .leaf
  | .node l v r, x =>
    if x < v then .node (l.insert x) v r else if v < x then .node l v (r.insert x) else .node l v r

/-- Recursive, generic over `Tree α`. -/
def Tree.toList : Tree α → List α
  | .leaf => []
  | .node l v r => l.toList ++ [v] ++ r.toList

/-- Not recursive. -/
def Tree.isLeaf : Tree α → Bool
  | .leaf => true
  | .node .. => false

/-- Two type parameters. -/
def Tree.map (f : α → β) : Tree α → Tree β
  | .leaf => .leaf
  | .node l v r => .node (l.map f) (f v) (r.map f)

/-- Called with `none`: the type argument is seen nowhere else. -/
def treeOpt : Option (Tree α) → String
  | none => "none"
  | some t => if t.isLeaf then "leaf" else "node"

def parseOpt (s : String) : Option Nat := if s == "-" then none else s.toNat?

/-- Comma-separated numbers, `-` for `none`. -/
@[leanto] def parseOpts (arg : String) : List (Option Nat) :=
  if arg.isEmpty then [] else (arg.splitOn ",").map parseOpt

/-- `runGeneric w arg`: `arg` is `parseOpts`'s. -/
@[leanto] def runGeneric (w arg : String) : String :=
  let xs := parseOpts arg
  if w == "last" then showNested (lastOf xs)
  else if w == "acc" then showNested (lastAcc none xs)
  else if w == "lookup" then showNested (lookup "k1" (xs.zipIdx.map fun (o, i) => (s!"k{i}", o)))
  else if w == "two" then
    let (a, b) := lastTwo xs
    s!"{showNested a} {showNested b}"
  else if w == "unit" then
    match lastOf (xs.map fun _ => ()) with
    | some () => "some ()"
    | none => "none"
  else if w == "holder" then showHolder (mkHolder xs)
  else if w == "opts" then showNested (lastOfOpts xs)
  else if w == "opts2" then showNested (lastOfOpts2 xs)
  else if w == "twoOpts" then
    let (a, b) := lastTwoOpts xs
    s!"{showNested a} {showNested b}"
  else if w == "someLast" then showNested (someLast (xs.map (·.getD 0)))
  else if w == "someLast3" then showNested3 (someLast xs)
  else if w == "lookupOpt" then showNested (lookupOpt "k1" (xs.zipIdx.map fun (o, i) => (s!"k{i}", o)))
  else if w == "holderOpts" then showHolder (holderOfOpts xs)
  else if w == "boxes" then showBoxes (mkBoxes xs)
  else if w == "pickLast" then showNested (pickLast xs)
  else if w == "pickMapped" then showNested (pickMapped (· + 10) xs)
  else if w == "hasSome" then s!"{hasSome 3 xs} {hasSomeLast (xs.filterMap id) xs} {hasSomeLast [7] xs}"
  else if w == "trail" then showTrail (trailOpts xs)
  else if w == "trailKeep" then
    -- the state before a step is read after it: the step must not update
    -- its log in place
    let t := trailOpts xs
    let u := trailStep t (some 9)
    s!"{showTrail u} | {showTrail t}"
  else if w == "trailLoop" then
    let t := trailOpts xs
    let u := trailLoop t (xs ++ [none])
    s!"{showTrail u} | {showTrail t}"
  else if w == "tree" then
    let t := (xs.map (·.getD 0)).foldl Tree.insert .leaf
    s!"{t.toList} {(t.map toString).toList} {t.isLeaf} {treeOpt (if xs.isEmpty then none else some t)} {treeOpt (none : Option (Tree String))}"
  else "unknown"

end Fixtures.GenericOption
