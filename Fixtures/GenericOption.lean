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
  else "unknown"

end Fixtures.GenericOption
