import Leanto

/-! The provable subset (docs/provable-subset.md): one function per row of
the page's "Out" table, and a caller taken out by its callee. Every
`@[leanto]` function here is outside the subset; tests/subset/run.sh checks
each one's reason and location (`leanto list --subset`). Several rows are
constructs `gen` refuses, so the `@[leanto]` check is off here and this
module is never generated (it is not imported by `Fixtures`). -/

set_option leanto.check false

namespace Fixtures.SubsetOut

/-! ### By design -/

@[leanto] def outTypeParam {α : Type} (xs : List α) (d : α) : α := xs.getLastD d

@[leanto] def outClassParam [inst : BEq Nat] (a b : Nat) : Bool := inst.beq a b

@[leanto] def outFnParam (f : Nat → Nat) (xs : List Nat) : List Nat := xs.map f

structure Handler where
  name : String
  run : Nat → Nat

@[leanto] def outFnField (h : Handler) : String := h.name

@[leanto] def outFnInList (xs : List Nat) : Nat :=
  let fs : List (Nat → Nat) := [(· + 1), (· * 2)]
  (fs.map fun f => (xs.map f).sum).sum

@[leanto] def outFnChosen (b : Bool) (x : Nat) : Nat :=
  (if b then (· + 1) else (· * 2)) x

structure Box (α : Type) where
  val : α

@[leanto] def outGenericType (b : Box Nat) : Nat := b.val

structure Sized (n : Nat) where
  xs : List Nat

@[leanto] def outValueParamType (s : Sized 3) : Nat := s.xs.length

@[leanto] def outUSize (n : USize) : USize := n + 1

@[leanto] def outIO (n : Nat) : IO Nat := pure (n + 1)

@[leanto] def outMonadStack (n : Nat) : ReaderT Nat Id Nat := do
  let r ← read
  return r + n

@[leanto] def outExceptT (n : Nat) : ExceptT String (StateM Nat) Nat := do
  let s ← get
  if s == 0 then throw "zero"
  return s + n

@[leanto] partial def outPartial (n : Nat) : Nat := if n ≤ 1 then 0 else 1 + outPartial (n / 2)

@[leanto] unsafe def outUnsafe (n : Nat) : Nat := n + 1

def sqImpl (n : Nat) : Nat := n * n
@[leanto, implemented_by sqImpl] def outImplementedBy (n : Nat) : Nat := n * n

@[leanto] def outSorry (n : Nat) : Nat := n + (sorry : Nat)

@[leanto] def outFloat32 (x : Float32) : Float32 := x + 1

@[leanto, extern "leanto_subset_ext"] def outExtern (n : Nat) : Nat := n + 1

axiom limit : Nat
@[leanto] noncomputable def outAxiom (n : Nat) : Nat := n + limit

@[leanto] def outSubarraySig (xs : Subarray Nat) : Nat := xs.size

/-! ### Not supported yet (gen refuses them today) -/

@[leanto] def outWhile (n : Nat) : Nat := Id.run do
  let mut i := 0
  let mut s := 0
  while i < n do
    s := s + i
    i := i + 1
  return s

@[leanto] def outStateM (k : Nat) : StateM Nat Nat := do
  let s ← get
  set (s + k)
  return s

@[leanto] def outSubarrayFor (xs : Array Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs[1:] do
    s := s + x
  return s

/-! ### A callee takes its caller out -/

def applyTwice (f : Nat → Nat) (x : Nat) : Nat := f (f x)
def helper (x : Nat) : Nat := applyTwice (· + 1) x
@[leanto] def outViaCallee (x : Nat) : Nat := helper x + 1

/-- A generic private helper used only at a concrete type (out). -/
private def lastOr {α : Type} (xs : List α) (d : α) : α := xs.getLastD d
@[leanto] def outViaGenericHelper (xs : List Nat) : Nat := lastOr xs 0

end Fixtures.SubsetOut
