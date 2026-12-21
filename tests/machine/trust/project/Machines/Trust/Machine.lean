import Leanto
import Machines.Trust.Types

/-! Review fixtures for the trust gates of `leanto check` and
`leanto machines check` (`tests/machine/trust/run.sh`). Every machine here is
WRONG (a failing invariant, a stuck state, a dressed-up theorem) and
must not be reported OK; `honest` is the one correct machine. The
script asserts the right answer, so a gap shows as a failing assertion
naming it. Nothing here is a regression test of the present behaviour. -/

namespace Machines.Trust

open Leanto

inductive Tick where
  | tick
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- 0 → 1 → 2 → 3. The invariant `small` (`s < 2`) fails at 2. -/
def stepUp (s : Nat) : Tick → Option Nat
  | _ => if s < 3 then some (s + 1) else none

/-- The faithful machine whose invariant really holds (`s < 10`). -/
@[leanto_machine] def honest : Machine Nat Tick where
  init := 0
  step := stepUp
  inputs := [.tick]
  invariants := [⟨"small", fun s => s < 10⟩]

/-- The same machine with the wrong invariant: the base of every machine below. -/
def broken : Machine Nat Tick :=
  { honest with invariants := [⟨"small", fun s => s < 2⟩] }

/-! ### T1. `provedSymmetry` is only validated by `leanto check`

`runOne` (`leanto machines check`) never calls `validSymmetryProof`:
a bare string skips the audit. The constant `canon` below is no
symmetry (the audit would reject it), the name is no theorem. -/
@[leanto_machine] def bogusName : Machine Nat Tick :=
  { broken with canon := some (fun _ => 0),
                provedSymmetry := some "Machines.Trust.noSuchTheorem" }

/-! ### T2. A kernel `canon` that is not the compiled `canon`

The proof is about `canonK` (the identity); the code that runs is
`canonBad` (a constant), by `implemented_by`. The validation looks at the
kernel's definition only; the audit it replaces would have caught the
constant. -/
def canonBad (_ : Nat) : Nat := 0

@[implemented_by canonBad] def canonK (s : Nat) : Nat := s

@[leanto_machine] def divergentCanon : Machine Nat Tick :=
  { broken with canon := some canonK,
                provedSymmetry := some "Machines.Trust.divergentCanon_sym" }

def divergentCanon_sym : divergentCanon.IsSymmetryOn (fun _ => True) canonK where
  rel := Eq
  good_rel := by intro s t _; exact ⟨trivial, trivial⟩
  rel_symm := by intro s t h; exact h.symm
  canon_rel := by intro s _; rfl
  canon_eq := by intro s t h; subst h; rfl
  inv_iff := by intro s t h; subst h; exact Iff.rfl
  settled_eq := by intro s t h; subst h; rfl
  sim := by intro s t s' i h hi hs; subst h; exact ⟨i, hi, s', hs, rfl⟩
  good_init := trivial
  good_step := by intro s s' i _ _ _; trivial

/-! ### T3. A `LawfulBEq` instance resting on `sorry`, in an unnamed module

`@[leanto_machine]` demands `LawfulBEq` ("a BEq that tells states
apart wrongly can hide a failing state") but only that an instance
exists, not what it rests on, and `leanto check` scans only the theorems of
the modules it is given (the machine's, not `Machines.Trust.Types`); `leanto
machines check` scans none. The instances (`Types.lean`) make every state
equal and hash alike, so the search sees one state. -/
open Machines.Trust.Types in
@[leanto_machine] def lossyBeq : Machine W Tick where
  init := ⟨0⟩
  step s _ := if s.n < 3 then some ⟨s.n + 1⟩ else none
  inputs := [.tick]
  invariants := [⟨"small", fun s => s.n < 2⟩]

/-! ### T4. A machine that is also a mutant

`ownMutant` (`OwnMutant.lean`, not part of this module: it must not
elaborate) tags a declaration with both attributes, with `of` naming itself. -/

/-! ### T5. A `native_decide` dressed as a certificate statement

The decided proposition mentions `certified`, but decides something
else. -/
theorem dressedUp : (honest.certified && decide (Nat.succ 1 = 2)) = true := by
  native_decide

/-! ### T6. `vacuousAllowed`

An allowed vacuous property must be visible in the summary; a reason with
no content, and a property listed twice, are not accepted. -/
@[leanto_machine] def neverAllowed : Machine Nat Tick :=
  { honest with
    live := [⟨"never", fun s => s == 3, some fun s => s == 99⟩]
    vacuousAllowed := [("never", "state 99 is outside the bounded model on purpose")] }

@[leanto_machine] def emptyReason : Machine Nat Tick :=
  { honest with
    live := [⟨"never", fun s => s == 3, some fun s => s == 99⟩]
    vacuousAllowed := [("never", ".")] }

@[leanto_machine] def dupAllowed : Machine Nat Tick :=
  { honest with
    live := [⟨"never", fun s => s == 3, some fun s => s == 99⟩]
    vacuousAllowed := [("never", "state 99 is outside the bounded model on purpose"),
                       ("never", "and said again, for no reason at all")] }

end Machines.Trust
