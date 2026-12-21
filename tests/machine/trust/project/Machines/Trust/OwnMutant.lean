import Leanto

/-! T4 of `tests/machine/trust/run.sh`: none of these must elaborate. `run.sh` runs
`lean` on this file and wants one error for each of the four declarations. -/

namespace Machines.Trust.OwnMutant

open Leanto

inductive Tick where
  | tick
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

def stepUp (s : Nat) : Tick → Option Nat
  | _ => if s < 3 then some (s + 1) else none

@[leanto_machine] def base : Machine Nat Tick where
  init := 0
  step := stepUp
  inputs := [.tick]
  invariants := [⟨"small", fun s => s < 10⟩]

def wrong : Machine Nat Tick := { base with invariants := [⟨"small", fun s => s < 2⟩] }

/-- A real machine that is its own mutant: `of` is itself. -/
@[leanto_machine, leanto_mutant (of := ownMutant) (fails := "small")]
def ownMutant : Machine Nat Tick := wrong

/-- A mutant that is also a machine. -/
@[leanto_machine, leanto_mutant (of := base) (fails := "small")]
def bothTags : Machine Nat Tick := wrong

/-- A mutant of a declaration that is no tagged machine. -/
@[leanto_mutant (of := wrong) (fails := "small")]
def ofUntagged : Machine Nat Tick := wrong

/-- A mutant of a mutant. -/
@[leanto_mutant (of := base) (fails := "small")]
def firstMutant : Machine Nat Tick := wrong
@[leanto_mutant (of := firstMutant) (fails := "small")]
def secondMutant : Machine Nat Tick := wrong

end Machines.Trust.OwnMutant
