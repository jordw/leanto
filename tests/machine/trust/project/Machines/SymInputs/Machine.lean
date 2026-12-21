import Leanto

/-! Inputs the symmetry audit must tell apart by `==`, not by their JSON
(`tests/machine/trust/syminputs.sh`). `Button`'s two constructors both encode as
`null`. `swapped` mirrors state 0 <-> 1 and a <-> b, but `inputs` lists only
`a`, so it is not closed under that symmetry: the audit must fail it, and
the machine's plain search (state 1 -a-> 2 breaks `small`) says why.
`closed` is the same machine with both buttons listed, a real symmetry. -/

namespace Machines.SymInputs.Machine

open Leanto

inductive Button where
  | a | b
  deriving Repr, DecidableEq, DecodeJson

instance : EncodeJson Button where
  encodeJson _ := "null"

def stepOne (s : Nat) : Button → Option Nat
  | .a => if s == 1 then some 2 else none
  | .b => none

def swapState (s : Nat) : Nat := if s == 0 then 1 else if s == 1 then 0 else s

def swapButton : Button → Button
  | .a => .b
  | .b => .a

def canonOne (s : Nat) : Nat := if s == 1 then 0 else s

def audit : List (SymAction Nat Button) :=
  [⟨id, id⟩, ⟨swapState, swapButton⟩]

/-- Fails `small` after one transition, which the reduced search must not hide. -/
@[leanto_machine] def swapped : Machine Nat Button where
  init := 1
  step := stepOne
  inputs := [.a]
  invariants := [⟨"small", fun s => s < 2⟩]
  canon := some canonOne
  symAudit := audit

def swappedPlain : Machine Nat Button := { swapped with canon := none, symAudit := [] }

def stepBoth (s : Nat) : Button → Option Nat
  | .a => if s == 1 then some 2 else none
  | .b => if s == 0 then some 2 else none

/-- Both buttons listed: closed under the swap, and a symmetry. -/
@[leanto_machine] def closed : Machine Nat Button where
  init := 1
  step := stepBoth
  inputs := [.a, .b]
  invariants := [⟨"small", fun s => s < 3⟩]
  canon := some canonOne
  symAudit := audit

def closedPlain : Machine Nat Button := { closed with canon := none, symAudit := [] }

end Machines.SymInputs.Machine
