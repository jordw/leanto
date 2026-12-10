import Leanto.IR.Eval
import Leanto.IR.EvalPrim

/-!
# The Core IR evaluator (bin/test runs this file; a failing `#guard` fails it)

Two audit findings, pinned here before their fixes:

* a primitive called with the wrong number of arguments is a fault the IR
  must not produce (`failed`), not a legitimate refusal ("no faithful
  meaning"): the lowering only emits an op at its arity, so a wrong-arity
  call is a lowering bug the `ir` lane must catch;
* a numeral typed as `UInt8` is stored as a plain `Nat` when it is inserted
  into a `HashMap UInt8 Nat` as a literal (`mapKey` in
  `Fixtures/Literals.lean` lowers the `5` to a `lit`): the map must not hold
  two entries for `5`, one keyed by the literal and one by a `UInt8` value.
-/

open Leanto.IR Leanto.IR.Eval

namespace IrEvalTest

def prog : Program := { fns := {} }

def noApply : Val → List Val → EvalM Val :=
  fun _ _ => failWith "no closures in a primitive test"

def faultOf (x : EvalM Val) : Option Fault :=
  match (x.run prog).run { fuel := 100 } with
  | .error e => some e
  | .ok _ => none

-- A wrong-arity call of a primitive the evaluator does mean: a failure.
#guard (faultOf (evalPrim noApply .nat_add [.nat 1])).map (·.kind) == some .failed
#guard (faultOf (evalPrim noApply .nat_add [])).map (·.kind) == some .failed
#guard (faultOf (evalPrim noApply (.uint 8 "add") [.uint 8 1])).map (·.kind) == some .failed
#guard (faultOf (evalPrim noApply (.float .add) [.float 1])).map (·.kind) == some .failed
#guard (faultOf (evalPrim noApply (.tmap .size) [.tmap 0, .tmap 0])).map (·.kind) == some .failed

-- An operation the evaluator does not mean at all is still refused.
#guard (faultOf (evalPrim noApply (.uint 8 "nope_op") [.uint 8 1, .uint 8 2])).map (·.kind) == some .refused

/-! ## `HashMap UInt8 Nat`: a literal `5` and a `UInt8` `5` are one key -/

def mapRun (firstVar : Bool) : EvalM (Nat × Nat × Nat) := do
  let mut m ← evalPrim noApply .map_empty []
  let litKey : Val := .nat 5
  let varKey : Val := .uint 8 5
  if firstVar then
    m ← evalPrim noApply .map_insert [m, varKey, .nat 1]
    m ← evalPrim noApply .map_insert [m, litKey, .nat 2]
  else
    m ← evalPrim noApply .map_insert [m, litKey, .nat 1]
    m ← evalPrim noApply .map_insert [m, varKey, .nat 2]
  let size ← natOf (← evalPrim noApply .map_size [m])
  let byVar ← natOf (← evalPrim noApply .map_get_d [m, varKey, .nat 0])
  let byLit ← natOf (← evalPrim noApply .map_get_d [m, litKey, .nat 0])
  return (size, byVar, byLit)

def mapTriple (firstVar : Bool) : Option (Nat × Nat × Nat) :=
  match (mapRun firstVar).run prog |>.run { fuel := 100 } with
  | .ok (v, _) => some v
  | .error _ => none

-- One entry, holding the second insert's value, found by either key.
#guard mapTriple true == some (1, 2, 2)
#guard mapTriple false == some (1, 2, 2)

-- Normalizing a key to a stored key's kind must not borrow that key's
-- constructor: a `Tag` whose `kind` field is `short` stays `short` when it
-- is read in the kind of a stored `Tag` whose field is `long` (the
-- `keys.nested` cases in tests/vectors/cases.json).
#guard convertKeyLike (.obj `Kind "long" 2 []) (.obj `Kind "short" 0 []) ==
  .obj `Kind "short" 0 []
#guard convertKeyLike (.obj `Tag "mk" 0 [("kind", .obj `Kind "long" 2 [])])
    (.obj `Tag "mk" 0 [("kind", .obj `Kind "short" 0 [])]) ==
  .obj `Tag "mk" 0 [("kind", .obj `Kind "short" 0 [])]

end IrEvalTest
