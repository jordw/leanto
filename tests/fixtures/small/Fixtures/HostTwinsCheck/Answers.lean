import tests.fixtures.small.Fixtures.HostTwins
/-! Lean's own answers for the host twin checks (tests/fixtures/small/Fixtures/host-run.sh): the exported
functions of `Small.Fixtures.HostTwins` on a `Trail` (a generic structure with a list field of
its own) and a `Leanto.Step` (a list argument only), on values the hosts build themselves and
on values the generated functions return, and the JSON text of two of them. Each host prints
the same lines. -/
open Small.Fixtures.HostTwins

def ns (xs : List Nat) : String := ",".intercalate (xs.map toString)

def renderTrail (t : Trail Nat) : String :=
  s!"{t.label}|{ns t.seen}|{match t.best with | none => "-" | some n => toString n}"

def renderRows (t : Trail (List Nat)) : String :=
  s!"{t.label}|{";".intercalate (t.seen.map ns)}"

def renderStep : Leanto.Step (List String) Nat (List Nat) → String
  | .await st r => s!"await [{",".intercalate st}] {r}"
  | .done xs => s!"done [{ns xs}]"

def main : IO Unit := do
  let t := extend (startTrail "x" [1, 2, 3]) 10
  IO.println (trailSum t)
  IO.println (renderTrail t)
  IO.println (trailSum { label := "h", seen := [7, 8], best := none })
  IO.println (trailRows (rowsOf [4, 5]))
  IO.println (renderRows (rowsOf [4, 5]))
  IO.println (trailRows { label := "ab", seen := [[1], [2, 3]], best := none })
  let b := begin ["p", "q"]
  IO.println (renderStep b)
  IO.println (renderStep (advance b 9))
  IO.println (ns (finish (advance b 9)))
  IO.println (renderStep (advance (.done [5]) 3))
  IO.println (renderStep (begin []))
  IO.println (ns (finish (.done [1, 2])))
  IO.println (Leanto.EncodeJson.encodeJson t)
  IO.println (Leanto.EncodeJson.encodeJson (advance b 9))
  -- `Trail` has two instantiations in the signatures, so each codec is named
  -- from its type arguments (`encodeTrailOfNat`, `encodeTrailOfListNat`); the
  -- values are Lean's, whatever the generated names are
  IO.println (Leanto.EncodeJson.encodeJson (rowsOf [4, 5]))
