import Leanto
/-! Ownership stress: values used after being captured, moved into two
places, matched and reused, threaded through loops and closures. -/
namespace Probe.Own

@[leanto] structure St where
  xs : List Nat
  name : String
  n : Nat

@[leanto] def twice (xs : List Nat) : List Nat × List Nat := (xs, xs)

@[leanto] def sameArg (f : List Nat → List Nat → Nat) (xs : List Nat) : Nat := f xs xs

@[leanto] def captureThenUse (xs : List Nat) : Nat :=
  let f := fun (k : Nat) => xs.length + k
  let ys := xs ++ [1]
  f 1 + ys.length + xs.length

@[leanto] def fieldThenWhole (s : St) : String :=
  let a := s.xs
  let t := { s with n := s.n + 1 }
  s!"{a.length} {t.n} {t.xs.length} {s.name}"

@[leanto] def matchReuse (o : Option (List Nat)) : Nat :=
  match o with
  | some xs => xs.length + (o.map List.length).getD 0
  | none => 0

@[leanto] def loopCapture (n : Nat) : List Nat := Id.run do
  let mut fs : List (Nat → Nat) := []
  let mut acc : List Nat := []
  for i in [0:n] do
    fs := (fun x => x + i + acc.length) :: fs
    acc := i :: acc
  return fs.map (· 0) ++ acc

@[leanto] def nestedClosure (xs : List Nat) : List Nat :=
  xs.map fun x => (xs.filter fun y => y < x).length + xs.length

@[leanto] def condMove (xs : List Nat) (b : Bool) : List Nat :=
  if xs.length > 2 && b then xs.reverse else xs ++ xs

@[leanto] def stUpdateLoop (s : St) (k : Nat) : St := Id.run do
  let mut s := s
  for i in [0:k] do
    s := { s with xs := i :: s.xs, n := s.n + s.xs.length }
  return s

@[leanto] def tupleSwapLoop (a b : List Nat) (k : Nat) : List Nat × List Nat := Id.run do
  let mut p := (a, b)
  for _ in [0:k] do
    p := (p.2, p.1 ++ p.2)
  return p

@[leanto] def strAndLen (s : String) (k : Nat) : String := Id.run do
  let mut s := s
  for _ in [0:k] do
    s := s ++ toString s.length
  return s

@[leanto] def report : List String :=
  [toString (twice [1, 2]), toString (sameArg (fun a b => a.length + b.length) [1, 2, 3]),
   toString (captureThenUse [1, 2]), fieldThenWhole ⟨[1], "n", 3⟩, toString (matchReuse (some [1, 2])),
   toString (loopCapture 3), toString (nestedClosure [3, 1, 2]), toString (condMove [1, 2, 3] true),
   toString (condMove [1] false), toString (stUpdateLoop ⟨[], "x", 0⟩ 4).n, toString (tupleSwapLoop [1] [2] 3),
   strAndLen "a" 4]

end Probe.Own
