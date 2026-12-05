import Leanto
/-! Matches with one interesting arm: clippy's `single_match`
(docs/findings.md 2026-12-04 said a one-arm match fails `-D warnings`). -/
namespace Probe.Match1

@[leanto] inductive Shape where
  | circle (r : Nat)
  | square (s : Nat)
  | dot

@[leanto] def radius (s : Shape) : Nat := match s with
  | .circle r => r
  | _ => 0

@[leanto] def bump (s : Shape) : Shape := match s with
  | .circle r => .circle (r + 1)
  | other => other

@[leanto] def firstOr (xs : List Nat) : Nat := match xs with
  | x :: _ => x
  | _ => 7

@[leanto] def unitMatch (o : Option Nat) (acc : Nat) : Nat := Id.run do
  let mut a := acc
  match o with
  | some x => a := a + x
  | none => pure ()
  return a

@[leanto] def loopMatch (xs : List (Option Nat)) : Nat := Id.run do
  let mut a := 0
  for o in xs do
    match o with
    | some x => a := a + x
    | none => pure ()
  return a

@[leanto] def loopShape (xs : List Shape) : Nat := Id.run do
  let mut a := 0
  for s in xs do
    match s with
    | .circle r => a := a + r
    | _ => pure ()
  return a

@[leanto] def exceptOne (e : Except String Nat) : Nat := match e with
  | .ok n => n
  | _ => 0

@[leanto] def report : List String :=
  [toString (radius (.circle 3)), toString (radius .dot), toString (firstOr []),
   toString (unitMatch (some 2) 1), toString (loopMatch [some 1, none, some 5]),
   toString (loopShape [.circle 2, .dot, .circle 4]), toString (exceptOne (.ok 4)),
   toString (match bump (.circle 1) with | .circle r => r | _ => 0)]

end Probe.Match1
