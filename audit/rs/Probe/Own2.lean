import Leanto
namespace Probe.Own2

@[leanto] structure S where
  a : List Nat
  b : List Nat
  c : String

@[leanto] def useBoth (xs : List Nat) (s : S) : Nat := xs.length + s.a.length
@[leanto] def fieldAndWhole (s : S) : Nat := useBoth s.a s
@[leanto] def swapFields (s : S) : S := { s with a := s.b, b := s.a }
@[leanto] def captureAndMove (xs : List Nat) : List Nat × List Nat := (xs.map (· + xs.length), xs)
@[leanto] def foldSelf (xs : List Nat) : List Nat := xs.foldl (fun acc _ => acc ++ xs) []
@[leanto] def optSelf (o : Option (List Nat)) : Option Nat := o.map fun l => l.length + (o.getD []).length
@[leanto] def matchTwice (xs : List Nat) : Nat :=
  match xs, xs with
  | [], _ => 0
  | _ :: t, y :: _ => t.length + y
  | _, _ => 1
@[leanto] def recAfter : List Nat → Nat
  | [] => 0
  | x :: xs => recAfter xs + xs.length + x
@[leanto] def nestedField (s : S) : String := s.c ++ toString (s.a ++ s.b).length ++ s.c
@[leanto] def letShare (s : S) : S × S :=
  let t := { s with c := s.c ++ "!" }
  (t, { t with a := s.a ++ t.a })
@[leanto] def arrAliasLoop (n : Nat) : Nat := Id.run do
  let mut a : Array Nat := #[]
  let mut snaps : List (Array Nat) := []
  for i in [0:n] do
    a := a.push i
    if i % 3 == 0 then snaps := a :: snaps
  return a.size + (snaps.map Array.size).foldl (· + ·) 0

@[leanto] def report : List String :=
  let s : S := ⟨[1, 2], [3], "c"⟩
  [toString (fieldAndWhole s), toString (swapFields s).a, toString (captureAndMove [1, 2]).1 ++ toString (captureAndMove [1, 2]).2,
   toString (foldSelf [1, 2]), toString ((optSelf (some [1])).getD 0), toString (matchTwice [4, 5]),
   toString (recAfter [1, 2, 3]), nestedField s, toString (letShare s).2.a, toString (arrAliasLoop 10)]

end Probe.Own2
