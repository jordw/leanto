import Leanto
import Std.Data.HashMap
/-! Generic code, type-class bounds, closures, nested Option / Except. -/
namespace Probe.Generic
open Std

@[leanto] structure Pair (α β : Type) where
  fst : α
  snd : β
  deriving BEq, Hashable

@[leanto] def swap {α β : Type} (p : Pair α β) : Pair β α := ⟨p.snd, p.fst⟩



@[leanto] def maxBy {α : Type} [Ord α] (xs : List α) (d : α) : α :=
  xs.foldl (fun a b => if compare a b == .lt then b else a) d

@[leanto] def maxNat (xs : List Nat) : Nat := maxBy xs 0

@[leanto] def adder (n : Nat) : Nat → Nat := fun x => x + n
@[leanto] def compose (f g : Nat → Nat) : Nat → Nat := fun x => f (g x)
@[leanto] def applyAll (fs : List (Nat → Nat)) (x : Nat) : Nat := fs.foldl (fun acc f => f acc) x

@[leanto] structure Handler where
  name : String
  run : Nat → Option Nat

@[leanto] def runHandlers (hs : List Handler) (x : Nat) : List String :=
  hs.map fun h => s!"{h.name}={(h.run x).getD 999}"

@[leanto] def nested (x : Nat) : Option (Option Nat) :=
  if x == 0 then none else if x == 1 then some none else some (some x)

@[leanto] def showNested (o : Option (Option Nat)) : String :=
  match o with
  | none => "none"
  | some none => "some none"
  | some (some n) => s!"some some {n}"

@[leanto] def nestedGeneric {α : Type} (x : α) (b : Nat) : Option (Option α) :=
  if b == 0 then none else if b == 1 then some none else some (some x)

@[leanto] def parse (s : String) : Except String (Option Nat) :=
  if s.isEmpty then .error "empty" else if s == "-" then .ok none else .ok (some s.length)

@[leanto] def chain (s t : String) : Except String Nat := do
  let a ← parse s
  let b ← parse t
  return a.getD 0 + b.getD 0

@[leanto] def showExc (e : Except String Nat) : String :=
  match e with
  | .ok n => s!"ok {n}"
  | .error m => s!"error {m}"

@[leanto] def report : List String :=
  [toString (swap ⟨1, "a"⟩).fst, toString (maxNat [3, 9, 2]),
   toString (applyAll [adder 2, compose (adder 1) (adder 10), fun x => x * 3] 1),
   toString (runHandlers [⟨"a", fun x => if x > 2 then some x else none⟩, ⟨"b", fun _ => none⟩] 5),
   showNested (nested 0), showNested (nested 1), showNested (nested 7),
   showNested ((nestedGeneric 5 1)), showNested (nestedGeneric 5 2),
   showExc (chain "ab" "-"), showExc (chain "" "x"), showExc (chain "abc" "de")]

end Probe.Generic
