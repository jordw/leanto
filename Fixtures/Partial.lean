import Leanto

/-! Function values applied to fewer or more arguments than they take
(TypeScript audit #1). A partially applied parameter (`xs.filter (f k)`) is a
lambda over the missing arguments in every language, and Lean's own
`List.eraseDups` (whose loop passes `r head` on) works on any type.
`Fixtures.Cases.run` replays these as `partial.*`. -/

namespace Fixtures.Partial

structure Pt where
  x : Nat
  y : Nat
  deriving BEq, Repr

@[leanto] def filterBy (f : Nat → Nat → Bool) (k : Nat) (xs : List Nat) : List Nat :=
  xs.filter (f k)

@[leanto] def mapBy (g : Nat → Nat → Nat) (xs : List Nat) : List Nat :=
  xs.map (g 10)

/-- Three arguments, applied one at a time. -/
@[leanto] def curry3 (h : Nat → Nat → Nat → Nat) (a b : Nat) (xs : List Nat) : List Nat :=
  let p := h a
  let q := p b
  xs.map q

/-- A function whose result is a function, applied to all its arguments at
once (more arguments than its type's first arrow takes). -/
@[leanto] def overApply (mk : Nat → (Nat → Nat)) (a b : Nat) : Nat :=
  (mk a) b

@[leanto] def eraseDupsNat (xs : List Nat) : List Nat := xs.eraseDups

@[leanto] def eraseDupsStr (xs : List String) : List String := xs.eraseDups

def eraseDupsPt (xs : List Pt) : List Pt := xs.eraseDups

/-- A thunk: a function of `Unit`, called. -/
@[leanto] def force (t : Unit → Nat) (n : Nat) : Nat := t () + n

def nums (arg : String) : List Nat :=
  (arg.splitOn ",").filterMap String.toNat?

@[leanto] def runPartial (w arg : String) : String :=
  let xs := nums arg
  if w == "filterBy" then toString (filterBy (fun k x => x > k) 3 xs)
  else if w == "filterMod" then toString (filterBy (fun k x => x % (k + 2) == 0) 0 xs)
  else if w == "mapBy" then toString (mapBy (fun a b => a * b + 1) xs)
  else if w == "curry3" then toString (curry3 (fun a b c => a * 100 + b * 10 + c) 1 2 xs)
  else if w == "overApply" then
    toString (xs.map fun a => overApply (fun a b => a * 7 + b) a (a + 1))
  else if w == "eraseDups" then toString (eraseDupsNat xs)
  else if w == "eraseDupsStr" then toString (eraseDupsStr (xs.map fun n => s!"s{n % 3}"))
  else if w == "eraseDupsPt" then
    toString ((eraseDupsPt (xs.map fun n => { x := n % 2, y := n % 3 })).map fun p => (p.x, p.y))
  else if w == "force" then toString (xs.map fun n => force (fun () => n * 2) n)
  else "unknown"

end Fixtures.Partial
