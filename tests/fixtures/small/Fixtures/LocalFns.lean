import Leanto
/-! Local function definitions: a `let` whose value is a function is
substituted into its body (zeta) and beta-reduced at its call sites, so it
translates exactly like the lambda written in place. A let-bound lambda that
captures a variable, used inside `any` and `filter`; one used twice; one
nested in another; and a partial application of a definition. -/
namespace Small.Fixtures.LocalFns

@[leanto] def anyOver (xs : List Nat) (k : Nat) : Bool :=
  let big := fun y => y > k
  xs.any big

@[leanto] def filterOver (xs : List Nat) (k : Nat) : List Nat :=
  let big := fun y => y > k
  xs.filter big

/-- The let-bound lambda captured by a lambda written at the call. -/
@[leanto] def mapped (xs : List Nat) (k : Nat) : List Nat :=
  let bump := fun y => y + k
  xs.map (fun y => bump y)

/-- One let-bound function, called twice. -/
@[leanto] def twice (x k : Nat) : Nat :=
  let f := fun y => y * 2 + k
  f x + f (x + 1)

/-- A let-bound function nested in another let-bound function. -/
@[leanto] def nested (x k : Nat) : Nat :=
  let f := fun y => y + k
  let g := fun y => f (f y)
  g x

def plusK (k x : Nat) : Nat := x + k

/-- A partial application of a definition, bound by a `let`. -/
@[leanto] def partialApp (x k : Nat) : Nat :=
  let g := plusK k
  g x + g (x + 1)

/-- A let-bound function defined inside a match arm. -/
@[leanto] def inArm (xs : List Nat) (k : Nat) : List Nat :=
  match xs with
  | [] => []
  | _ => let f := fun y => y + k; xs.map f

end Small.Fixtures.LocalFns
