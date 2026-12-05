import Leanto.Explore

/-! `@[leanto_explore]`'s checks and the explorer's printing, checked while
Lean elaborates this file (`#guard_msgs`, `#guard`). Not imported by the
root `Fixtures`: nothing here is generated. -/

namespace Fixtures.Explore
open Leanto.Explore

structure Counter where
  n : Nat
  deriving BEq, Hashable, Repr

/-- a counter that stops at 2 -/
@[leanto_explore] def counter : Spec Counter Unit where
  init := [{ n := 0 }]
  actions s := if s.n < 2 then [()] else []
  step s _ := { n := s.n + 1 }
  properties := [.invariant "small" (·.n ≤ 2), .reachable "two" (·.n == 2)]

-- the entry: name, docstring, no bounds
#guard counter.exploreEntry.name == "counter"
#guard counter.exploreEntry.description == "a counter that stops at 2"
#guard counter.exploreEntry.params.isEmpty

structure Bounds where
  /-- the largest value -/
  top : Nat := 3

@[leanto_explore] def bounded (b : Bounds) : Spec Counter Unit where
  name := "bounded-counter"
  init := [{ n := 0 }]
  actions s := if s.n < b.top then [()] else []
  step s _ := { n := s.n + 1 }

#guard bounded.exploreEntry.name == "bounded-counter"
#guard bounded.exploreEntry.params.map (fun p => (p.name, p.default, p.doc)) == [("top", 3, "the largest value")]

-- the default printers: one line per field, constructor names unqualified
inductive Light where
  | red
  | green
  deriving Repr

structure Lights where
  lights : List Light
  label : String
  deriving Repr

#guard reprLines ({ lights := [.red, .green], label := "a, \"b.c\"" } : Lights) ==
  ["lights := [red, green]", "label := \"a, \\\"b.c\\\"\""]
#guard reprLine (some Light.red) == "some (red)" || reprLine (some Light.red) == "some red"
#guard splitFields "{ a := (1, 2), b := { c := 3, d := 4 } }" == ["a := (1, 2)", "b := { c := 3, d := 4 }"]

/-! ### Errors -/

/--
error: @[leanto_explore]: Fixtures.Explore.notASpec must be a Leanto.Explore.Spec S E, or a function from a configuration structure to one; its type is Nat
-/
#guard_msgs in
@[leanto_explore] def notASpec : Nat := 3

structure NoDefault where
  top : Nat

/--
error: @[leanto_explore]: field top of Fixtures.Explore.NoDefault needs a default value (the bound used when --top is not given)
-/
#guard_msgs in
@[leanto_explore] def noDefault (b : NoDefault) : Spec Counter Unit :=
  { init := [{ n := b.top }], actions := fun _ => [], step := fun s _ => s }

structure NotNat where
  name : String := "x"

/--
error: @[leanto_explore]: field name of Fixtures.Explore.NotNat has type String; every field of a model's configuration must be a Nat (a bound, set with --name on the command line)
-/
#guard_msgs in
@[leanto_explore] def notNat (b : NotNat) : Spec Counter Unit :=
  { init := [{ n := b.name.length }], actions := fun _ => [], step := fun s _ => s }

structure NoHash where
  n : Nat
  deriving Repr

/--
error: @[leanto_explore]: the state type NoHash needs BEq and Hashable instances, to tell states apart (add `deriving BEq, Hashable` to it)
-/
#guard_msgs in
@[leanto_explore] def noHash : Spec NoHash Unit :=
  { init := [{ n := 0 }], actions := fun _ => [], step := fun s _ => s }

structure NoRepr where
  n : Nat
  deriving BEq, Hashable

/--
error: could not synthesize default value for field 'showState' of 'Leanto.Explore.Spec' using tactics
-/
#guard_msgs (substring := true) in
def noRepr : Spec NoRepr Unit := { init := [{ n := 0 }], actions := fun _ => [], step := fun s _ => s }

end Fixtures.Explore
