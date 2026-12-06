import Leanto

/-!
# Lean's `compare` in Rust: `Ord` only when Lean proves it agrees with `==`

Rust's `Ord` must agree with `==` (`cmp` is `Equal` exactly when `==`), and
`sort`, `<` and `BTreeSet` rely on it. A Lean `compare` coarser than `==`
(by one field) cannot be that `Ord` without changing what it says, so the
generated Rust type has no `Ord`, only `lean_compare` (Lean's `compare`, for
`sort_by`, which is stable like Lean's sorts). With a `Std.LawfulBEqOrd`
instance, Lean's `compare` is the type's `Ord` (audit/rs R8;
tests/rs/tests/lean_compare.rs replays tests/vectors/leancompare.json).
-/

namespace Fixtures.LeanCompare

/-- A reversed order that agrees with `==`, and Lean says so. -/
@[leanto] structure Score where
  v : Nat
  deriving DecidableEq, Hashable

instance : Ord Score := ⟨fun a b => compare b.v a.v⟩

instance : Std.LawfulEqOrd Score where
  compare_self {a} := Nat.compare_eq_eq.mpr rfl
  eq_of_compare {a b} h := by
    have h' : b.v = a.v := Nat.compare_eq_eq.mp h
    cases a; cases b; simp_all

@[leanto] def scores : List Score := [⟨3⟩, ⟨1⟩, ⟨2⟩, ⟨10⟩, ⟨1⟩, ⟨0⟩]

@[leanto] def scoreCompare (a b : Score) : Ordering := compare a b

/-- By priority alone, coarser than `==`: no `Ord` in Rust. -/
@[leanto] structure Job where
  pri : Nat
  name : String
  deriving BEq, Hashable

instance : Ord Job := ⟨fun a b => compare a.pri b.pri⟩

@[leanto] def jobs : List Job := [⟨2, "b"⟩, ⟨1, "z"⟩, ⟨2, "a"⟩, ⟨1, "z"⟩, ⟨0, "q"⟩, ⟨1, "y"⟩]

@[leanto] def jobCompare (a b : Job) : Ordering := compare a b

/-- Lean's stable sort of `jobs` by `compare`. -/
@[leanto] def sortedJobs : List Job := jobs.mergeSort fun a b => compare a b != .gt

/-- A derived `compare` with a hand-written `==` (case-insensitive): Rust's
derived `Ord` would disagree with `==`, so there is none; `lean_compare` is
Lean's derived `compare`. -/
@[leanto] structure Tag where
  name : String
  deriving Ord

def lower (s : String) : String := String.ofList (s.toList.map Char.toLower)

instance : BEq Tag := ⟨fun a b => lower a.name == lower b.name⟩

@[leanto] def tags : List Tag := [⟨"b"⟩, ⟨"B"⟩, ⟨"a"⟩, ⟨"A"⟩, ⟨"b"⟩]

@[leanto] def tagCompare (a b : Tag) : Ordering := compare a b

/-- A structure holding a `Job`: its derived `Ord` would need `Job`'s, so it
has none either (nor a `lean_compare`: Lean has no `Ord` for it). -/
@[leanto] structure Queue where
  head : Job
  size : Nat
  deriving BEq

@[leanto] def mkQueue (j : Job) : Queue := ⟨j, 1⟩

end Fixtures.LeanCompare
