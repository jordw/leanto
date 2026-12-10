import Leanto

/-! A correctness batch (v0.4 plan item 14), each case one that failed to
translate or to compile in some language:

* `HashMap.alter` and `modify`, folded: in a `for` loop Lean specialises
  them (`…Raw₀.Const.modify._at_…spec_0`), which is rejected with a message
  that says so (Fixtures/Unsupported.lean; audit/rb #21);
* a lambda in an array literal (`#[fun _ => 100]`; pyright strict);
* a recursion through `Option.map` (`(takeOne p qs).map (q :: ·)`; TS7022 on
  its loop temporary) and the unused half of `fun (k, _)` (TS6133)
  (docs/archive/findings-2026-11-27_2026-12-06.md 2026-12-04, RaftKit);
* a constructor field named `out` (Rust's encoder buffer) and a constructor
  named like a type it holds (`Response.payment (payment : Option Payment)`;
  Java's nested record shadowed `Payment`);
* a lambda returning a lambda (`xs.map fun n => fun k => n + k`, which Lean
  merges into one lambda of two parameters; Python called it with one);
* locals with subscripts (`s₁ e₁ s₂ e₂`, once `s_, e_, s_2, e_2`);
* numbers nested in lists and options, checked where TypeScript enters.

tests/vectors/Batch14.lean has Lean's results of `summary`; each language's
`batch14` test compares. -/

namespace Fixtures.Batch14

/-- `"3,1,3"`: the numbers. -/
def parse (s : String) : List Nat :=
  (s.splitOn ",").filterMap String.toNat?

/-- Counts by `alter`, folded (in a `for` loop, Lean specialises `alter` to
its function, which is rejected: Fixtures/Unsupported.lean). -/
def counts (xs : List Nat) : Std.HashMap Nat Nat :=
  xs.foldl (fun m x => m.alter x fun | none => some 1 | some n => some (n + 1)) {}

/-- Doubles each key's count by `modify`, and drops key `k` by `alter`. -/
def doubled (xs : List Nat) (k : Nat) : Std.HashMap Nat Nat :=
  let m := xs.foldl (fun m x => m.modify x (· * 2)) (counts xs)
  m.alter k fun _ => none

def showMap (m : Std.HashMap Nat Nat) (xs : List Nat) : String :=
  toString ((xs ++ [0, 1, 2, 3]).map fun x => m.getD x 0)

/-- Functions in an array literal, applied. -/
def consts : Array (Nat → Nat) := #[fun _ => 100, fun n => n + 1, (· * 3)]

/-- Remove the first `p`, through `Option.map`. -/
def takeOne (p : Nat) : List Nat → Option (List Nat)
  | [] => none
  | q :: qs => if q == p then some qs else (takeOne p qs).map (q :: ·)

/-- A pair's second half unused. -/
def firsts (ps : List (Nat × String)) : List Nat :=
  ps.map fun (k, _) => k + 1

@[leanto] inductive Sink where
  | buf (out : List Nat)
  | none
  deriving Repr, BEq

@[leanto] structure Payment where
  id : Nat
  amount : Nat
  deriving Repr, BEq

@[leanto] inductive Response where
  | payment (payment : Option Payment)
  | sink (sink : Sink)
  deriving Repr, BEq

/-- Functions returned from `map`: Lean merges `fun n => fun k => …`. -/
def adders (xs : List Nat) : List (Nat → Nat) := xs.map fun n => fun k => n + k

/-- Subscripted locals. -/
def overlap (s₁ e₁ s₂ e₂ : Nat) : Bool := s₁ < e₂ && s₂ < e₁

@[leanto] def respond (xs : List Nat) (k : Nat) : Response :=
  if k % 2 == 0 then .payment (xs.head?.map fun a => { id := k, amount := a })
  else .sink (if xs.isEmpty then .none else .buf xs)

/-- Numbers nested in lists and options, for TypeScript's entry checks
(tests/ts/batch14.test.ts): an `Option Nat` is checked by default, the
elements of a list with `setArgChecks("deep")`. -/
@[leanto] def nestedTotal (xs : List (Option Nat)) (o : Option (List Nat)) (d : Option Nat) : Nat :=
  xs.foldl (fun n x => n + x.getD 0) 0 + (o.getD []).foldl (· + ·) 0 + d.getD 0

/-- Every case on the numbers in `s`, with `k`, as one line. -/
@[leanto] def summary (s : String) (k : Nat) : String :=
  let xs := parse s
  let r := respond xs k
  let rs := match r with
    | .payment (some p) => s!"pay {p.id} {p.amount}"
    | .payment none => "pay -"
    | .sink (.buf o) => s!"buf {o}"
    | .sink .none => "sink"
  let take := match takeOne k xs with
    | some ys => toString ys
    | none => "-"
  s!"{showMap (counts xs) xs} {showMap (doubled xs k) xs} {consts.map (· k)} {take} {firsts (xs.map fun x => (x, toString x))} {(adders xs).map (· k)} {overlap (k / 2) k 3 (k + 2)} {rs}"

/-- The cases `tests/vectors/Batch14.lean` runs. -/
def cases : List (String × Nat) :=
  [("", 0), ("3", 3), ("3", 4), ("1,2,3,2,1", 2), ("5,5,5", 5), ("7,8", 1), ("0,1,2,3", 9)]

end Fixtures.Batch14
