# Lean for leanto

## What translates

- Types: `Nat`, `Int`, `Bool`, `String`, `Char`, `UInt8` to `UInt64`,
  `Option`, `List`, `Array`, pairs, `Except`, `Leanto.Map`, `Leanto.Set`,
  and your own structures and inductives, also recursive ones.
  `Leanto.Nat53` and `Leanto.Int53` have a bound, for proofs; the host gets
  an object with the big integer in `val`, not a plain number. For one of
  those, use `UInt32`.
- A structure with a proof in it (`le : n ≤ 100`) is a promise that Lean
  keeps and the host doesn't: it can build one that breaks it, and nothing
  checks. Check such a value in a function that returns `Except`.
- Not: `Float`, `IO`, `partial def`, type classes of your own on exported
  functions, indexed types, `while`.
- An exported function can take a callback of one or two arguments and call
  it. Bind the result with `let` if you need it twice: the same call written
  twice is refused, since Lean would make it once.
- Money is an integer, in the smallest unit. `Nat` subtraction stops at 0.

Run `lint` when in doubt: it is the authority, this list isn't.

## Write it so that it can be proved

- Go over a list with `foldl`, or with a function that calls itself with an
  accumulator: both become loops. A function that still has something to do
  after it calls itself overflows the stack on a long list; `lint` names it.
- `Id.run do` with `for` translates too, but a proof has to take apart what
  `do` makes of it. Not for a function that you will prove something about.
- Prefer small functions with a name to one long one: a spec can name them,
  and `simp only [name]` opens one at a time.
- A step of a workflow or a state machine is one function from a state and an
  event to `Except Error State`.

## Say it so that it counts

With `require-spec = "all"` each exported function needs a proved spec that
says something of its *result*.

- `step s e = .ok s' → Valid s'` assumes `step`, and holds if `step` always
  fails: it doesn't count. Match on the result instead.
- What never happens counts: `¬ (ships (step s e) ∧ refunds (step s e))`. If
  the result's type rules it out anyway, it counts and promises nothing.
- A spec counts for the functions that it names, itself or through a
  definition in `Spec.lean`. A definition in `Api.lean` isn't looked into, so
  `def workflow : Leanto.Workflow …` goes in `Spec.lean`.

```lean
namespace Till
inductive Error where
  | short
structure Drawer where
  cents : Nat
  sales : Leanto.Map String Nat

@[leanto] def pay (d : Drawer) (cents : Nat) : Except Error Drawer :=
  if cents ≤ d.cents then .ok { d with cents := d.cents - cents } else .error .short
@[leanto] def sell (d : Drawer) (item : String) (cents : Nat) : Drawer :=
  { cents := d.cents + cents, sales := d.sales.insert item (d.sales.getD item 0 + cents) }
@[leanto] def total (xs : List Nat) : Nat := xs.foldl (· + ·) 0

namespace Spec
/-- What is paid out leaves the drawer. -/
def payTakes : Prop :=
  ∀ d cents, match pay d cents with
    | .ok d' => d'.cents + cents = d.cents
    | .error _ => d.cents < cents
/-- A sale is added to the item's own total, and to no other's. -/
def sellAdds : Prop :=
  ∀ d item cents, d.sales.Sorted →
    (sell d item cents).sales.getD item 0 = d.sales.getD item 0 + cents ∧
    ∀ other, other ≠ item → (sell d item cents).sales.getD other 0 = d.sales.getD other 0
def totalAppend : Prop := ∀ a b, total (a ++ b) = total a + total b
end Spec

theorem payTakes : Spec.payTakes := by
  intro d cents
  by_cases h : cents ≤ d.cents <;> simp [pay, h] <;> omega
theorem sellAdds : Spec.sellAdds := by
  intro d item cents h
  exact ⟨Leanto.Map.getD_insert_self h .., fun other ho => Leanto.Map.getD_insert_other h _ ho⟩
/-- A fold from `n` is `n` and the fold from 0: what most proofs about a fold start with. -/
theorem foldl_add (xs : List Nat) (n : Nat) : xs.foldl (· + ·) n = n + xs.foldl (· + ·) 0 := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, ih (0 + x)]; omega
theorem totalAppend : Spec.totalAppend := by
  intro a b
  simp only [total, List.foldl_append]
  rw [foldl_add]
end Till
```

The tactics that do most of the work: `simp only [f]` to open a function,
`by_cases` on an `if`'s condition, `split` for a `match`, `omega` for `Nat` and `Int` arithmetic,
`induction … generalizing` for a fold's start value, `cases` on an inductive.

## Maps and sets

`Leanto.Map α β` and `Leanto.Set α` are trees in key order. Keys: `Nat`,
`Int`, `String`, and what has a `Leanto.Key`. `{}` is the empty one. They have
`Repr`, `BEq`, `DecidableEq`, `Hashable` and JSON, so a structure with one can
derive them. `==` compares entries; `=` compares trees, and two maps with the
same entries can be different trees: state a spec with `get?` or `toList`. A
machine's state with a map in it derives `DecidableEq`, not `BEq`.

Most lemmas about a map need `m.Sorted`. Every map that these functions make
has it: carry it as an invariant of the state. A `Set` has it inside.

| Operation | Lemma, with `h : m.Sorted` |
| --- | --- |
| to have `Sorted` | `Map.empty_sorted`, `Map.sorted_insert h k v`, `Map.ofList_sorted es` |
| `get?` of the empty map | `Map.get?_empty`, `Map.getD_empty`, `Map.contains_empty` |
| `get?` after `insert` | `Map.get?_insert h`, `Map.get?_insert_self h`, `Map.get?_insert_other h` |
| `getD` after `insert` | `Map.getD_insert_self h`, `Map.getD_insert_other h` |
| `get?` and `toList` | `Map.get?_eq_some_iff h`, `Map.get?_eq_none_iff h`, `Map.toList_insert h` |
| `contains` | `Map.contains_iff h`, `Map.mem_insert` (of `keys`) |
| sets: `∈` | `Set.mem_insert`, `Set.mem_ofList`, `Set.mem_union`, `Set.mem_diff`, `Set.mem_filter`, `Set.not_mem_empty` |
| sets: `contains`, `any` | `Set.contains_iff`, `Set.any_iff` |

All are in the namespace `Leanto`. There is no lemma about `erase` yet.
