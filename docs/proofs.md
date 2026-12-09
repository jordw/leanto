# Proving business rules: a cookbook

Specs (`logic/Specs/`) say what your rules promise; proofs (`logic/Proofs/`)
show Lean that they hold. Most proofs about prices, limits and lists are a
few lines of the same tactics. The examples use the rules `leanto init`
writes in `logic/Logic.lean` (`discounted`, `subtotal`), and these:

```lean
def freeShippingCents : Nat := 5000

def shipping (cents : Nat) : Nat :=
  if cents ≥ freeShippingCents then 0 else 499

def totalQty : List LineItem → Nat
  | [] => 0
  | i :: is => i.qty + totalQty is
```

In VS Code with the "Lean 4" extension, the infoview shows the goal that
remains at the cursor.

## The tactics you need

| Tactic | Does |
|---|---|
| `intro x y` | names the goal's `∀ x y,` (and `→`) so you can use them |
| `unfold f` / `simp only [f]` | replaces `f` by its definition and does nothing more |
| `simp [f]` | the same, then simplifies with Lean's lemmas (`min 10 100` becomes `10`, `[] ++ l` becomes `l`) |
| `split` | splits an `if` or `match` in the goal into one goal per branch |
| `omega` | finishes goals made of `+`, `-`, `*`/`/`/`%` by a literal, `<`, `≤`, `=` over `Nat` and `Int` |
| `induction xs with` … | proves a goal about every list: prove it for `[]`, then for `i :: is` assuming it for `is` |

`omega` is the workhorse: unfold your definitions until the goal is
arithmetic, then call it. `<;>` runs the next tactic on every goal.

```lean
theorem shippingAtMost : ∀ cents, shipping cents ≤ 499 := by
  intro cents
  simp only [shipping]
  split <;> omega

theorem totalQtyAppend : ∀ a b, totalQty (a ++ b) = totalQty a + totalQty b := by
  intro a b
  induction a with
  | nil => simp [totalQty]
  | cons i is ih => simp [totalQty, ih]; omega
```

## Constants: unfold them too

`omega` treats anything it does not understand as an unknown number,
and that includes a constant until you unfold it:

```lean
theorem freeAbove : ∀ cents, cents ≥ 6000 → shipping cents = 0 := by
  intro cents h
  unfold shipping freeShippingCents   -- without freeShippingCents, omega fails
  split <;> omega
```

## `simp` or `simp only`

`simp only [discounted]` unfolds and stops. So `min percent 100` at
`percent = 10` stays `min 10 100`, which `omega` cannot multiply by
(`c := ↑cents * ↑(min 10 100)` in its message). `simp [discounted]` also
computes `min 10 100 = 10`. Start with `simp [defs]`; use `simp only` (or
`unfold`) when `simp` rewrites the goal into something you do not
recognize, or before `split`.

## Reading `omega`'s "possible counterexample"

When `omega` fails, it lists the constraints it could not rule out. They
use names it introduces (`a`, `b`, …), and a `where` clause says what each
name stands for. Two kinds of failure look alike:

- an **atom** in the `where` list that should not be there (`b :=
  ↑freeShippingCents`, `↑(min 10 100)`, a function call): unfold or `simp`
  it and try again;
- only your variables and arithmetic: the constraints may describe a real
  counterexample, and your spec may be false. Find numbers that satisfy
  them.

## Is my spec false?

Suppose a tester writes the spec "10% off is at most 90% of the price":

```lean
theorem tenOff : ∀ cents, discounted cents 10 * 10 ≤ cents * 9 := by
  intro cents
  simp [discounted]
  omega
```

`omega` fails with `1 ≤ a - 10*b ≤ 9` where `a := ↑cents` and `b := ↑(cents
* 10) / 100`: a price that is not a multiple of 10. Before trying more
tactics, evaluate the rule on small inputs (`#eval` prints in the
infoview):

```lean
#eval discounted 5 10                    -- 5: 10% of 5 cents rounds down to 0
#eval (List.range 20).filter fun c => ¬ (discounted c 10 * 10 ≤ c * 9)
-- [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19]
example : ¬ (discounted 5 10 * 10 ≤ 5 * 9) := by decide   -- the spec is false at 5
```

`decide` proves (or refutes) a statement without variables by computing
it. Here the rule is right: the discount rounds down, against the customer
by under a cent. The spec is too strict, so state what is true instead:

```lean
theorem tenOffClose : ∀ cents, discounted cents 10 * 10 < cents * 9 + 10 := by
  intro cents
  simp [discounted]
  omega
```

If instead the rule is wrong, fix `Logic.lean` and regenerate. If you
weaken a spec to make a proof go through, say so in its docstring, because
reviewers read specs, not proofs.

More: [guide.md](guide.md#proving-things-about-your-code) (definitions with `let`),
[Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/).
