import Leanto

/-! # Money: allocating an amount across parties (hard corpus, program 23)

A payout, a bill or a revenue share is one amount divided among several parties
by weight: a fee shared by three partners in ratio 2 : 1 : 1, a refund split
across the items it covers. The parts must add up to the whole, to the cent, so
that no cent is created or lost. The method is the largest-remainder method:

1. each party gets the floor of its exact share, `total * weight / W`;
2. the cents left over (fewer than the number of parties) go one each to the
   parties with the largest remainders, the earlier party winning a tie.

Business rules:

* **The sum is exact.** The parts always add up to `total`; a check in
  `sumsToTotal` states it, and the allocation is refused (`none`) rather than
  returned short.
* **Weights are whole and non-negative,** and their sum must be positive: a
  zero total weight has no shares, so it is refused, not split evenly.
* **Ties keep the order of the parties.** The party listed first gets the spare
  cent, so the same input always gives the same parts.
* **Named parties keep their names in order** (`splitNamed`), so the payout
  file lists each partner once and in the order of the agreement.

Weights, totals and parts are `Nat` cents or units; there are no fractions.
-/

namespace Allocate

/-- A party's exact share and its remainder over the weight sum, before the
spare cents are given out. -/
structure Share where
  index : Nat
  floor : Nat
  rest : Nat
  deriving Repr

/-- The sum of a list of naturals. -/
def sumNat (xs : List Nat) : Nat := xs.foldl (· + ·) 0

/-- Whether share `a` ranks above share `b` for a spare cent: a larger remainder
wins, and on a tie the lower index (the party listed first) wins. -/
def ranksAbove (a b : Share) : Bool :=
  a.rest > b.rest || (a.rest == b.rest && a.index < b.index)

/-- Inserts a share into a list sorted by `ranksAbove`, after every share that
ranks above it. -/
def insertShare (x : Share) : List Share → List Share
  | [] => [x]
  | y :: ys => if ranksAbove y x then y :: insertShare x ys else x :: y :: ys

/-- Stable insertion sort of shares, best first. -/
def sortShares : List Share → List Share
  | [] => []
  | x :: xs => insertShare x (sortShares xs)

/-- The shares of a total over weights: each party's floor and remainder. The
weight sum must be positive; callers check it. -/
def sharesOf (total : Nat) (weights : List Nat) (w : Nat) : List Share :=
  (List.range weights.length).zipWith (fun i wt =>
    { index := i, floor := total * wt / w, rest := total * wt % w }) weights

/-- The parts, by party index: the floor, plus one for each of the `spare` best
remainders. -/
def partsOf (shares : List Share) (spare : Nat) : List Nat :=
  let winners := ((sortShares shares).take spare).map (·.index)
  (shares.map fun s => s.floor + (if winners.contains s.index then 1 else 0))

/-- Splits `total` by weights, the largest-remainder way. `none` if there are no
weights, a weight sum of zero, or the parts would not add up to the total. -/
@[leanto] def split (total : Nat) (weights : List Nat) : Option (List Nat) :=
  let w := sumNat weights
  if weights.isEmpty || w == 0 then none
  else
    let shares := sharesOf total weights w
    let spare := total - sumNat (shares.map (·.floor))
    let parts := partsOf shares spare
    if sumNat parts == total then some parts else none

/-- Splits `total` among named parties by their weights, keeping each name in
the order of the list. -/
@[leanto] def splitNamed (total : Nat) (parties : List (String × Nat)) : Option (List (String × Nat)) := do
  let parts ← split total (parties.map (·.2))
  pure ((parties.map (·.1)).zip parts)

/-- Whether a split of `total` over `weights` gives parts that sum to `total`.
A host asserts this on every payout file it writes. -/
@[leanto] def sumsToTotal (total : Nat) (weights : List Nat) : Bool :=
  match split total weights with
  | some parts => sumNat parts == total
  | none => false

/-- The spare cents a split hands out: `total` minus the sum of the floors. -/
@[leanto] def spareCents (total : Nat) (weights : List Nat) : Option Nat :=
  let w := sumNat weights
  if weights.isEmpty || w == 0 then none
  else some (total - sumNat ((sharesOf total weights w).map (·.floor)))

/-- The number of parties who receive one extra cent. -/
@[leanto] def extraRecipients (total : Nat) (weights : List Nat) : Option Nat :=
  spareCents total weights

/-- The share of one party, in basis points of the total, rounded down. `none`
when the weights sum to zero or the index is out of range. -/
@[leanto] def shareBp (weights : List Nat) (index : Nat) : Option Nat :=
  let w := sumNat weights
  match weights[index]? with
  | none => none
  | some wt => if w == 0 then none else some (wt * 10000 / w)

/-- The weights as basis points of their sum, one per party, rounded down: a
quick view for the partner dashboard (the parts may differ by a cent). -/
@[leanto] def sharesBp (weights : List Nat) : Option (List Nat) :=
  let w := sumNat weights
  if weights.isEmpty || w == 0 then none
  else some (weights.map fun wt => wt * 10000 / w)

/-- The largest part of a split, if the split exists. -/
@[leanto] def largestPart (total : Nat) (weights : List Nat) : Option Nat := do
  let parts ← split total weights
  pure (parts.foldl max 0)

/-- The smallest part of a split, if the split exists. -/
@[leanto] def smallestPart (total : Nat) (weights : List Nat) : Option Nat := do
  let parts ← split total weights
  match parts with
  | [] => none
  | p :: ps => pure (ps.foldl min p)

/-- How far a split is from an equal split, in cents: the largest part minus the
smallest. Zero when the weights are all equal and divide the total. -/
@[leanto] def spread (total : Nat) (weights : List Nat) : Option Nat := do
  let hi ← largestPart total weights
  let lo ← smallestPart total weights
  pure (hi - lo)

/-- Splits a total in equal parts among `n` parties (`n` must be positive). -/
@[leanto] def equal (total n : Nat) : Option (List Nat) :=
  split total (List.replicate n 1)

end Allocate
