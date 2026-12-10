import Leanto

/-! # Inventory: reservations and lot allocation (hard corpus, program 5)

Stock sits in lots. Each lot has an identifier, a quantity on hand, and an
expiry day. A customer order reserves units from lots; the allocation rules are
a business decision, and they are these:

* **Expired lots are never allocated.** A lot whose expiry day is before the
  day of the reservation is skipped, and its quantity is reported as expired
  stock, not as available.
* **First expiring, first out.** Among the live lots, the earliest expiry is
  allocated first; ties keep the order in which the lots were received.
* **All or nothing.** An order that cannot be filled in full reserves nothing.
  A partial fill is never made silently: the shortage is reported instead.
* **Holds.** A reservation can be held (for a cart) until a day. A hold past
  its day is released, so its units return to the pool.

Days are counted as `Nat` day numbers (days since an epoch the warehouse
chooses). A lot is a tuple (lot id, quantity, expiry day).
-/

namespace Reserve

/-- A lot of stock. -/
structure Lot where
  id : String
  qty : Nat
  expiry : Nat
  deriving Repr

/-- Whether `a` should come before `b` in allocation order: the earlier expiry
first, and the lot received first (the earlier in the list) on a tie. -/
def before (a b : Lot) : Bool :=
  a.expiry < b.expiry

/-- Inserts a lot into a list sorted by `before`, after any lot it ties with,
so that ties keep their order of receipt. -/
def insertLot (x : Lot) : List Lot → List Lot
  | [] => [x]
  | y :: ys => if before x y then x :: y :: ys else y :: insertLot x ys

/-- Stable insertion sort by expiry. -/
def sortByExpiry : List Lot → List Lot
  | [] => []
  | x :: xs => insertLot x (sortByExpiry xs)

/-- Builds lots from wire rows (id, quantity, expiry). -/
def lotsOf (rows : List (String × Nat × Nat)) : List Lot :=
  rows.map fun (i, q, e) => { id := i, qty := q, expiry := e }

/-- The lots still usable on `today` (not expired). -/
def live (today : Nat) (lots : List Lot) : List Lot :=
  lots.filter fun l => today ≤ l.expiry

/-- Takes `need` units from the sorted lots, in order. Returns the allocation
(lot id, units) for the lots used, and the units still needed. -/
def take : Nat → List Lot → List (String × Nat) × Nat
  | need, [] => ([], need)
  | 0, _ => ([], 0)
  | need, l :: ls =>
    let used := min need l.qty
    let (rest, short) := take (need - used) ls
    if used == 0 then (rest, short) else ((l.id, used) :: rest, short)

/-- Allocates `need` units for a reservation made on `today`, first expiring
first, all or nothing. `none` if there is not enough usable stock or `need` is
zero. -/
@[leanto] def allocate (rows : List (String × Nat × Nat)) (need today : Nat) : Option (List (String × Nat)) :=
  if need == 0 then none
  else
    let (alloc, short) := take need (sortByExpiry (live today (lotsOf rows)))
    if short == 0 then some alloc else none

/-- The units that cannot be allocated for `need` on `today`: the shortage.
Zero when the order fills. -/
@[leanto] def shortage (rows : List (String × Nat × Nat)) (need today : Nat) : Nat :=
  (take need (sortByExpiry (live today (lotsOf rows)))).2

/-- The quantity in lots that expired before `today`. -/
@[leanto] def expiredQty (rows : List (String × Nat × Nat)) (today : Nat) : Nat :=
  ((lotsOf rows).filter fun l => l.expiry < today).foldl (fun acc l => acc + l.qty) 0

/-- The units usable on `today`: live stock, minus what is held. Holds are
(lot id, units, until day); a hold past its day is released. -/
@[leanto] def available (rows : List (String × Nat × Nat)) (holds : List (String × Nat × Nat)) (today : Nat) : Nat :=
  let usable := (live today (lotsOf rows)).foldl (fun acc l => acc + l.qty) 0
  let held := (holds.filter fun (_, _, untilDay) => today < untilDay).foldl (fun acc (_, n, _) => acc + n) 0
  usable - min usable held

/-- The reservation as a plan: the lots it would take from, and whether the
order fills. A plan over expired lots is never produced. -/
@[leanto] def plan (rows : List (String × Nat × Nat)) (need today : Nat) : List (String × Nat) × Bool :=
  let (alloc, short) := take need (sortByExpiry (live today (lotsOf rows)))
  (alloc, short == 0)

/-- Whether a list of days is in non-decreasing order. -/
def nonDecreasing : List Nat → Bool
  | a :: b :: rest => a ≤ b && nonDecreasing (b :: rest)
  | _ => true

/-- Whether the lots of a batch are already in expiry order, which hosts check
before they post it (`sortByExpiry` gives the same order for any input). -/
@[leanto] def isSortedByExpiry (rows : List (String × Nat × Nat)) : Bool :=
  nonDecreasing ((lotsOf rows).map (·.expiry))

/-- The day a hold of `days` days placed on `today` ends. -/
@[leanto] def holdEnds (today days : Nat) : Nat := today + days

/-- The number of lots an order would touch: the length of its allocation. -/
@[leanto] def lotsTouched (rows : List (String × Nat × Nat)) (need today : Nat) : Nat :=
  match allocate rows need today with
  | some alloc => alloc.length
  | none => 0

end Reserve
