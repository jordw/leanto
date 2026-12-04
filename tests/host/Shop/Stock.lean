import Leanto.Explore

/-!
# Stock reservations, explored

What a host project writes to explore its own state machine with
`lake exe leanto explore Shop.Stock`. Orders for the same item are handled
concurrently, each in two steps: check that enough stock is left, then
take it. Two orders can both pass the check before either takes the
stock: the seeded bug, a check-then-act race. `Nat` subtraction stops at
0, so the stock never goes negative; the bug shows as more units sold than
there were.

`ordersAtomic` checks and takes in one step and has no such run. Its
orders are interchangeable, so it explores one state per multiset of
order phases (`canon`, symmetry reduction).
-/

namespace Shop.Stock

/-- The bounds: `--stock`, `--orders`, `--qty` on the command line. -/
structure Config where
  /-- units in stock at the start -/
  stock : Nat := 3
  /-- concurrent orders -/
  orders : Nat := 2
  /-- units each order wants -/
  qty : Nat := 2

inductive Phase where
  | waiting
  | checked
  | shipped
  | rejected
  deriving BEq, Hashable, Repr

def Phase.rank : Phase → Nat
  | .waiting => 0 | .checked => 1 | .shipped => 2 | .rejected => 3

structure State where
  stock : Nat
  sold : Nat
  orders : List Phase
  deriving BEq, Hashable, Repr

inductive Action where
  | check (order : Nat)
  | take (order : Nat)
  | checkAndTake (order : Nat)
  deriving Repr

def State.init (cfg : Config) : State :=
  { stock := cfg.stock, sold := 0, orders := List.replicate cfg.orders .waiting }

def State.setPhase (s : State) (i : Nat) (p : Phase) : State :=
  { s with orders := s.orders.set i p }

/-- The orders that can move: a waiting one can be checked, a checked one
can take its stock. -/
def actions (s : State) : List Action :=
  s.orders.zipIdx.flatMap fun (p, i) =>
    match p with
    | .waiting => [.check i]
    | .checked => [.take i]
    | _ => []

def step (cfg : Config) (s : State) : Action → State
  | .check i => s.setPhase i (if s.stock ≥ cfg.qty then .checked else .rejected)
  -- BUG: the stock may have been taken since this order's check
  | .take i => { s.setPhase i .shipped with stock := s.stock - cfg.qty, sold := s.sold + cfg.qty }
  | .checkAndTake i =>
    if s.stock ≥ cfg.qty then { s.setPhase i .shipped with stock := s.stock - cfg.qty, sold := s.sold + cfg.qty }
    else s.setPhase i .rejected

def properties (cfg : Config) : List (Leanto.Explore.Check State Action) := [
  .invariant "noOversell" (fun s => s.sold ≤ cfg.stock) "never sells more units than were in stock",
  .invariant "conservation" (fun s => s.stock + s.sold == cfg.stock) "every unit is in stock or sold",
  .transition "soldGrows" (fun s _ s' => s.sold ≤ s'.sold) "units sold are never returned",
  .reachable "someShipped" (fun s => s.orders.contains .shipped) "an order can ship"]

/-- orders checked, then taken, concurrently (seeded check-then-act race) -/
@[leanto_explore] def orders (cfg : Config) : Leanto.Explore.Spec State Action where
  init := [State.init cfg]
  actions := actions
  step := step cfg
  properties := properties cfg

/-- orders checked and taken in one step, one state per multiset of phases -/
@[leanto_explore] def ordersAtomic (cfg : Config) : Leanto.Explore.Spec State Action where
  name := "orders-atomic"
  init := [State.init cfg]
  actions s := s.orders.zipIdx.filterMap fun (p, i) => if p == .waiting then some (.checkAndTake i) else none
  step := step cfg
  properties := properties cfg
  canon s := { s with orders := s.orders.mergeSort (·.rank ≤ ·.rank) }

end Shop.Stock
