import Leanto

/-! # Machine: the order lifecycle with an audit trail (hard corpus, program 8)

An order moves through a fixed set of states as events arrive from the
storefront, the payment provider and the warehouse. The lifecycle is a
business contract: a transition not in the table is refused, and the refusal
is recorded, not silently ignored.

States: `draft`, `placed`, `paid`, `packed`, `shipped`, `delivered`,
`cancelled`, `refunded`. Events: `place`, `pay`, `pack`, `ship`, `deliver`,
`cancel`, `refund`, `dispute`.

The transition table (state, event) → state:

| from \ event | place | pay | pack | ship | deliver | cancel | refund |
|---|---|---|---|---|---|---|---|
| draft | placed | | | | | cancelled | |
| placed | | paid | | | | cancelled | |
| paid | | | packed | | | cancelled | refunded |
| packed | | | | shipped | | | refunded |
| shipped | | | | | delivered | | |
| delivered | | | | | | | refunded |

A `dispute` is allowed after payment and before a refund, and freezes the
order: no event moves a disputed order except a refund. A cancelled or
refunded order is terminal.

The audit trail records every event, accepted or refused, with the state
before and after. Customer care reads it, so it must say what happened, in the
order it happened. The rules are implemented twice on purpose: `transition`
is the table, and the audit is written from the same function, so a line in the
trail cannot disagree with the state it reports.
-/

namespace Order

/-- The order states. -/
inductive State where
  | draft
  | placed
  | paid
  | packed
  | shipped
  | delivered
  | cancelled
  | refunded
  | disputed
  deriving DecidableEq, Repr

/-- The events the storefront, payments and the warehouse send. -/
inductive Event where
  | place
  | pay
  | pack
  | ship
  | deliver
  | cancel
  | refund
  | dispute
  deriving DecidableEq, Repr

/-- The name a state has in statements and in the audit trail. -/
def State.name : State → String
  | .draft => "draft"
  | .placed => "placed"
  | .paid => "paid"
  | .packed => "packed"
  | .shipped => "shipped"
  | .delivered => "delivered"
  | .cancelled => "cancelled"
  | .refunded => "refunded"
  | .disputed => "disputed"

/-- The name an event has on the wire. -/
def Event.name : Event → String
  | .place => "place"
  | .pay => "pay"
  | .pack => "pack"
  | .ship => "ship"
  | .deliver => "deliver"
  | .cancel => "cancel"
  | .refund => "refund"
  | .dispute => "dispute"

/-- The event a wire name stands for. -/
def Event.ofName : String → Option Event
  | "place" => some .place
  | "pay" => some .pay
  | "pack" => some .pack
  | "ship" => some .ship
  | "deliver" => some .deliver
  | "cancel" => some .cancel
  | "refund" => some .refund
  | "dispute" => some .dispute
  | _ => none

/-- The state a state name stands for. -/
def State.ofName : String → Option State
  | "draft" => some .draft
  | "placed" => some .placed
  | "paid" => some .paid
  | "packed" => some .packed
  | "shipped" => some .shipped
  | "delivered" => some .delivered
  | "cancelled" => some .cancelled
  | "refunded" => some .refunded
  | "disputed" => some .disputed
  | _ => none

/-- The transition table. `none` means the event is refused in that state. -/
def transition : State → Event → Option State
  | .draft, .place => some .placed
  | .draft, .cancel => some .cancelled
  | .placed, .pay => some .paid
  | .placed, .cancel => some .cancelled
  | .paid, .pack => some .packed
  | .paid, .cancel => some .cancelled
  | .paid, .refund => some .refunded
  | .paid, .dispute => some .disputed
  | .packed, .ship => some .shipped
  | .packed, .refund => some .refunded
  | .packed, .dispute => some .disputed
  | .shipped, .deliver => some .delivered
  | .shipped, .dispute => some .disputed
  | .delivered, .refund => some .refunded
  | .delivered, .dispute => some .disputed
  | .disputed, .refund => some .refunded
  | _, _ => none

/-- Whether a state is terminal: no event moves it. -/
def State.terminal : State → Bool
  | .cancelled => true
  | .refunded => true
  | _ => false

/-- One line of the audit trail. -/
structure Entry where
  event : String
  before : State
  after : Option State
  deriving Repr

/-- The text of an audit entry, as customer care reads it. -/
def Entry.line (e : Entry) : String :=
  match e.after with
  | some s => s!"{e.event}: {e.before.name} -> {s.name}"
  | none => s!"{e.event}: refused in {e.before.name}"

/-- Applies one event to a state and records it in the trail. A refused event
keeps the state. -/
def applyEvent (s : State) (raw : String) : State × Entry :=
  match Event.ofName raw with
  | none => (s, { event := raw, before := s, after := none })
  | some ev =>
    match transition s ev with
    | some s' => (s', { event := raw, before := s, after := some s' })
    | none => (s, { event := raw, before := s, after := none })

/-- Runs a list of events from a state, returning the final state and the
trail (in order). -/
def runFrom (s : State) : List String → State × List Entry
  | [] => (s, [])
  | e :: es =>
    let (s', entry) := applyEvent s e
    let (final, rest) := runFrom s' es
    (final, entry :: rest)

/-- The final state's name after the events, from a new order. -/
@[leanto] def replay (events : List String) : String :=
  (runFrom .draft events).1.name

/-- The audit trail after the events, one line each. -/
@[leanto] def auditLines (events : List String) : List String :=
  (runFrom .draft events).2.map Entry.line

/-- The number of events the order refused. -/
@[leanto] def refusedCount (events : List String) : Nat :=
  ((runFrom .draft events).2.filter (fun e => e.after.isNone)).length

/-- Whether an order that starts from `start` accepts the event `ev`. -/
@[leanto] def accepts (start ev : String) : Bool :=
  match State.ofName start, Event.ofName ev with
  | some s, some e => (transition s e).isSome
  | _, _ => false

/-- The state after `start` takes the event, by name. `none` if refused, or a
name is unknown. -/
@[leanto] def next (start ev : String) : Option String :=
  match State.ofName start, Event.ofName ev with
  | some s, some e => (transition s e).map State.name
  | _, _ => none

/-- Whether a state name is terminal. Unknown names are not terminal. -/
@[leanto] def isTerminal (start : String) : Bool :=
  match State.ofName start with
  | some s => s.terminal
  | none => false

/-- The number of events an order in `start` can still take, counting the
events that are accepted in that state (one step deep). -/
@[leanto] def openEvents (start : String) : Nat :=
  match State.ofName start with
  | none => 0
  | some s =>
    let all := [Event.place, .pay, .pack, .ship, .deliver, .cancel, .refund, .dispute]
    (all.filter (fun e => (transition s e).isSome)).length

/-- Whether a trail ends in a terminal state. -/
@[leanto] def endsTerminal (events : List String) : Bool :=
  (runFrom .draft events).1.terminal

/-- The state an order reaches after a dispute and a refund, starting from
`start`. A refused dispute leaves the order where it was. -/
@[leanto] def disputeThenRefund (start : String) : Option String :=
  match State.ofName start with
  | none => none
  | some s =>
    let (afterDispute, _) := applyEvent s "dispute"
    let (afterRefund, _) := applyEvent afterDispute "refund"
    some afterRefund.name

end Order
