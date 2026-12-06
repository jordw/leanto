import Leanto
import Std.Data.HashMap
-- Values inside values from host code (findings #8 and #9 of
-- audit/rb/REPORT.md): the fields of structures and union values host code
-- builds are checked when it builds them, and the elements of lists,
-- options, pairs, maps and results it passes are checked where a
-- `@[leanto]` function takes them; strings in another encoding are
-- converted to UTF-8 there too
namespace Shelf.Nested

@[leanto] inductive Level where
  | low | high
  deriving BEq, Leanto.EncodeJson

@[leanto] inductive Shape where
  | circle (r : Nat)
  | tagged (label : String) (s : Shape)
  deriving Leanto.EncodeJson

@[leanto] structure Line where
  name : String
  qty : Nat
  tags : List String
  level : Level
  note : Option Nat
  slot : Fin 4
  ok : Bool
  deriving Leanto.EncodeJson

@[leanto] structure Pos where
  n : Nat
  pos : n > 0

@[leanto] def area : Shape → Nat
  | .circle r => 3 * r * r
  | .tagged _ s => area s

@[leanto] def label : Shape → String
  | .circle _ => ""
  | .tagged l _ => l

@[leanto] def areas (xs : List Shape) : Nat := xs.foldl (fun a s => a + area s) 0

@[leanto] def lineSize (l : Line) : Nat :=
  l.name.length + l.qty + l.tags.length + l.note.getD 0 + l.slot.val + (if l.ok then 1 else 0)

@[leanto] def bump (l : Line) : Line := { l with qty := l.qty + 1 }

@[leanto] def total (xs : List Nat) : Nat := xs.foldl (· + ·) 0

@[leanto] def sumOpts (xs : List (Option Int)) : Int := xs.foldl (fun a o => a + o.getD 0) 0

@[leanto] def pairSum (p : Nat × Nat) : Nat := p.1 + p.2

@[leanto] def lookup (m : Std.HashMap String Nat) (k : String) : Nat := m.getD k 0

@[leanto] def applyTwice (f : Nat → Nat) (n : Nat) : Nat := f (f n)

@[leanto] def isHigh (b : Bool) (l : Level) : Bool := b && l == .high

@[leanto] def posVal (p : Pos) : Nat := p.n

@[leanto] def mkPos (n : Nat) : Option Pos := if h : n > 0 then some ⟨n, h⟩ else none

@[leanto] def okOr (e : Except String Nat) : Nat := match e with
  | .ok n => n
  | .error s => s.length

@[leanto] def lens (xs : List String) : Nat := xs.foldl (fun a s => a + s.length) 0

/-- Calls `total` once per element (an exported function calling another):
generated code calls the unchecked body, so this stays linear. -/
@[leanto] def prefixTotals (xs : List Nat) : List Nat :=
  (List.range xs.length).map fun i => total (xs.take (i + 1))

/-- A constructor named like the structure its field holds: inside
`module Response`, `Payment` is the constructor's class (apps/refund). -/
@[leanto] structure Payment where
  cents : Nat

@[leanto] inductive Response where
  | payment (p : Payment)
  | none

@[leanto] def paid : Response → Nat
  | .payment p => p.cents
  | .none => 0

def line0 : Line := { name := "café", qty := 2, tags := ["x", "y"], level := .high, note := some 3, slot := 1, ok := true }

end Shelf.Nested
