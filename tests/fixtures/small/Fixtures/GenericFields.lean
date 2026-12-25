import Leanto
/-!
Types with parameters, each used at one type only, so that its fields are checked for that type: a check that looks into the value
must still be one that each language's type checker accepts. The loop is the guide's: what it goes round with is such a type.
-/
namespace Small.Fixtures.GenericFields

/-- A field that is the parameter itself, here a pair. -/
structure Held (α : Type) where
  value : α
  n : Nat
/-- The parameter, here an array. -/
structure Kept (α : Type) where
  value : α
/-- Here an array of arrays. -/
structure Grid (α : Type) where
  value : α
/-- Here an option of an array. -/
structure Perhaps (α : Type) where
  value : α
/-- A pair of the parameter and itself. -/
structure Twin (α : Type) where
  both : α × α
/-- A pair with the parameter on one side. -/
structure Tagged (α : Type) where
  tagged : α × Nat
/-- In a union, an option of a pair. -/
inductive Maybe (α : Type) where
  | none
  | some (both : Option (α × α))

def firstOver (limit : Nat) (cents : List Nat) : Option Nat := Id.run do
  let mut total := 0
  for c in cents do
    total := total + c
    if limit < total then return some total
  return none

@[leanto] def held (h : Held (Nat × Nat)) : Nat := h.value.1 + h.value.2 + h.n
@[leanto] def kept (k : Kept (Array Nat)) : Nat := k.value.size
@[leanto] def grid (g : Grid (Array (Array Nat))) : Nat := g.value.size
@[leanto] def perhaps (p : Perhaps (Option (Array Nat))) : Nat := match p.value with | some a => a.size | none => 0
@[leanto] def twin (t : Twin Nat) : Nat := t.both.1 + t.both.2
@[leanto] def tagged (t : Tagged String) : String := t.tagged.1 ++ toString t.tagged.2
@[leanto] def maybe (m : Maybe Nat) : Nat := match m with | .some (some (a, b)) => a + b | _ => 0

@[leanto] def report (n : Nat) : String :=
  let shown := match firstOver n [2, 3, n] with | some v => toString v | none => "-"
  "; ".intercalate [shown, toString (held ⟨(n, 2), 3⟩), toString (kept ⟨#[n, n]⟩), toString (grid ⟨#[#[n], #[]]⟩),
    toString (perhaps ⟨if n % 2 == 0 then some #[n] else none⟩), toString (twin ⟨(n, n + 1)⟩), tagged ⟨("é", n)⟩,
    toString (maybe (if n % 2 == 0 then .some (some (n, 1)) else .none))]

end Small.Fixtures.GenericFields
