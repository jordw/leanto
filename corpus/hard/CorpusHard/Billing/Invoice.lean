import Leanto
import Leanto.Small.Lib

/-! # Billing: invoice totals (hard corpus, program 2)

An invoice is a list of lines. Each line has a SKU, a unit price in cents, a
quantity, and a tax class (`"standard"`, `"reduced"` or `"zero"`). Totals are
computed in the order a tax office expects:

1. each line's gross is `unit * qty`;
2. a percentage discount on the line (basis points, rounded half-up) and then a
   fixed discount, capped so the line never goes negative;
3. the line's tax at the jurisdiction's rate for its class, in basis points.

The rounding that matters is *where* tax is rounded. An invoice may round tax
per line (each line's tax is a whole cent) or once on the sum of its taxable
amounts. The two differ by a few cents on a large invoice, and a product
chooses one. Both are computed here, and the difference is reported.

Rates live in a `Map` keyed by jurisdiction code, so their iteration order
is the key order in every language. A jurisdiction with no table is an error,
not a zero rate.
-/

namespace Invoice

open Leanto (Map Set)

/-- The tax classes. -/
inductive TaxClass where
  | standard
  | reduced
  | zero
  deriving DecidableEq, Repr

/-- The tax class a configuration name stands for. -/
def TaxClass.ofName : String → Option TaxClass
  | "standard" => some .standard
  | "reduced" => some .reduced
  | "zero" => some .zero
  | _ => none

/-- A rate table: basis points per class, for one jurisdiction. -/
structure Rates where
  standardBp : Nat
  reducedBp : Nat
  deriving Repr

/-- The rate of a class in a rate table. -/
def Rates.of (r : Rates) : TaxClass → Nat
  | .standard => r.standardBp
  | .reduced => r.reducedBp
  | .zero => 0

/-- The rate tables, by jurisdiction code. -/
def tables : Map String Rates :=
  Map.ofList ([
    ("AU", ⟨1000, 500⟩),
    ("DE", ⟨1900, 700⟩),
    ("GB", ⟨2000, 500⟩),
    ("NZ", ⟨1500, 1500⟩),
    ("US-CA", ⟨725, 0⟩)
  ] : List (String × Rates))

/-- A jurisdiction's rate for a class, if there is a table for it. -/
@[leanto] def rateFor (jurisdiction tax : String) : Option Nat := do
  let cls ← TaxClass.ofName tax
  let table ← tables.get? jurisdiction
  pure (table.of cls)

/-! ## Discounts -/

/-- `n` times `bp` basis points, rounded half-up to a whole cent. -/
def bpOf (n bp : Nat) : Nat :=
  (n * bp + 5000) / 10000

/-- A line's discount: a percentage (basis points) of the gross, then a fixed
amount, never more than what is left. Returns the discounted amount. -/
def discounted (gross pctBp fixedCents : Nat) : Nat :=
  let afterPct := gross - min gross (bpOf gross pctBp)
  afterPct - min afterPct fixedCents

/-! ## Lines and totals -/

/-- An invoice line, as a customer sees it. -/
structure Line where
  sku : String
  unitCents : Nat
  qty : Nat
  taxClass : TaxClass
  pctOffBp : Nat
  fixedOffCents : Nat
  deriving Repr

/-- A line's net amount (before tax), after its discounts. -/
def Line.net (l : Line) : Nat :=
  discounted (l.unitCents * l.qty) l.pctOffBp l.fixedOffCents

/-- A line's tax, rounded to whole cents, at a rate in basis points. -/
def lineTax (net rateBp : Nat) : Nat := bpOf net rateBp

/-- The totals of an invoice under the two rounding rules. -/
structure Totals where
  net : Nat
  taxPerLine : Nat
  taxPerInvoice : Nat
  deriving Repr

/-- The tax of each line under a jurisdiction, and the invoice tax on the
summed taxable amounts. -/
def computeTotals (jurisdiction : String) (lines : List Line) : Option Totals := do
  let table ← tables.get? jurisdiction
  let nets := lines.map (fun l => (l.net, table.of l.taxClass))
  let net := nets.foldl (fun acc p => acc + p.1) 0
  let perLine := nets.foldl (fun acc p => acc + lineTax p.1 p.2) 0
  -- the invoice rounds once per rate: sum the taxable amounts of each rate
  let rates := (nets.map (·.2)).eraseDups
  let perInvoice := rates.foldl (fun acc r =>
    acc + bpOf (nets.foldl (fun s p => if p.2 == r then s + p.1 else s) 0) r) 0
  pure { net, taxPerLine := perLine, taxPerInvoice := perInvoice }

/-- An invoice line from its wire form (SKU, unit cents, quantity, tax class
name, percentage off in basis points, fixed off in cents). `none` if the tax
class is unknown. -/
def mkLine (s : String) (u q : Nat) (c : String) (p f : Nat) : Option Line :=
  (TaxClass.ofName c).map fun cls => { sku := s, unitCents := u, qty := q, taxClass := cls, pctOffBp := p, fixedOffCents := f }

/-- The lines of a wire-form invoice, or none if any line is malformed. -/
def mkLines (wire : List (String × Nat × Nat × String × Nat × Nat)) : Option (List Line) :=
  let ls := wire.filterMap fun (s, u, q, c, p, f) => mkLine s u q c p f
  if ls.length != wire.length then none else some ls

/-- The payable total under per-line tax rounding. -/
@[leanto] def totalPerLine (jurisdiction : String) (lines : List (String × Nat × Nat × String × Nat × Nat)) : Option Nat := do
  let ls ← mkLines lines
  let t ← computeTotals jurisdiction ls
  pure (t.net + t.taxPerLine)

/-- The payable total under per-invoice tax rounding. -/
@[leanto] def totalPerInvoice (jurisdiction : String) (lines : List (String × Nat × Nat × String × Nat × Nat)) : Option Nat := do
  let ls ← mkLines lines
  let t ← computeTotals jurisdiction ls
  pure (t.net + t.taxPerInvoice)

/-- The difference between the two rounding rules, in cents, as a signed
amount (per-line minus per-invoice). -/
@[leanto] def roundingGap (jurisdiction : String) (lines : List (String × Nat × Nat × String × Nat × Nat)) : Option Int := do
  let a ← totalPerLine jurisdiction lines
  let b ← totalPerInvoice jurisdiction lines
  pure ((a : Int) - (b : Int))

/-! ## Checks -/

/-- A line's percentage discount must not exceed 100% and its quantity must be
positive; the error names the first bad SKU. -/
def checkLine (l : Line) : Except String Line :=
  if l.qty == 0 then .error s!"{l.sku}: quantity is zero"
  else if l.pctOffBp > 10000 then .error s!"{l.sku}: discount above 100%"
  else .ok l

/-- `total` and the net of every line, up to the first line that isn't valid. -/
def checkedNetFrom (total : Nat) : List (String × Nat × Nat × String × Nat × Nat) → Except String Nat
  | [] => .ok total
  | (s, u, q, c, p, f) :: rest => do
    let some l := mkLine s u q c p f | throw s!"{s}: unknown tax class {c}"
    let l ← checkLine l
    checkedNetFrom (total + l.net) rest

/-- The net total of an invoice, if every line is valid. -/
@[leanto] def checkedNet (lines : List (String × Nat × Nat × String × Nat × Nat)) : Except String Nat :=
  checkedNetFrom 0 lines

/-! ## Rounding helpers exposed to hosts -/

/-- The tax on `net` cents in a jurisdiction's class, rounded per line. -/
@[leanto] def taxOn (jurisdiction tax : String) (net : Nat) : Option Nat :=
  (rateFor jurisdiction tax).map (lineTax net ·)

/-- Whether a jurisdiction has a rate table. -/
@[leanto] def known (jurisdiction : String) : Bool :=
  (tables.get? jurisdiction).isSome

/-- The number of rate tables in the rates `Map`. -/
@[leanto] def tableCount : Nat := tables.size

/-- The first jurisdiction code (in key order) whose standard rate is at
least `bp`, or none. -/
@[leanto] def firstAtLeast (bp : Nat) : Option String :=
  (tables.toList.find? (fun p => p.2.standardBp ≥ bp)).map (·.1)

end Invoice
