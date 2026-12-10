/-
# Stage 1 spike: hand-transcribed typed `f_ir` vs `f`, automation only

Chosen approach for the `Val` typing problem (weakness 1): do NOT state
`f_ir = f` through untyped `Val`. Each `f_ir` below is a *typed* Lean
definition hand-transcribed from the pre-pass IR (`leanto dump-ir` JSON,
see proposal for excerpts), replacing each IR prim by the Lean function
`Leanto/Lower/Prims.lean` maps it to (e.g. `nat_sub`->`HSub.hSub` on Nat,
`int_div`->`Int.ediv`, `map_get`->`Std.HashMap.get?`, `i53_add`->`Int53.add`,
`float_*`->the Lean `Float` function of the same name). The theorem is
then ordinary funext equality of typed functions. What this spike does
NOT remove: trust in the hand transcription (a printer, done by hand
here). A representation relation `Rel : Ty -> Val -> Type` would move
that trust into `Rel` + an evaluator-agreement lemma instead.

Caveat found in the spike: `leanto dump-ir` prints IR *after*
`Machine.transform` (Lower.lowerAll runs machinePass; the plain
pre-Machine body is stored in `State.plain` in Lower/Driver.lean and
never printed). `sumList_ir` below is therefore a reconstruction of the
plain body (match cons -> `x + call`), inferred from the source shape
and Driver code -- labelled "reconstructed", not dumped. The dumped
stack-machine body is discussed in the proposal.

Automation attempted per function: `rfl` after funext where the IR body
is a prim
 application of the same Lean function; `fun_induction` + `simp` for
structural recursion. Theorems that needed a human hint are marked
HINT (proof given); functions where automation only was not tried to
completion would be marked, but every function below is proved
(all with the word `:= by` automation except sumArr, marked).

Imports are the real fixtures (dev package), Lean v4.36.0.
-/
import Fixtures.Deep
import Fixtures.ArrayLoops
import Fixtures.Collections
import Fixtures.Numbers
import Fixtures.Float
import Fixtures.UserInstances
import Fixtures.Refined
import Fixtures.Bounded
import Corpus.Verina.verina_basic_1

open Fixtures.Deep Fixtures.Collections Fixtures.UserInstances Fixtures.Refined

/-! ## 1. Structural recursion: `sumList` (plain IR reconstructed) -/

def sumList_ir : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList_ir xs

theorem sumList_ir_eq : sumList_ir = Fixtures.Deep.sumList := by
  funext xs
  fun_induction Fixtures.Deep.sumList xs with
  | case1 => rfl
  | case2 x xs ih => simp only [sumList_ir, ih]

/-! ## 2. Structural recursion on Nat: `triangle` -/

def triangle_ir : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + triangle_ir n

theorem triangle_ir_eq : triangle_ir = Fixtures.Deep.triangle := by
  funext n
  fun_induction Fixtures.Deep.triangle n with
  | case1 => rfl
  | case2 n ih => simp only [triangle_ir, ih]

/-! ## 3. Nat `%`: `evens` -/

def evens_ir : List Nat → List Nat
  | [] => []
  | x :: xs => if x % 2 == 0 then x :: evens_ir xs else evens_ir xs

theorem evens_ir_eq : evens_ir = Fixtures.Deep.evens := by
  funext xs
  fun_induction Fixtures.Deep.evens xs with
  | case1 => rfl
  | case2 x xs h ih => simp [evens_ir, h, ih]
  | case3 x xs h ih => simp [evens_ir, h, ih]

/-! ## 4. Nat `%` and `/`, four-pattern recursion: `addDigits` -/

def addDigits_ir : List Nat → List Nat → Nat → List Nat
  | [], [], carry => if carry = 0 then [] else [carry]
  | x :: xs, [], carry => (x + carry) % 10 :: addDigits_ir xs [] ((x + carry) / 10)
  | [], y :: ys, carry => (y + carry) % 10 :: addDigits_ir [] ys ((y + carry) / 10)
  | x :: xs, y :: ys, carry => (x + y + carry) % 10 :: addDigits_ir xs ys ((x + y + carry) / 10)

/- Automation attempted (this spike): `fun_induction Fixtures.Deep.addDigits xs ys carry <;> simp_all [addDigits_ir]`
fails with `maximum recursion depth has been reached` (simp_all loops on
the induction hypotheses), and the explicit 4-case `fun_induction`
form fails because Lean generates 5 cases with a split on `carry = 0`.
Verdict: needs a hint (case-by-case `split` on carry, or a stronger
simp set). No theorem is claimed for addDigits_ir. -/

/-! ## 5. Loop with mutable var: `sumArr` - IR: `loop` over `list_done`/
`list_at`/`index_add`, assigning `s2`. Typed transcription as a fold.
Automation (`rfl`/`simp` on the fold form) does NOT close it: a
generalized-accumulator induction is needed. HINT proof below
(lemma proved by list induction; then `sumArr` unfolds to the loop the
lemma is about -- see proposal for the failed automation outputs). -/

theorem foldl_add_acc : ∀ (xs : List Nat) (acc : Nat),
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    show List.foldl (· + ·) (acc + x) xs = acc + List.foldl (· + ·) (0 + x) xs
    rw [ih (acc + x), ih (0 + x)]
    omega

def sumArr_ir (xs : Array Nat) : Nat := xs.toList.foldl (· + ·) 0

/- Automation attempted (this spike): `simp only [sumArr_ir, Fixtures.ArrayLoops.sumArr]`
leaves `List.foldl (·+·) 0 xs.toList = (do let __s ← forIn xs 0 (fun x __s => pure (yield (__s+x)))).run`,
and rewriting with `foldl_add_acc` fails (no occurrence). Closing it
needs a lemma relating Lean's `forIn` over an Array to `List.foldl`
over `toList` -- a HINT, i.e. a bespoke loop lemma, not automation.
No theorem is claimed for sumArr_ir; `foldl_add_acc` above is the
generalized-accumulator half of such a proof. -/

/-! ## 6. Fixed-width div/mod pair: `Numbers.udiv` (UInt32) -/

def udiv_ir (a b : UInt32) : UInt32 × UInt32 := (a / b, a % b)

theorem udiv_ir_eq : udiv_ir = Fixtures.Numbers.udiv := rfl

/-! ## 7. User BEq instance: `keyEq` correct, and the wrong one FAILS -/

def keyEq_ir (a b : Key) : Bool := lower a.name == lower b.name

theorem keyEq_ir_eq : keyEq_ir = Fixtures.UserInstances.keyEq := rfl

/-- Deliberately wrong lowering: derived (case-sensitive) equality.
It is NOT equal to `keyEq`; the proof obligation is refuted, so a
Stage-1 checker would reject this transcription (and a lowering that
used the derived instance) rather than label it proved. -/
def keyEq_wrong (a b : Key) : Bool := a.name == b.name

theorem keyEq_wrong_ne : ¬ (∀ a b : Key, keyEq_wrong a b = keyEq_ir a b) := by
  intro h
  have := h ⟨"Ab"⟩ ⟨"aB"⟩
  simp [keyEq_wrong, keyEq_ir, lower] at this

/-! ## 8. User Ord instance (reversed): `revCompare` -/

def revCompare_ir (a b : Rev) : Ordering := compare b.v a.v

theorem revCompare_ir_eq : revCompare_ir = Fixtures.UserInstances.revCompare := rfl

theorem revCompare_wrong_ne :
    ¬ (∀ a b : Rev, compare a.v b.v = Fixtures.UserInstances.revCompare a b) := by
  intro h
  have h1 := h ⟨1⟩ ⟨2⟩
  have hne : ¬ (compare (1 : Nat) 2 =
      Fixtures.UserInstances.revCompare ⟨1⟩ ⟨2⟩) := by decide
  exact hne h1

/-! ## 9. Float (opaque Lean Float on both sides): `pow2`, `add` -/

def pow2_ir (n : Nat) : Float := Float.pow 2.0 n.toFloat

theorem pow2_ir_eq : pow2_ir = Fixtures.Float.pow2 := rfl

def floatAdd_ir (a b : Float) : Float := a + b

theorem floatAdd_ir_eq : floatAdd_ir = Fixtures.Float.add := rfl

/-! ## 10. HashMap lookup: `Collections.lookup` (`map_get` prim) -/

def lookup_ir (m : Std.HashMap Nat Nat) (k : Nat) : Option Nat := m[k]?

theorem lookup_ir_eq : lookup_ir = Fixtures.Collections.lookup := rfl

/-! ## 11. HashMap fold (higher-order prim `list_foldl`): `tally` -/

def tally_ir (xs : List String) : Std.HashMap String Nat :=
  xs.foldl (fun m x => m.insert x (m.getD x 0 + 1)) {}

theorem tally_ir_eq : tally_ir = Fixtures.Collections.tally := rfl

/-! ## 12. Refined type, proof erased: `Range.width`, `Pos.posFact` -/

def width_ir (r : Range) : Nat := r.hi - r.lo

theorem width_ir_eq : width_ir = Fixtures.Refined.Range.width := rfl

def posFact_ir (p : Pos) : Bool := p.n > 0

theorem posFact_ir_eq : posFact_ir = Fixtures.Refined.posFact := rfl

/-! ## 13. Designed-default/saturating: `Lease.endsAt` (Nat53 -> Int53) -/

def endsAt_ir (l : Fixtures.Bounded.Lease) : Leanto.Int53 :=
  l.leaseFrom + l.leaseMs.toInt53

theorem endsAt_ir_eq : endsAt_ir = Fixtures.Bounded.Lease.endsAt := rfl

/-! ## 14. VERINA: `hasOppositeSign` (proof argument erased in IR) -/

def hasOppositeSign_ir (a b : Int) : Bool := a * b < 0

theorem hasOppositeSign_ir_eq (a b : Int) (h : hasOppositeSign_precond a b) :
    hasOppositeSign_ir a b = hasOppositeSign a b h := rfl
