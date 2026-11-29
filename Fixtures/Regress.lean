import Leanto
import Std.Data.HashSet

/-!
# Regressions found by the VERINA corpus (corpus/REPORT.md)

The minimal shape of each correctness bug the corpus measurement found, so
every backend's snapshots and test suite cover it:

1. `Decidable` values (`≠`, `¬`, `decide` of a negation): `Decidable.isTrue`/
   `isFalse` and `instDecidableNot` were translated as a structure where the
   IR types them as `Bool` (verina_basic_45, verina_advanced_23).
2. `=` on lists (`instDecidableEqList`): the `cons`/`cons` case lowered to
   `unreachable` (verina_basic_21).
3. Names that collide after a backend's renaming (Ruby/Python snake_case):
   `CountBelow` vs `countBelow` (verina_basic_57), parameter `N` vs a local
   `n` (verina_basic_65).
4. Ruby `Data.define` inside `module Init` resolving to the generated
   `Init::Data` module (verina_basic_37): covered by the Ruby snapshot and test.
5. `xs[i]!` on an array of arrays: the `Inhabited` default had no element
   type in Java and Go (verina_basic_77).

Found by a code review (2026-11-28); each `#guard` below checks the value the
tests in every language expect:

6. `-(-a)` printed as `--a` (TS: a pre-decrement, so `negNeg 5 = 4`).
7. A `match` on `Int`'s constructors bound the `Nat` payload to an `Int`
   (Rust did not compile).
8. A TS record update spread a wider structure (`{ ...w }`), copying its
   extra fields.
9. A union field named `tag` clashed with TS's discriminant.
10. `foo?` and `foo_` (and Java locals `double`, `double_`) were one
    identifier in TS and Java.
-/

namespace Fixtures.Regress

/-! ### 1. `Decidable` -/

@[leanto] def isOdd (n : Int) : Bool := n % 2 ≠ 0

@[leanto] def notBelow (a b : Nat) : Bool := ¬ (a < b)

@[leanto] def differ (a b : String) : Bool := decide (a ≠ b)

/-- `≠` as an `if` condition, in a loop (verina_advanced_23). -/
@[leanto] def isPow2 (n : Int) : Bool :=
  if n ≤ 0 then false
  else
    let rec aux (m : Int) (fuel : Nat) : Bool :=
      if fuel = 0 then false
      else if m = 1 then true
      else if m % 2 ≠ 0 then false
      else aux (m / 2) (fuel - 1)
    aux n n.natAbs

/-- `findIdx?` with a `≠` predicate (verina_basic_45). -/
@[leanto] def firstOdd (xs : List Int) : Option Nat := xs.findIdx? isOdd

/-! ### 2. `=` on lists -/

structure Pt where
  x : Nat
  y : Int
  deriving DecidableEq

@[leanto] def sameList (a b : List Int) : Bool := a = b

@[leanto] def samePts (a b : List Pt) : Bool := a = b

@[leanto] def sameNested (a b : List (List Nat)) : Bool := a = b

/-- verina_basic_21. -/
@[leanto] def isSublist (sub main : List Int) : Bool :=
  let n := sub.length
  let rec check (i : Nat) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      if i + n > main.length then false
      else if sub = (main.drop i).take n then true
      else check (i + 1) fuel
  check 0 (main.length + 1)

/-! ### 3. Names that collide after renaming -/

def countBelow (xs : Array Int) (t : Int) : Nat :=
  xs.foldl (fun acc x => if x < t then acc + 1 else acc) 0

@[leanto] def CountBelow (xs : Array Int) (t : Int) : Nat := countBelow xs t + 0

/-- The parameter `N` and the local `n` (verina_basic_65). -/
@[leanto] def SquareRoot (N : Nat) : Nat :=
  let rec loop : Nat → Nat → Nat
    | 0, r => r
    | n + 1, r => if (r + 1) * (r + 1) ≤ N then loop n (r + 1) else r
  loop (N + 1) 0

/-- Two parameters that differ only in case. -/
@[leanto] def caseParams (aB : Nat) (a_b : Nat) : Nat := aB * 10 + a_b

/-! ### 5. `xs[i]!` on an array of arrays -/

@[leanto] def setCell (a : Array (Array Nat)) (i j v : Nat) : Array (Array Nat) :=
  a.set! i (a[i]!.set! j v)

@[leanto] def cell (a : Array (Array Nat)) (i j : Nat) : Nat := a[i]![j]!

@[leanto] def row (a : List (List Int)) (i : Nat) : List Int := a[i]!

/-! ### 6. Unary minus on a negation -/

@[leanto] def negNeg (a : Int) : Int := -(-a)

@[leanto] def negNegLit (a : Int) : Int := a * -(-3)

#guard negNeg 5 = 5 && negNeg (-2) = -2 && negNegLit 2 = 6

/-! ### 7. `Int` constructors -/

@[leanto] def payload : Int → Nat
  | .ofNat n => n + 1
  | .negSucc n => n * 2

#guard (payload 0, payload 4, payload (-1), payload (-5)) = (1, 5, 0, 8)

/-! ### 8. A narrower structure from a wider one -/

@[leanto] structure Wide where
  a : Nat
  b : Nat
  c : Nat

@[leanto] structure Narrow where
  a : Nat
  b : Nat

@[leanto] def narrow (w : Wide) : Narrow := { a := w.a, b := w.b }

@[leanto] def bumpA (w : Wide) : Wide := { w with a := w.a + 1 }

#guard let n := narrow ⟨1, 2, 3⟩; let w := bumpA ⟨1, 2, 3⟩; (n.a, n.b, w.a, w.b, w.c) = (1, 2, 2, 2, 3)

/-! ### 9. A union field named `tag` -/

@[leanto] inductive Labeled where
  | item (tag : String) (n : Nat)
  | blank

@[leanto] def mkItem (s : String) : Labeled := .item s 1

@[leanto] def labelOf : Labeled → String
  | .item t n => t ++ toString n
  | .blank => "?"

#guard labelOf (mkItem "x") = "x1" && labelOf .blank = "?"

/-! ### 10. Names that sanitize to the same identifier -/

@[leanto] def foo? (n : Nat) : Nat := n + 1

@[leanto] def foo_ (n : Nat) : Nat := n * 2

@[leanto] def fooBoth (n : Nat) : Nat := foo? n * 100 + foo_ n

@[leanto] def doubles (double double_ : Nat) : Nat := double * 10 + double_

#guard fooBoth 3 = 406 && doubles 1 2 = 12

/-! ### 11. UTF-8 bytes and `UInt` width conversions (Examples.FeatureFlags)

`ByteArray` is an `Array UInt8` and `String.toUTF8` the string's bytes;
`UInt8.toUInt32` and friends go through `Nat` (narrowing wraps). Rust
typed a fold's literal initial value as `Nat` whatever the fold's type. -/

@[leanto] def utf8Sum (s : String) : Nat := s.toUTF8.foldl (fun acc b => acc + b.toNat) 0

@[leanto] def utf8Size (s : String) : Nat := s.toUTF8.size

@[leanto] def widths (x : UInt32) : UInt8 × UInt64 := (x.toUInt8, x.toUInt64 * 3)

@[leanto] def foldU16 (xs : List UInt8) : UInt16 := xs.foldl (fun h b => h * 31 + b.toUInt16) 7

#guard (utf8Sum "aé€𝄞", utf8Size "aé€𝄞", utf8Size "") = (1676, 10, 0)
#guard widths 0xFFFF_FF01 = (1, 0x2_FFFF_FD03)
#guard foldU16 [200, 255, 1] = 15427

/-! ### 12. Keys whose `BEq` is equality by value (code review, 2026-11-29)

A key's `BEq` must be field-wise equality: derived (`deriving BEq`, also
through nested derived structures and enums) or `deriving DecidableEq`.
A hand-written one is rejected (Fixtures/Unsupported.lean, `releases`). -/

@[leanto] inductive Shade where
  | light | dark
  deriving BEq, Hashable

@[leanto] structure Swatch where
  n : Nat
  shade : Shade
  name : String × Nat
  deriving BEq, Hashable

@[leanto] structure DecKey where
  n : Nat
  s : String
  deriving DecidableEq, Hashable

@[leanto] def swatches (ns : List Nat) : Nat :=
  (Std.HashSet.ofList (ns.map fun n =>
    ({ n := n % 3, shade := if n % 2 == 0 then .light else .dark, name := ("x", n % 3) } : Swatch))).size

@[leanto] def decKeys (ns : List Nat) : Nat :=
  (Std.HashSet.ofList (ns.map fun n => ({ n := n % 2, s := toString (n % 3) } : DecKey))).size

#guard (swatches [0, 1, 2, 3, 4, 5, 6, 7], swatches [], decKeys [0, 1, 2, 3, 4, 5, 6]) = (6, 0, 6)

/-! ### 13. Host-order lists only as the haystack of `contains`/`elem`

The element position compares lists, so `xss.contains s.toList` is
rejected (Fixtures/Unsupported.lean, `seenAsList`); the haystack is fine. -/

@[leanto] def doubledHas (xs : List Nat) (n : Nat) : Bool :=
  ((Std.HashSet.ofList xs).toList.map (· * 2)).contains n

@[leanto] def bigElem (xs : List Nat) (n : Nat) : Bool :=
  List.elem n ((Std.HashSet.ofList xs).toList.filter (· > 2))

#guard (doubledHas [1, 2, 3] 4, doubledHas [1, 2, 3] 3, bigElem [1, 5] 5, bigElem [1, 5] 1) =
  (true, false, true, false)

/-! ### 14. A negated `if` condition in Rust

An `if` statement with an empty `then` branch printed `if !a && b {`, which
Rust reads as `(!a) && b`. No Lean source we found lowers to that shape
(the IR passes fill or flip such branches), so the check is on the Rust
backend's output for hand-built IR. -/

open Leanto.IR in
/-- `c := 0; if cond then {} else c := 1; return c` -/
def negIfProbe (cond : Expr) : Bool :=
  let body := [Stmt.var_ "c" .nat (.lit (.nat 0)), .if_ cond [] [.assign [("c", .lit (.nat 1))]],
    .return_ (.var "c")]
  let f := FnDecl.mk `Probe.f [] [("a", Ty.bool), ("b", Ty.bool)] Ty.nat body none true
  let out := Leanto.Backend.Rust.generate `Probe #[Module.mk `Probe [] [f]]
  out.any fun (_, s) => (s.splitOn "if !(a && b) {").length > 1

open Leanto.IR in
#guard negIfProbe (.prim "bool_and" [.var "a", .var "b"])

end Fixtures.Regress
