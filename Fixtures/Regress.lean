import Leanto import Leanto.Backend.Rust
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

@[leanto] def countBelow (xs : Array Int) (t : Int) : Nat :=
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

/-- A `USize` field: a `UInt64` (TS audit #7), so its codec is `UInt64`'s,
and `meters` wraps. -/
structure Meter where
  ticks : USize
  label : String

@[leanto] def meters (n : Nat) : List Meter :=
  [n, n + 2 ^ 64 - 1, 2 ^ 64 + 5].map fun k => { ticks := USize.ofNat k * 3, label := toString k }

#guard (meters 1).map (·.ticks.toNat) = [3, 0, 15]

/-- The size of an empty literal, whose element type Rust and Go cannot
infer from the size alone. -/
@[leanto] def emptySizes (xs : Array Nat) : Nat × Bool :=
  ((#[] : Array Nat).size + ([] : List String).length + xs.size, ([] : List Nat).isEmpty)

#guard emptySizes #[1, 2] = (2, true)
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
  let f := FnDecl.mk `Probe.f [] [("a", Ty.bool), ("b", Ty.bool)] Ty.nat body none true none [] 0 none none
  let out := Leanto.Backend.Rust.generate `Probe #[{ name := `Probe, types := [], fns := [f] }]
  out.any fun (_, s) => (s.splitOn "if !(a && b) {").length > 1

open Leanto.IR in
#guard negIfProbe (.prim .bool_and [.var "a", .var "b"])

/-! ### 15. Huge `Nat` arguments (code review, 2026-11-29)

Exponents, shift amounts, indices and code points beyond a machine integer:
the result is Lean's (`1 ^ 2^64 = 1`, `5 >>> 2^64 = 0`, an index past the end
is out of bounds), not a narrowing error or a truncated value. -/

@[leanto] def powE (a b : Nat) : Nat := a ^ b
@[leanto] def shlE (a b : Nat) : Nat := a <<< b
@[leanto] def shrE (a b : Nat) : Nat := a >>> b
@[leanto] def litPow (a : Nat) : Nat := a ^ 4294967296
@[leanto] def litShl (a : Nat) : Nat := a <<< 4294967296
@[leanto] def litShr (a : Nat) : Nat := a >>> 4294967296
@[leanto] def charE (n : Nat) : Nat := (Char.ofNat n).toNat
@[leanto] def listGetD (xs : List Nat) (i : Nat) : Nat := xs.getD i 7
@[leanto] def listSet (xs : List Nat) (i : Nat) : List Nat := xs.set i 9
@[leanto] def listErase (xs : List Nat) (i : Nat) : List Nat := xs.eraseIdx i
@[leanto] def listTake (xs : List Nat) (i : Nat) : List Nat := xs.take i
@[leanto] def listDrop (xs : List Nat) (i : Nat) : List Nat := xs.drop i
@[leanto] def arrGetD (xs : Array Nat) (i : Nat) : Nat := xs.getD i 7
@[leanto] def arrSet (xs : Array Nat) (i : Nat) : Array Nat := xs.setIfInBounds i 9
@[leanto] def arrTake (xs : Array Nat) (i : Nat) : Array Nat := xs.extract 0 i
@[leanto] def arrModify (xs : Array Nat) (i : Nat) : Array Nat := xs.modify i (· + 1)
@[leanto] def u8E (n : Nat) : UInt8 := n.toUInt8
@[leanto] def u16E (n : Nat) : UInt16 := n.toUInt16
@[leanto] def u32E (n : Nat) : UInt32 := n.toUInt32
@[leanto] def u64E (n : Nat) : UInt64 := n.toUInt64

#guard (powE 1 (2^64), powE 0 (2^64), powE 2 10, powE 0 0) = (1, 0, 1024, 1)
#guard (shlE 0 (2^64), shlE 3 4, shrE 5 (2^64), shrE 5 (2^31), shrE (2^70) 64) = (0, 48, 0, 0, 64)
#guard (litPow 1, litPow 0, litShl 0, litShr (2^40)) = (1, 0, 0, 0)
#guard (charE (2^32 + 65), charE 65, charE 0xD800, charE 0x10FFFF, charE (2^64 + 0x41)) = (0, 65, 0, 0x10FFFF, 0)
#guard [2^64, 2^32 + 1].all fun i => (listGetD [1, 2, 3] i, listSet [1, 2, 3] i, listErase [1, 2, 3] i,
  listTake [1, 2, 3] i, listDrop [1, 2, 3] i) = (7, [1, 2, 3], [1, 2, 3], [1, 2, 3], [])
#guard [2^64, 2^32 + 1].all fun i => (arrGetD #[1, 2, 3] i, arrSet #[1, 2, 3] i, arrTake #[1, 2, 3] i,
  arrModify #[1, 2, 3] i) = (7, #[1, 2, 3], #[1, 2, 3], #[1, 2, 3])
#guard (listGetD [1, 2, 3] 1, listSet [1, 2, 3] 1, listErase [1, 2, 3] 1, listTake [1, 2, 3] 1, listDrop [1, 2, 3] 1,
  arrModify #[1, 2, 3] 1) = (2, [1, 9, 3], [1, 3], [1], [2, 3], #[1, 3, 3])
#guard (u8E (2^64 + 2^32 + 2^16 + 2^8 + 3), u16E (2^64 + 2^32 + 2^16 + 2^8 + 3), u32E (2^64 + 2^32 + 2^16 + 2^8 + 3),
  u64E (2^64 + 2^32 + 2^16 + 2^8 + 3)) = (3, 259, 65795, 4295033091)

/-! ### 16. Functions of more than six arguments as values

Java's runtime stopped at `Fn6`; the interfaces past it are generated. -/

@[leanto] def apply7 (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Nat := f 1 2 3 4 5 6 7

@[leanto] def sum7 (n : Nat) : Nat := apply7 fun a b c d e f g => n * (a + b + c + d + e + f) + g

#guard sum7 2 = 49

/-! ### 17. Builtin constructors as functions

`List.cons 0`, `Option.some`, `Prod.mk 1`, `Except.ok`, `Nat.succ` passed
unapplied: lowered through the constructor's arity, so a partial
application is a lambda (LCNF eta-expands these today). -/

@[leanto] def consAll (xss : List (List Nat)) : List (List Nat) := xss.map (List.cons 0)
@[leanto] def pairAll (xs : List Nat) : List (Nat × Nat) := xs.map (Prod.mk 1)
@[leanto] def succAll (xs : List Nat) : List Nat := xs.map Nat.succ
@[leanto] def someAll (xs : List Nat) : List (Option Nat) := xs.map Option.some
@[leanto] def okAll (xs : List Nat) : List (Except String Nat) := xs.map Except.ok

#guard (consAll [[], [1]], pairAll [2, 3], succAll [0, 4], someAll [5]) = ([[0], [0, 1]], [(1, 2), (1, 3)], [1, 5], [some 5])
#guard (okAll [6]).map (·.toOption) = [some 6]

/-! ### 18. `panic` is an effect (code review, 2026-11-29)

The `!` accessors print Lean's own message when out of range (read from the
library: `PANIC at List.get!Internal Init.GetElem:…: invalid index`, or the C
runtime's `Error: index out of bounds` for `Array.get!`/`set!`), then go on
with the value Lean gives. The IR passes keep a `panic` where Lean evaluates
it: never dropped, never inlined into a branch or past another effect
(checked below on hand-built IR). -/

@[leanto] def bangList (xs : List Nat) (i : Nat) : Nat := xs[i]!
@[leanto] def bangArr (xs : Array Nat) (i : Nat) : Nat := xs[i]!
@[leanto] def eraseBang (xs : Array Nat) (i : Nat) : Array Nat := xs.eraseIdx! i
@[leanto] def setBang (xs : Array Nat) (i : Nat) : Array Nat := xs.set! i 9

#guard (bangList [1, 2] 1, bangArr #[1, 2] 0, eraseBang #[1, 2] 0, setBang #[1, 2] 1) = (2, 1, #[2], #[1, 9])

open Leanto.IR in
/-- `inlineTemps` and `dropDead` on `body`, with every `t…` a temporary. -/
def effectPasses (body : List Stmt) : String :=
  (blockToJson (dropDead (inlineTemps (Std.HashSet.ofList ["t", "t1", "t2", "u"]) body))).compress

open Leanto.IR in
def js (b : List Stmt) : String := (blockToJson b).compress

open Leanto.IR in
#guard
  let p (m : String) : Expr := .prim .panic [.lit (.str m), .lit (.nat 0)]
  -- into a branch: stays before the `if`
  effectPasses [.let_ "t" .nat (p "a"), .if_ (.var "c") [.return_ (.var "t")] [.return_ (.lit (.nat 0))]] ==
    js [.let_ "t" .nat (p "a"), .if_ (.var "c") [.return_ (.var "t")] [.return_ (.lit (.nat 0))]] &&
  -- past another panic: only the second, used right after it, is inlined
  effectPasses [.let_ "t1" .nat (p "1"), .let_ "t2" .nat (p "2"), .return_ (.prim .prod_mk [.var "t2", .var "t1"])] ==
    js [.let_ "t1" .nat (p "1"), .return_ (.prim .prod_mk [p "2", .var "t1"])] &&
  -- unused: kept; a pure temporary still goes
  effectPasses [.let_ "t" .nat (p "a"), .let_ "u" .nat (.lit (.nat 1)), .return_ (.lit (.nat 0))] ==
    js [.let_ "t" .nat (p "a"), .return_ (.lit (.nat 0))]

/-! ### 19. Types and constructors whose names collide after renaming

Two unions with a constructor `dot`, a structure named like a constructor
(`Circle`, `Shape.circle`; `Cross`, `Mark.cross`), and two types that one casing convention makes
equal (`Point_2d`, `Point2d`), or a type and a function (`low_pt`, `lowPt`). -/

@[leanto] inductive Shape where
  | circle (r : Nat)
  | dot

@[leanto] inductive Mark where
  | dot
  | cross (n : Nat)

@[leanto] structure Circle where
  r : Nat

@[leanto] structure Point_2d where
  x : Nat

@[leanto] structure Point2d where
  y : Nat

@[leanto] def shapeKey : Shape → Nat
  | .circle r => r
  | .dot => 0

@[leanto] def markKey : Mark → Nat
  | .dot => 1
  | .cross n => n + 2

@[leanto] def circleR (c : Circle) : Nat := c.r

@[leanto] def pts (a : Point_2d) (b : Point2d) : Nat := a.x * 10 + b.y

@[leanto] structure low_pt where
  v : Nat

@[leanto] def lowPt (n : Nat) : low_pt := ⟨n + 1⟩

@[leanto] structure Cross where
  k : Nat

@[leanto] def collideAll (n : Nat) : Nat :=
  shapeKey (.circle n) + shapeKey .dot + markKey .dot + markKey (.cross n) + circleR ⟨n⟩ + pts ⟨n⟩ ⟨n⟩ +
    (lowPt n).v + (Cross.mk n).k

#guard collideAll 2 = 36

/-! ### 20. Small ones: `&&` in a lambda argument, `++` in a do-block

`simpBool` now also runs inside lambdas passed as arguments (`adds.any fun
x => x.1 == e && !removed.contains x` printed an `if`, as in Examples.ORSet); `List.appendTR` (what `++` compiles to
in a do-block's stored LCNF) is the `list_append` primitive in every
backend, not a call of the library's quadratic loop. -/

@[leanto] def liveTag (adds removed : List (String × Nat)) (e : String) : Bool :=
  let r := Std.HashSet.ofList removed
  (Std.HashSet.ofList adds).any fun x => x.1 == e && !r.contains x

@[leanto, leanto_cost_lint "flattening case in a regression guard at small sizes"] def appendLoop (xss : List (List Nat)) : List Nat := Id.run do
  let mut out := []
  for xs in xss do out := out ++ xs
  return out

#guard appendLoop [[1], [], [2, 3]] = [1, 2, 3]
#guard (liveTag [("a", 1), ("b", 2)] [("a", 1)] "a", liveTag [("a", 1), ("a", 2)] [("a", 1)] "a") = (false, true)

/-! ### 21. Names that are not identifiers in JSON

A field `get?` is the property `get_` in generated code, but its JSON key is
Lean's name, `"get?"`, as `Leanto.EncodeJson` writes it; likewise the
constructors `on'` and `go'` (enum strings and union tags). Generated codecs
used the generated names (audit/fuzz FZ-03); tests/vectors/Codecs.lean
(`regress.odd`) checks every language against Lean's encoder. -/

@[leanto] inductive Mode where
  | on'
  | off

@[leanto] inductive Move where
  | go' (steps : Nat)
  | stay

@[leanto] structure Odd where
  get? : Option Nat
  head! : String
  tag : String
  mode : Mode
  move : Move

@[leanto] def oddSample : List Odd :=
  [{ get? := some 3, head! := "h", tag := "t", mode := .on', move := .go' 2 },
   { get? := none, head! := "", tag := "", mode := .off, move := .stay }]

#guard oddSample.length = 2

/-- Helpers named like Go's package-level reserved functions (`init` and
`main` take no arguments there): unexported, they get a trailing `_`
(audit/go G5). -/
def init (n : Nat) : Nat := n + 100
def main (n : Nat) : Nat := n * 2

@[leanto] def usesInit (n : Nat) : Nat := main (init n)

#guard usesInit 1 = 202

/-- Arguments from host code are checked on entry in TypeScript: a negative
`Nat` (`discount := -500n` gave a total above the subtotal) or an
out-of-range `UInt16`, as an argument or a field of a structure argument,
throws a `RangeError` naming it (the v0.3.0 onboarding test). -/
@[leanto] structure CartLine where
  unitCents : Nat
  qty : Nat
  code : UInt8

@[leanto] def lineTotal (l : CartLine) (discount : Nat) (fee : UInt16) : Nat :=
  l.unitCents * l.qty - discount + l.code.toNat + fee.toNat

#guard lineTotal ⟨1000, 2, 1⟩ 500 2 = 1503

end Fixtures.Regress
