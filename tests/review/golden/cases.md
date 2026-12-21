# Specification review

Reading guide: the English is a deterministic rendering of the elaborated Lean statement; it is not itself checked. The Lean statement is the specification; it is proved only where the proof status says proved. «…» is terminology supplied by a @[leanto_vocab] annotation; ⟦Lean: …⟧ is Lean the renderer did not read, kept in place.

86 specs: 74 complete, 10 partial, 2 unsupported (rendering).

## `Review.Spec.altThree`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:65

English (generated from the Lean below):

```text
For every x (a non-negative integer):
  There exists y (a non-negative integer, whose value may depend on x but not on any variable introduced after it) such that
    for every z (a non-negative integer), (x + y) is at most z
```

Lean specification:

```lean
∀ (x : Nat), ∃ y, ∀ (z : Nat), x + y ≤ z
```

## `Review.Spec.andNots`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:52

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer):
  both (it is not the case that a is less than 5) and (it is not the case that b is less than 5)
```

Lean specification:

```lean
∀ (a b : Nat), ¬a < 5 ∧ ¬b < 5
```

## `Review.Spec.andOrMix`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:55

English (generated from the Lean below):

```text
For every a (a non-negative integer), b (a non-negative integer) and c (a non-negative integer):
  (both a is less than 5 and b is less than 5) or c is less than 5, or both
```

Lean specification:

```lean
∀ (a b c : Nat), a < 5 ∧ b < 5 ∨ c < 5
```

## `Review.Spec.andOrMix2`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:56

English (generated from the Lean below):

```text
For every a (a non-negative integer), b (a non-negative integer) and c (a non-negative integer):
  both a is less than 5 and (b is less than 5 or c is less than 5, or both)
```

Lean specification:

```lean
∀ (a b c : Nat), a < 5 ∧ (b < 5 ∨ c < 5)
```

## `Review.Spec.andThree`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:57

English (generated from the Lean below):

```text
For every a (a non-negative integer):
  all of the following hold: (1) a is less than 5; (2) a is less than 6; (3) a is less than 7
```

Lean specification:

```lean
∀ (a : Nat), a < 5 ∧ a < 6 ∧ a < 7
```

## `Review.Spec.appendLen`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:127

English (generated from the Lean below):

```text
For every l (a list of non-negative integer) and m (a list of non-negative integer):
  length((l followed by m)) equals (length(l) + length(m))
```

Lean specification:

```lean
∀ (l m : List Nat), (l ++ m).length = l.length + m.length
```

## `Review.Spec.boolAndFalse`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:83

English (generated from the Lean below):

```text
For every a (a boolean) and b (a boolean), a is false or b is false, or both.
```

Lean specification:

```lean
∀ (a b : Bool), (a && b) = false
```

## `Review.Spec.boolBeq`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:88

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer), a equals b.
```

Lean specification:

```lean
∀ (a b : Nat), (a == b) = true
```

## `Review.Spec.boolDecide`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:86

English (generated from the Lean below):

```text
For every n (a non-negative integer), n is less than 10.
```

Lean specification:

```lean
∀ (n : Nat), decide (n < 10) = true
```

## `Review.Spec.boolEqBool`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:87

English (generated from the Lean below):

```text
For every a (a boolean) and b (a boolean), a equals b.
```

Lean specification:

```lean
∀ (a b : Bool), a = b
```

## `Review.Spec.boolFalse`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:79

English (generated from the Lean below):

```text
For every n (a non-negative integer), small(n) is false.
```

Lean specification:

```lean
∀ (n : Nat), small n = false
```

## `Review.Spec.boolImp`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:82

English (generated from the Lean below):

```text
For every n (a non-negative integer), if small(n) is true, then n is less than 10.
```

Lean specification:

```lean
∀ (n : Nat), small n = true → n < 10
```

## `Review.Spec.boolNeTrue`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:80

English (generated from the Lean below):

```text
For every n (a non-negative integer), small(n) is false.
```

Lean specification:

```lean
∀ (n : Nat), small n ≠ true
```

## `Review.Spec.boolNot`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:85

English (generated from the Lean below):

```text
For every a (a boolean), a is false.
```

Lean specification:

```lean
∀ (a : Bool), (!a) = true
```

## `Review.Spec.boolNotTrue`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:81

English (generated from the Lean below):

```text
For every n (a non-negative integer), small(n) is false.
```

Lean specification:

```lean
∀ (n : Nat), ¬small n = true
```

## `Review.Spec.boolOrTrue`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:84

English (generated from the Lean below):

```text
For every a (a boolean) and b (a boolean), a is true or b is true, or both.
```

Lean specification:

```lean
∀ (a b : Bool), (a || b) = true
```

## `Review.Spec.boolTrue`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:78

English (generated from the Lean below):

```text
For every n (a non-negative integer), small(n) is true.
```

Lean specification:

```lean
∀ (n : Nat), small n = true
```

## `Review.Spec.castLe`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:103

English (generated from the Lean below):

```text
For every n (a non-negative integer) and i (an integer), n (taken as an integer) is at most i.
```

Lean specification:

```lean
∀ (n : Nat) (i : Int), ↑n ≤ i
```

## `Review.Spec.charIn`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:133

English (generated from the Lean below):

```text
For every s (a string), if ',' is a member of toList(s), then length(s) is greater than 0.
```

Lean specification:

```lean
∀ (s : String), ',' ∈ s.toList → s.length > 0
```

## `Review.Spec.consLen`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:128

English (generated from the Lean below):

```text
For every x (a non-negative integer) and l (a list of non-negative integer):
  length((x added to the front of l)) is greater than length(l)
```

Lean specification:

```lean
∀ (x : Nat) (l : List Nat), (x :: l).length > l.length
```

## `Review.Spec.defaultVal`

- Proof: not proved (tested only)
- Rendering: partial
- Spec: tests/fixtures/review/Cases.lean:110

English (generated from the Lean below):

```text
⟦Lean: default⟧ equals 0.
```

Lean specification:

```lean
default = 0
```

## `Review.Spec.existsForall`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:64

English (generated from the Lean below):

```text
There exists y (a non-negative integer, chosen first: it cannot depend on any variable introduced after it) such that
  for every x (a non-negative integer), y is greater than x
```

Lean specification:

```lean
∃ y, ∀ (x : Nat), y > x
```

## `Review.Spec.existsForallExists`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:66

English (generated from the Lean below):

```text
There exists x (a non-negative integer, chosen first: it cannot depend on any variable introduced after it) such that
  For every y (a non-negative integer):
    there exists z (a non-negative integer, whose value may depend on x, y) such that (x + z) equals y
```

Lean specification:

```lean
∃ x, ∀ (y : Nat), ∃ z, x + z = y
```

## `Review.Spec.fieldAccess`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:108

English (generated from the Lean below):

```text
For every p (a Pt), p.x is at most p.y.
```

Lean specification:

```lean
∀ (p : Pt), p.x ≤ p.y
```

## `Review.Spec.forallExists`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:63

English (generated from the Lean below):

```text
For every x (a non-negative integer):
  there exists y (a non-negative integer, whose value may depend on x) such that y is greater than x
```

Lean specification:

```lean
∀ (x : Nat), ∃ y, y > x
```

## `Review.Spec.geDir`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:37

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer), a is at least b.
```

Lean specification:

```lean
∀ (a b : Nat), a ≥ b
```

## `Review.Spec.gtDir`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:39

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer), a is greater than b.
```

Lean specification:

```lean
∀ (a b : Nat), a > b
```

## `Review.Spec.hypName`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:48

English (generated from the Lean below):

```text
For every n (a non-negative integer), if n is greater than 0 (call this h), then size(n) equals n.
```

Lean specification:

```lean
∀ (n : Nat) (h : n > 0), size n h = n
```

## `Review.Spec.iffNested`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:59

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer):
  Each of these holds exactly when the other does (if and only if):
    (1) a is less than b if and only if b is greater than a
    (2) a is at most b or b is at most a, or both
```

Lean specification:

```lean
∀ (a b : Nat), (a < b ↔ b > a) ↔ a ≤ b ∨ b ≤ a
```

## `Review.Spec.impChain`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:47

English (generated from the Lean below):

```text
For every p (a non-negative integer), q (a non-negative integer) and r (a non-negative integer):
  if p is at most q, then if q is at most r, then p is at most r
```

Lean specification:

```lean
∀ (p q r : Nat), p ≤ q → q ≤ r → p ≤ r
```

## `Review.Spec.impLeft`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:46

English (generated from the Lean below):

```text
For every p (a non-negative integer), q (a non-negative integer) and r (a non-negative integer):
  if (if p is at most q, then q is at most r), then p is at most r
```

Lean specification:

```lean
∀ (p q r : Nat), (p ≤ q → q ≤ r) → p ≤ r
```

## `Review.Spec.impRight`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:45

English (generated from the Lean below):

```text
For every p (a non-negative integer), q (a non-negative integer) and r (a non-negative integer):
  if p is at most q, then if q is at most r, then p is at most r
```

Lean specification:

```lean
∀ (p q r : Nat), p ≤ q → q ≤ r → p ≤ r
```

## `Review.Spec.implicitBinder`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:107

English (generated from the Lean below):

```text
For every α (a type) and l (a list of α), l equals (l followed by the empty list).
```

Lean specification:

```lean
∀ {α : Type} (l : List α), l = l ++ []
```

## `Review.Spec.instArg`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:124

English (generated from the Lean below):

```text
For every α (a type), inst (a ⟦Lean type: Inhabited α⟧) and a (a α), a equals a.
```

Lean specification:

```lean
∀ (α : Type) [Inhabited α] (a : α), a = a
```

## `Review.Spec.intDiv`

- Proof: not proved (tested only)
- Rendering: partial
- Spec: tests/fixtures/review/Cases.lean:99

English (generated from the Lean below):

```text
For every a (an integer) and b (an integer), (⟦Lean: a / b⟧ × b) is at most a.
```

Lean specification:

```lean
∀ (a b : Int), a / b * b ≤ a
```

## `Review.Spec.intNeg`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:42

English (generated from the Lean below):

```text
For every i (an integer), i is greater than (-3).
```

Lean specification:

```lean
∀ (i : Int), i > -3
```

## `Review.Spec.intSub`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:98

English (generated from the Lean below):

```text
For every a (an integer) and b (an integer), ((a - b) + b) equals a.
```

Lean specification:

```lean
∀ (a b : Int), a - b + b = a
```

## `Review.Spec.iteInside`

- Proof: not proved (tested only)
- Rendering: partial
- Spec: tests/fixtures/review/Cases.lean:118

English (generated from the Lean below):

```text
For every x (a non-negative integer), ⟦Lean: if x > 3 then 1 else 0⟧ is at most 1.
```

Lean specification:

```lean
∀ (x : Nat), (if x > 3 then 1 else 0) ≤ 1
```

## `Review.Spec.lambdaInside`

- Proof: not proved (tested only)
- Rendering: partial
- Spec: tests/fixtures/review/Cases.lean:119

English (generated from the Lean below):

```text
For every l (a list of non-negative integer):
  length(map(⟦Lean: fun x => x + 1⟧, l)) equals length(l)
```

Lean specification:

```lean
∀ (l : List Nat), (List.map (fun x => x + 1) l).length = l.length
```

## `Review.Spec.leDir`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:35

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer), a is at most b.
```

Lean specification:

```lean
∀ (a b : Nat), a ≤ b
```

## `Review.Spec.leReversed`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:36

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer), b is at most a.
```

Lean specification:

```lean
∀ (a b : Nat), b ≤ a
```

## `Review.Spec.listLen`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:105

English (generated from the Lean below):

```text
For every l (a list of non-negative integer), length(l) is greater than 0.
```

Lean specification:

```lean
∀ (l : List Nat), l.length > 0
```

## `Review.Spec.listLit`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:109

English (generated from the Lean below):

```text
For every n (a non-negative integer), length([n, n + 1]) equals 2.
```

Lean specification:

```lean
∀ (n : Nat), [n, n + 1].length = 2
```

## `Review.Spec.localPred`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:115

English (generated from the Lean below):

```text
For every p (a ⟦Lean type: Nat → Prop⟧) and n (a non-negative integer):
  if p(n) holds, then p(n + 0) holds
```

Lean specification:

```lean
∀ (p : Nat → Prop) (n : Nat), p n → p (n + 0)
```

## `Review.Spec.lowerName`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:140

English (generated from the Lean below):

```text
fee equals 1.
```

Lean specification:

```lean
fee = 1
```

## `Review.Spec.ltDir`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:38

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer), a is less than b.
```

Lean specification:

```lean
∀ (a b : Nat), a < b
```

## `Review.Spec.matchInside`

- Proof: not proved (tested only)
- Rendering: partial
- Spec: tests/fixtures/review/Cases.lean:120

English (generated from the Lean below):

```text
For every o (an optional non-negative integer):
  ⟦Lean: match o with | some v => v | none => 0⟧ is at least 0
```

Lean specification:

```lean
∀ (o : Option Nat),
  (match o with
    | some v => v
    | none => 0) ≥
    0
```

## `Review.Spec.memExists`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:69

English (generated from the Lean below):

```text
For every l (a list of non-negative integer):
  If
    l does not equal the empty list
  then
    There exists x (a non-negative integer, whose value may depend on l) such that
      both x is a member of l and x is greater than 0
```

Lean specification:

```lean
∀ (l : List Nat), l ≠ [] → ∃ x, x ∈ l ∧ x > 0
```

## `Review.Spec.memForall`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:70

English (generated from the Lean below):

```text
For every l (a list of non-negative integer) and x (a non-negative integer):
  if x is a member of l, then x is greater than 0
```

Lean specification:

```lean
∀ (l : List Nat) (x : Nat), x ∈ l → x > 0
```

## `Review.Spec.natDiv`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:95

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer):
  ((a divided by b, rounded down; 0 if b is 0) × b) is at most a
```

Lean specification:

```lean
∀ (a b : Nat), a / b * b ≤ a
```

## `Review.Spec.natMod`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:96

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer):
  (the remainder of a divided by b; a if b is 0) is less than b
```

Lean specification:

```lean
∀ (a b : Nat), a % b < b
```

## `Review.Spec.natPow`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:97

English (generated from the Lean below):

```text
For every a (a non-negative integer), (a ^ 2) is at least a.
```

Lean specification:

```lean
∀ (a : Nat), a ^ 2 ≥ a
```

## `Review.Spec.natSub`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:93

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer):
  (a minus b, or 0 if b is greater than a) is at most a
```

Lean specification:

```lean
∀ (a b : Nat), a - b ≤ a
```

## `Review.Spec.natSubEq`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:94

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer):
  ((a minus b, or 0 if b is greater than a) + b) equals a
```

Lean specification:

```lean
∀ (a b : Nat), a - b + b = a
```

## `Review.Spec.neDir`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:40

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer), a does not equal b.
```

Lean specification:

```lean
∀ (a b : Nat), a ≠ b
```

## `Review.Spec.noneOpt`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:131

English (generated from the Lean below):

```text
For every o (an optional non-negative integer), o equals none or o does not equal none, or both.
```

Lean specification:

```lean
∀ (o : Option Nat), o = none ∨ o ≠ none
```

## `Review.Spec.notAnd`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:51

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer):
  it is not the case that (both a is less than 5 and b is less than 5)
```

Lean specification:

```lean
∀ (a b : Nat), ¬(a < 5 ∧ b < 5)
```

## `Review.Spec.notLe`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:41

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer):
  it is not the case that a is at most b
```

Lean specification:

```lean
∀ (a b : Nat), ¬a ≤ b
```

## `Review.Spec.notOr`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:53

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer):
  it is not the case that (a is less than 5 or b is less than 5, or both)
```

Lean specification:

```lean
∀ (a b : Nat), ¬(a < 5 ∨ b < 5)
```

## `Review.Spec.optionNone`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:113

English (generated from the Lean below):

```text
For every o (an optional non-negative integer), o equals none.
```

Lean specification:

```lean
∀ (o : Option Nat), o = none
```

## `Review.Spec.orNots`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:54

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer):
  (it is not the case that a is less than 5) or (it is not the case that b is less than 5), or both
```

Lean specification:

```lean
∀ (a b : Nat), ¬a < 5 ∨ ¬b < 5
```

## `Review.Spec.orThree`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:58

English (generated from the Lean below):

```text
For every a (a non-negative integer):
  At least one of the following holds (possibly several):
    (1) a is less than 5
    (2) a is less than 6
    (3) a is less than 7
```

Lean specification:

```lean
∀ (a : Nat), a < 5 ∨ a < 6 ∨ a < 7
```

## `Review.Spec.pairEq`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:134

English (generated from the Lean below):

```text
For every a (a non-negative integer) and b (a non-negative integer), (a, b) equals (b, a).
```

Lean specification:

```lean
∀ (a b : Nat), (a, b) = (b, a)
```

## `Review.Spec.polyLen`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:106

English (generated from the Lean below):

```text
For every α (a type) and l (a list of α), length(l) is at least 0.
```

Lean specification:

```lean
∀ (α : Type) (l : List α), l.length ≥ 0
```

## `Review.Spec.predApp`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:90

English (generated from the Lean below):

```text
For every n (a non-negative integer), if isEven(n) holds, then isEven(n + 2) holds.
```

Lean specification:

```lean
∀ (n : Nat), isEven n → isEven (n + 2)
```

## `Review.Spec.priceLe`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:100

English (generated from the Lean below):

```text
For every cents (a non-negative integer) and percent (a non-negative integer):
  price(cents, percent) is at most cents
```

Lean specification:

```lean
∀ (cents percent : Nat), price cents percent ≤ cents
```

## `Review.Spec.propNotBool`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:89

English (generated from the Lean below):

```text
For every n (a non-negative integer), n is less than 10.
```

Lean specification:

```lean
∀ (n : Nat), n < 10
```

## `Review.Spec.provedExample`

- Proof: proved (`Review.provedExample`, tests/fixtures/review/Cases.lean:153)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:149

English (generated from the Lean below):

```text
For every a (a non-negative integer), a is at most (a + 1).
```

Lean specification:

```lean
∀ (a : Nat), a ≤ a + 1
```

## `Review.Spec.quoteStr`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:130

English (generated from the Lean below):

```text
For every s (a string), s does not equal "a \"quoted\" word".
```

Lean specification:

```lean
∀ (s : String), s ≠ "a \"quoted\" word"
```

## `Review.Spec.rankAdd`

- Proof: not proved (tested only)
- Rendering: partial
- Spec: tests/fixtures/review/Cases.lean:112

English (generated from the Lean below):

```text
For every a (a Rank) and b (a Rank), ⟦Lean: a + b⟧ equals ⟦Lean: b + a⟧.
```

Lean specification:

```lean
∀ (a b : Rank), a + b = b + a
```

## `Review.Spec.rankOrder`

- Proof: not proved (tested only)
- Rendering: unsupported
- Spec: tests/fixtures/review/Cases.lean:111

English (generated from the Lean below):

```text
For every a (a Rank) and b (a Rank), ⟦Lean: a ≤ b⟧.
```

Lean specification:

```lean
∀ (a b : Rank), a ≤ b
```

## `Review.Spec.recInside`

- Proof: not proved (tested only)
- Rendering: partial
- Spec: tests/fixtures/review/Cases.lean:121

English (generated from the Lean below):

```text
For every n (a non-negative integer):
  if n is greater than 0, then both ⟦Lean: Nat.rec True (fun x ih => ih) n⟧ and n is greater than 0
```

Lean specification:

```lean
∀ (n : Nat), n > 0 → Nat.rec True (fun x ih => ih) n ∧ n > 0
```

## `Review.Spec.shadowExists`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:74
- Note: the Lean statement uses the name x for more than one variable; the inner one is shown as x₂

English (generated from the Lean below):

```text
For every x (a non-negative integer):
  there exists x₂ (a non-negative integer, whose value may depend on x) such that x₂ is greater than 0
```

Lean specification:

```lean
∀ (x : Nat), ∃ x, x > 0
```

## `Review.Spec.shadowForall`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:73
- Note: the Lean statement uses the name x for more than one variable; the inner one is shown as x₂

English (generated from the Lean below):

```text
For every x (a non-negative integer) and x₂ (a non-negative integer), x₂ is at most x₂.
```

Lean specification:

```lean
∀ (x x : Nat), x ≤ x
```

## `Review.Spec.shadowOuterUse`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:75
- Note: the Lean statement uses the name x for more than one variable; the inner one is shown as x₂

English (generated from the Lean below):

```text
For every x (a non-negative integer):
  If
    there exists y (a non-negative integer, whose value may depend on x) such that y is greater than x
  then
    for every x₂ (a non-negative integer), x₂ is at least 0
```

Lean specification:

```lean
∀ (x : Nat), (∃ y, y > x) → ∀ (x : Nat), x ≥ 0
```

## `Review.Spec.spacedStr`

- Proof: not proved (tested only)
- Rendering: partial
- Spec: tests/fixtures/review/Cases.lean:142

English (generated from the Lean below):

```text
For every s (a string), ⟦Lean: if s = "a  b" then 1 else 0⟧ equals 1.
```

Lean specification:

```lean
∀ (s : String), (if s = "a  b" then 1 else 0) = 1
```

## `Review.Spec.spacedStr1`

- Proof: not proved (tested only)
- Rendering: partial
- Spec: tests/fixtures/review/Cases.lean:143

English (generated from the Lean below):

```text
For every s (a string), ⟦Lean: if s = "a b" then 1 else 0⟧ equals 1.
```

Lean specification:

```lean
∀ (s : String), (if s = "a b" then 1 else 0) = 1
```

## `Review.Spec.strLen`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:114

English (generated from the Lean below):

```text
For every s (a string) and t (a string), length((s followed by t)) is at least length(s).
```

Lean specification:

```lean
∀ (s t : String), (s ++ t).length ≥ s.length
```

## `Review.Spec.toNatLe`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:104

English (generated from the Lean below):

```text
For every i (an integer), (i, or 0 if that is negative) is at least natAbs(i).
```

Lean specification:

```lean
∀ (i : Int), i.toNat ≥ i.natAbs
```

## `Review.Spec.trueFalse`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:60

English (generated from the Lean below):

```text
Both of the following hold:
  (1) True (a statement that always holds)
  (2) it is not the case that False (a statement that never holds)
```

Lean specification:

```lean
True ∧ ¬False
```

## `Review.Spec.twoExists`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:67

English (generated from the Lean below):

```text
There exists a (a non-negative integer, chosen first: it cannot depend on any variable introduced after it) such that
  there exists b (a non-negative integer, whose value may depend on a) such that a is less than b
```

Lean specification:

```lean
∃ a b, a < b
```

## `Review.Spec.upperName`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:141

English (generated from the Lean below):

```text
Fee equals 1.
```

Lean specification:

```lean
Fee = 1
```

## `Review.Spec.viaSpec`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:146
- Note: reads through the spec Review.Spec.leDir
- Note: reads through the spec Review.Spec.ltDir

English (generated from the Lean below):

```text
Both of the following hold:
  (1) for every a (a non-negative integer) and b (a non-negative integer), a is at most b
  (2) It is not the case that:
      for every a (a non-negative integer) and b (a non-negative integer), a is less than b
```

Lean specification:

```lean
leDir ∧ ¬ltDir
```

## `Review.Spec.wholeUnread`

- Proof: not proved (tested only)
- Rendering: unsupported
- Spec: tests/fixtures/review/Cases.lean:123

English (generated from the Lean below):

```text
⟦Lean: Nat.rec True (fun x ih => ih) 2⟧.
```

Lean specification:

```lean
Nat.rec True (fun x ih => ih) 2
```

## `Review.Spec.witnessOfX`

- Proof: not proved (tested only)
- Rendering: complete
- Spec: tests/fixtures/review/Cases.lean:68

English (generated from the Lean below):

```text
For every n (a non-negative integer):
  there exists m (a non-negative integer, whose value may depend on n) such that m equals (n + 1)
```

Lean specification:

```lean
∀ (n : Nat), ∃ m, m = n + 1
```

## `Review.Spec.wrapLit`

- Proof: not proved (tested only)
- Rendering: partial
- Spec: tests/fixtures/review/Cases.lean:129

English (generated from the Lean below):

```text
For every b (an UInt8), b does not equal ⟦Lean: 300⟧.
```

Lean specification:

```lean
∀ (b : UInt8), b ≠ 300
```
