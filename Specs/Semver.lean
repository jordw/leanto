import Examples.Semver

/-!
# Spec: semver precedence

Properties of `Examples.Semver.Version.compare`, the function leanto
compiles, over all versions (any naturals, any pre-release identifiers, any
build metadata; nothing has to come from `parse`):

- it is a total preorder (`Std.TransCmp`: swapping the arguments swaps the
  result, which makes it total and reflexive, and `≤` is transitive);
- two versions compare `.eq` exactly when they agree on major, minor, patch
  and pre-release: build metadata is the only thing precedence ignores;
- a pre-release ranks below the release with the same major, minor, patch.

And of the printer: `Version.toString` is inverse to `parse` on numbers and
pre-release identifiers. The whole-string round trip is stated as
`parsePrint` (not proved; see Proofs/Semver.lean).
-/

namespace Examples.Semver.Spec
open Examples.Semver

/-- Equal precedence: the same major, minor, patch and pre-release; build
metadata may differ. -/
def SamePrecedence (a b : Version) : Prop :=
  a.major = b.major ∧ a.minor = b.minor ∧ a.patch = b.patch ∧ a.pre = b.pre

/-- Reflexive. -/
def reflexive : Prop := ∀ a : Version, a.compare a = .eq

/-- Swapping the arguments swaps the result (so exactly one of `<`, `=`, `>`
holds for any two versions, consistently). -/
def antisymmetric : Prop := ∀ a b : Version, b.compare a = (a.compare b).swap

/-- `≤` is transitive. -/
def transitive : Prop :=
  ∀ a b c : Version, (a.compare b).isLE → (b.compare c).isLE → (a.compare c).isLE

/-- All three at once, in the standard library's vocabulary. -/
def totalPreorder : Prop := Std.TransCmp Version.compare

/-- `.eq` is exactly equal precedence (equality up to build metadata). -/
def eqIffSamePrecedence : Prop :=
  ∀ a b : Version, a.compare b = .eq ↔ SamePrecedence a b

/-- A pre-release is lower than its release. -/
def prereleaseBelowRelease : Prop :=
  ∀ a b : Version, a.major = b.major → a.minor = b.minor → a.patch = b.patch →
    a.pre ≠ [] → b.pre = [] → a.compare b = .lt

/-- Numbers print and parse back. -/
def numRoundTrip : Prop := ∀ n : Nat, parseNum (toString n) = some n

/-- Pre-release identifiers print and parse back. An alphanumeric identifier
must be well formed: non-empty, made of `[0-9A-Za-z-]`, and not all digits
(otherwise it would be a numeric identifier). -/
def identRoundTrip : Prop :=
  (∀ n : Nat, parseIdent (Ident.num n).toString = some (.num n)) ∧
  (∀ s : String, s ≠ "" → s.toList.all isIdentChar → ¬ s.toList.all Char.isDigit →
    parseIdent (Ident.alnum s).toString = some (.alnum s))

/-- Whole strings: whatever parses prints back to the same string. (Stated,
not proved: `String.splitOn` works on UTF-8 byte positions and has no lemmas
in Lean's library. The conformance vectors check it on every valid input.) -/
@[leanto_unproved] def parsePrint : Prop := ∀ s v, Version.parse s = some v → v.toString = s

end Examples.Semver.Spec
