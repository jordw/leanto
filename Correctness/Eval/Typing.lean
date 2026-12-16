import Leanto.IR.Eval
import Leanto.IR.Typing
import Correctness.Eval.TypingSubst
import Leanto.Bounded

/-!
# What a type means of a value of the IR evaluator (`HasTy`)

`HasTy E v t`: the evaluator's value `v` is a value of the IR type `t`, the
program's types read from `E` (Leanto/IR/Typing.lean). It says what every
backend's link needs of a value and the IR's types imply:

* its kind: a `List` is `.list`, an `Array` is `.array`, a `UInt8` is
  `.uint 8` and not a `.nat` (TypeScript's checker);
* a fixed width's range: `.uint b n` has `n < 2^b`, `.sint b i` has `i` in
  `[-2^(b-1), 2^(b-1))` (Rust's `a < 2^w`, Ruby's `UIntN`/`IntN` operands);
* `Nat53`/`Int53` within `2^53 - 1` (`Leanto.max53`);
* a map's keys of its key type, its values of its value type (the map links);
* a structure's fields, a constructor's fields, a closure's body: at the
  declared types.

A `HashMap` value of a map type is well formed (`Std.HashMap.Raw.WF`), so a
typed value's maps are the ones `MapsOk` (Correctness/Eval/MapsOk.lean) asks
for at every level: a closure a primitive applies gets only typed arguments,
and its map operations need them well formed.

A type parameter has no case: the check (`Leanto.IR.Typing.checkFn`) keeps
them rigid, and the theorem is stated for every instantiation, at the types
`Ty.subst σ` gives.
-/

namespace Correctness.Eval.Typing

open Leanto.IR Leanto.IR.Eval Leanto.IR.Typing

/-- The range of a signed width. -/
def SIntIn (b : Nat) (i : Int) : Prop := -(2 ^ (b - 1) : Int) ≤ i ∧ i < 2 ^ (b - 1)

mutual
/-- `v` is a value of type `t`. -/
inductive HasTy (E : Typing.Env) : Val → Ty → Prop where
  | nat (n : Nat) : HasTy E (.nat n) .nat
  | index (n : Nat) : HasTy E (.nat n) .index
  | n53 (n : Nat) : n ≤ Leanto.max53 → HasTy E (.nat n) (.bounded false)
  | int (i : Int) : HasTy E (.int i) .int
  | i53 (i : Int) : i.natAbs ≤ Leanto.max53 → HasTy E (.int i) (.bounded true)
  | uint (b n : Nat) : isWidth b → n < 2 ^ b → HasTy E (.uint b n) (.uint b)
  | sint (b : Nat) (i : Int) : isWidth b → SIntIn b i → HasTy E (.sint b i) (.sint b)
  | float (x : Float) : HasTy E (.float x) .float
  | bool (x : Bool) : HasTy E (.bool x) .bool
  | str (s : String) : HasTy E (.str s) .string
  | strBuf (s : String) : HasTy E (.str s) .strBuf
  | char (c : Char) : HasTy E (.char c) .char
  | unit : HasTy E .unit .unit
  | list {xs : List Val} {t : Ty} : (∀ x ∈ xs, HasTy E x t) → HasTy E (.list xs) (.list t)
  | array {xs : Array Val} {t : Ty} : (∀ x ∈ xs.toList, HasTy E x t) → HasTy E (.array xs) (.array t)
  | none {t : Ty} : HasTy E (.opt none) (.option t)
  | some {x : Val} {t : Ty} : HasTy E x t → HasTy E (.opt (some x)) (.option t)
  | error {x : Val} {e a : Ty} : HasTy E x e → HasTy E (.exc (.error x)) (.except e a)
  | ok {x : Val} {e a : Ty} : HasTy E x a → HasTy E (.exc (.ok x)) (.except e a)
  | prod {x y : Val} {a b : Ty} : HasTy E x a → HasTy E y b → HasTy E (.prod x y) (.prod a b)
  /-- A map: well formed, each key a key of type `k` (as a value: `Key.toVal`),
  each value of `v`. -/
  | map {m : Std.HashMap.Raw Key Val} {k v : Ty} : m.WF →
      (∀ p ∈ m.toList, HasTy E p.1.toVal k) → (∀ p ∈ m.toList, HasTy E p.2 v) →
      HasTy E (.map m) (.map k v)
  | tmap {m : Std.TreeMap.Raw Key Val Key.cmp} {k v : Ty} :
      (∀ p ∈ m.toList, HasTy E p.1.toVal k) → (∀ p ∈ m.toList, HasTy E p.2 v) →
      HasTy E (.tmap m) (.tmap k v)
  /-- A structure or a constructor: the declaration's fields, each present
  (`fieldOf` and `match` read them by name, the first of a name) at its
  declared type, the type's parameters replaced by its arguments. -/
  | rec_ {n : Lean.Name} {c : String} {fs : List (String × Val)} {as : List Ty} {decl : List (String × Ty)} :
      ctorFields E (.named n as) c = some decl →
      (∀ d ∈ decl, (fs.lookup d.1).isSome) →
      (∀ f w t, fs.lookup f = some w → decl.lookup f = some t → HasTy E w t) →
      HasTy E (.rec_ n c fs) (.named n as)
  /-- A closure: a body the check accepts in a context `Γ`, its captured
  environment a value of `Γ` at an instance `ρ` of the type parameters, and its
  type the closure's at that instance (the check types a lambda in a generic
  function with the function's parameters rigid). -/
  | fn {ps : List (String × Ty)} {r : Ty} {body : List Stmt} {env : List (String × Val)} (Γ : Cx)
      (ρ : String → Ty) :
      EnvTy E env (Γ.map fun p => (p.1, p.2.substF ρ)) → checkBlock E (Γ ++ ps) r body = .ok () →
      HasTy E (.fn ps r body env) (.fn ((ps.map (·.2)).map (Ty.substF ρ)) (r.substF ρ))

/-- An environment has the context's locals, in order, each a value of its type
or not yet assigned (`declare`). -/
inductive EnvTy (E : Typing.Env) : List (String × Val) → Cx → Prop where
  | nil : EnvTy E [] []
  | cons {n : String} {v : Val} {t : Ty} {env : List (String × Val)} {Γ : Cx} :
      HasTy E v t → EnvTy E env Γ → EnvTy E ((n, v) :: env) ((n, t) :: Γ)
  /-- A `declare`d local before its first assignment. -/
  | undef {n : String} {t : Ty} {env : List (String × Val)} {Γ : Cx} :
      EnvTy E env Γ → EnvTy E ((n, .undef) :: env) ((n, t) :: Γ)
end

end Correctness.Eval.Typing
