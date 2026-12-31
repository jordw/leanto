import Leanto.Backend.Typed.Ops
/-!
# Expressions of typed backends (`exForm`)

Shared translation of `JE` expression forms for statically-typed backends (Go, Rust),
parameterized by an effect `Eff` and a plain structure `ExprWr` of target-AST leaf builders.
-/
namespace Leanto.Backend.Typed
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree

/-- Relational comparison operator string, optionally negated. -/
def sign (o : Cmp) (no : Bool) : String :=
  match o, no with
  | .eq, false => "==" | .eq, true => "!="
  | .lt, false => "<"  | .lt, true => ">="
  | .le, false => "<=" | .le, true => ">"

/-- Whether a JS expression is a raw numeric literal. -/
def isNum : JE → Bool | .num .. => true | _ => false

/-- Translate record/constructor fields `ts` at `es`, pairing with target field names. -/
def exFields (E : Eff) {β X : Type} (r : Ty → JE → E.M X) (c : Cx β)
    (ts : List (String × Ty)) (es : List JE) : E.M (List (String × X)) :=
  E.bind (E.all r (ts.map (·.2)) es) fun xs => E.pure ((ts.map (c.field ·.1)).zip xs)

/-- Leaf AST builders for string and enum literals and equality tests. -/
structure EnumWr (β X : Type) where
  /-- String literal. -/
  strLit : String → X
  /-- Enum variant constructor reference. -/
  enumCtor : Cx β → Data → String → X
  /-- Equality / inequality of two strings or enum variants. -/
  eqStr : Bool → X → X → X
  /-- Whether `exIs` accepts `.str` as well as enum types (Go: `true`, Rust: `false`). -/
  isAllowsStr : Bool

/-- Leaf AST builders for every expression form of a typed backend. -/
structure ExprWr (E : Eff) (β X : Type) where
  opWr : OpWr E β X
  enumWr : EnumWr β X
  /-- Local variable reference. -/
  var : String → X
  /-- Arbitrary-precision `Nat` (`nat = true`, `0 ≤ i`) or `Int` (`nat = false`) literal. -/
  big : Int → Bool → X
  /-- Whether `.num n char` requires `char = true`. -/
  requireCharFlag : Bool
  /-- Character literal (valid Unicode scalar value `n`). -/
  charLit : Nat → X
  /-- Boolean literal. -/
  bool : Bool → X
  /-- Null / empty value of type `t`. -/
  null : Cx β → Ty → E.M X
  /-- Object / struct / union / list / option / map construction. -/
  obj : (Cx β → Bool → Ty → JE → E.M X) → Cx β → Bool → Ty → List String → List JE → E.M X
  /-- Pair construction from 2 evaluated elements. -/
  pair : List X → X
  /-- Struct functional update (`.spread`). -/
  spread : (Cx β → Bool → Ty → JE → E.M X) → Cx β → Bool → Ty → JE → List String → List JE → E.M X
  /-- Field access (`.mem`). -/
  mem : (Cx β → Bool → Ty → JE → E.M X) → Cx β → Bool → JE → String → E.M X
  /-- Tuple element projection (`.idx`). -/
  idx : (Cx β → Bool → Ty → JE → E.M X) → Cx β → Bool → JE → Nat → E.M X
  /-- Nullness test (`.isNull`). -/
  isNull : (Cx β → Bool → Ty → JE → E.M X) → Cx β → Bool → JE → E.M X
  /-- Constructor tag test (`.eqs (.mem e "tag") s`). -/
  tag : (Cx β → Bool → Ty → JE → E.M X) → Cx β → Bool → JE → String → E.M X
  /-- Machine-number / character comparison (`.ncmp`). -/
  cmp : (Cx β → Bool → Ty → JE → E.M X) → Cx β → Bool → Cmp → JE → JE → E.M X
  /-- Logical negation (`.not`). -/
  not : (Cx β → Bool → Ty → JE → E.M X) → Cx β → Bool → JE → E.M X
  /-- Short-circuit logical `&&` binary expression. -/
  andBin : X → X → X
  /-- Short-circuit logical `||` binary expression. -/
  orBin : X → X → X
  /-- Conditional expression (`.cond`). -/
  cond : (Cx β → Bool → Ty → JE → E.M X) → Cx β → Bool → Ty → JE → JE → JE → E.M X
  /-- Module function call `g(xs...)`. -/
  callFn : String → List X → X
  /-- Host callback call `y(xs...)`, given the callback's return type `ret`. -/
  callHost : Ty → String → List X → X

section
variable (E : Eff) {β X : Type}

/-- Enum constructor value of type `t` and variant `s`. -/
def exEnum (W : EnumWr β X) (c : Cx β) (t : Ty) (s : String) : E.M X :=
  E.bind (E.ofOpt (c.data t)) fun d =>
    if d.shape == .enum && (d.ctors.lookup s).isSome then E.pure (W.enumCtor c d s) else E.fail

/-- String literal or enum variant of type `t`. -/
def exStr (W : EnumWr β X) (c : Cx β) (t : Ty) (s : String) : E.M X :=
  match t with
  | .str => E.pure (W.strLit s)
  | t => exEnum E W c t s

/-- Pair construction (`.arr es`). -/
def exTuple (pair : List X → X) (r : Ty → JE → E.M X) (c : Cx β) (t : Ty) (es : List JE) : E.M X :=
  E.bind (E.ofOpt (c.data t)) fun d =>
    match d.shape, d.ctors with
    | .pair, [(_, ts)] => E.bind (E.all r (ts.map (·.2)) es) fun xs => E.pure (pair xs)
    | _, _ => E.fail

/-- Enum (or string, if `W.isAllowsStr`) equality/inequality test. -/
def exIs (W : EnumWr β X) (r : Ty → JE → E.M X) (c : Cx β) (e : JE) (s : String) (no : Bool) : E.M X :=
  E.bind (E.ofOpt (ty c e)) fun t =>
    E.bind (r t e) fun x =>
      E.bind (if W.isAllowsStr then exStr E W c t s else exEnum E W c t s) fun y =>
        E.pure (W.eqStr no x y)

/-- Local variable lookup. -/
def exVar (var : String → X) (c : Cx β) (x : String) : E.M X :=
  if c.unset.contains x then E.fail
  else E.bind (E.ofOpt (c.vars.lookup x)) fun y => E.pure (var y.1)

/-- Direct module function call `.call f es`. -/
def exCall (callFn : String → List X → X) (r : Ty → JE → E.M X) (c : Cx β) (f : String) (es : List JE) : E.M X :=
  E.bind (E.ofOpt (c.fns.lookup f)) fun g =>
    E.bind (E.ofOpt (c.sigs.lookup f)) fun s =>
      E.bind (E.all r s.1 es) fun xs => E.pure (callFn g xs)

/-- Host callback call `.host (.var f) _ es`. -/
def exHost (callHost : Ty → String → List X → X) (r : Ty → JE → E.M X) (c : Cx β) (f : String) (es : List JE) : E.M X :=
  if c.unset.contains f then E.fail
  else E.bind (E.ofOpt (c.vars.lookup f)) fun (y, t) =>
    E.bind (E.all r t.uncurry.1 es) fun xs => E.pure (callHost t.uncurry.2 y xs)

/-- Translate any `JE` expression form to target AST `X`. -/
def exForm (W : ExprWr E β X) (r : Cx β → Bool → Ty → JE → E.M X) (c : Cx β) (sure : Bool) (t : Ty) (e : JE) : E.M X :=
  match e with
  | .var x => exVar E W.var c x
  | .big i nat => if nat && i < 0 then E.fail else E.pure (W.big i nat)
  | .num n char => if (!W.requireCharFlag || char) && n.isValidChar then E.pure (W.charLit n) else E.fail
  | .str s => exStr E W.enumWr c t s
  | .bool b => E.pure (W.bool b)
  | .null => W.null c t
  | .obj fs es => W.obj r c sure t fs es
  | .arr es => exTuple E W.pair (r c sure) c t es
  | .spread e fs es => W.spread r c sure t e fs es
  | .mem e f => W.mem r c sure e f
  | .idx e i => W.idx r c sure e i
  | .isNull e => W.isNull r c sure e
  | .eqs (.mem e "tag") s => W.tag r c sure e s
  | .eqs e s => exIs E W.enumWr (r c sure) c e s false
  | .ncmp o a b => W.cmp r c sure o a b
  | .not e => W.not r c sure e
  | .and a b =>
    E.bind (r c sure boolTy a) fun x =>
      E.bind (r (c.learn true a) false boolTy b) fun y =>
        E.pure (W.andBin x y)
  | .or a b =>
    E.bind (r c sure boolTy a) fun x =>
      E.bind (r (c.learn false a) false boolTy b) fun y =>
        E.pure (W.orBin x y)
  | .cond q a b => W.cond r c sure t q a b
  | .call f es => exCall E W.callFn (r c sure) c f es
  | .host (.var f) _ es => exHost E W.callHost (r c sure) c f es
  | .host .. => E.fail
  | .prim o es => exOp E W.opWr (r c sure) c t o es

end
end Leanto.Backend.Typed
