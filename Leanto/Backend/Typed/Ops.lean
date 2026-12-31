import Leanto.Backend.Typed.Build
/-!
# Operations of typed backends (`exOp`)

Shared translation of all `Core.Op` primitives for typed backends (Go, Rust), parameterized by
an effect `Eff` and a plain structure `OpWr` of target-AST leaf builders.
-/
namespace Leanto.Backend.Typed
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree

/-- Leaf AST builders for each operation family of a typed backend. -/
structure OpWr (E : Eff) (β X : Type) where
  /-- Binary `Nat` operations (`natAdd`..`natEq`). -/
  natBin : (Ty → JE → E.M X) → Op → JE → JE → E.M X
  /-- Binary `Int` operations (`intAdd`..`intEq`). -/
  intBin : (Ty → JE → E.M X) → Op → JE → JE → E.M X
  strEq : (Ty → JE → E.M X) → JE → JE → E.M X
  strLt : (Ty → JE → E.M X) → List JE → E.M X
  strAppend : X → X → X
  intOfNat : (Ty → JE → E.M X) → JE → E.M X
  intToNat : X → X
  /-- `uOfNat w (.big n _)` literal. -/
  uLit : Nat → Nat → X
  /-- `uOfNat w (.uToNat v [x])` cast from width `v` to `w`. -/
  uCastU : Nat → Nat → X → X
  /-- `uOfNat w (.charToNat [x])` cast from `Char` to width `w`. -/
  uCastChar : Nat → X → X
  /-- `uOfNat w [a]` general truncation from `Nat`. -/
  uFromNat : Nat → X → X
  /-- Whether `uToNat w` requires `ToJS.width w = true`. -/
  checkUToNatWidth : Bool
  uToNat : Nat → X → X
  charToNat : X → X
  /-- Binary unsigned operations (`uAdd`, `uSub`, `uMul`, `uXor`). -/
  uBin : (Ty → JE → E.M X) → Nat → Op → JE → JE → E.M X
  /-- Left operand of `uShr w` (Go wraps const; Rust uses `exWide`). -/
  shrLeft : (Ty → JE → E.M X) → Nat → JE → E.M X
  /-- Literal shift count `n % 2 ^ w % w` for `uShr w`. -/
  shrLit : Nat → Nat → X
  /-- Masked shift count `y & (w - 1)` for `uShr w`. -/
  shrMask : Nat → X → X
  /-- Combine left operand and shift count for `uShr w`. -/
  shrJoin : Nat → X → X → X
  strChars : (Ty → JE → E.M X) → Cx β → Ty → List JE → E.M X
  strOfChars : (Ty → JE → E.M X) → Cx β → List JE → E.M X
  natRepr : X → X
  charOfNat : X → X
  arrEmpty : X
  arrSize : X → X
  arrGet : (Ty → JE → E.M X) → Cx β → JE → JE → E.M X
  arrSet : (Ty → JE → E.M X) → Ty → Ty → List JE → E.M X
  arrPush : (Ty → JE → E.M X) → Ty → Ty → List JE → E.M X
  arrAppend : (Ty → JE → E.M X) → Ty → List JE → E.M X
  arrSlice : (Ty → JE → E.M X) → Ty → List JE → E.M X
  arrOfList : (Ty → JE → E.M X) → Cx β → Ty → List JE → E.M X
  arrToList : (Ty → JE → E.M X) → Cx β → Ty → Ty → List JE → E.M X
  listRev : (Ty → JE → E.M X) → Cx β → Ty → JE → E.M X
  listRevOnto : (Ty → JE → E.M X) → Cx β → Ty → JE → JE → E.M X

section
variable (E : Eff) {β X : Type} (W : OpWr E β X) (r : Ty → JE → E.M X)

/-- `uOfNat w`: literal, cast from another unsigned/char, or truncation of `Nat`. -/
def exOfNat (w : Nat) (e : JE) : E.M X := match e with
  | .big n _ => E.pure (W.uLit w (n.toNat % 2 ^ w))
  | .prim (.uToNat v) [a] => E.bind (r (.u v) a) fun x => E.pure (W.uCastU v w x)
  | .prim .charToNat [a] => E.bind (r .char a) fun x => E.pure (W.uCastChar w x)
  | a => E.bind (r .nat a) fun x => E.pure (W.uFromNat w x)

/-- Shift amount for `uShr w`: constant reduced modulo `w`, or masked with `w - 1`. -/
def exBy (w : Nat) (b : JE) : E.M X := match b with
  | .prim (.uOfNat v) [.big n _] => if v = w then E.pure (W.shrLit w (n.toNat % 2 ^ w % w)) else E.fail
  | b => E.bind (r (.u w) b) fun y => E.pure (W.shrMask w y)

/-- Right shift `uShr w`. -/
def exShr (w : Nat) (a b : JE) : E.M X :=
  E.bind (W.shrLeft r w a) fun x => E.bind (exBy E W r w b) fun y => E.pure (W.shrJoin w x y)

/-- Translate any `Core.Op` application to target AST `X`. -/
def exOp (c : Cx β) (t : Ty) (o : Op) (es : List JE) : E.M X := match o, es with
  | .natAdd, [a, b] | .natSub, [a, b] | .natMul, [a, b] | .natDiv, [a, b]
  | .natMod, [a, b] | .natLt, [a, b] | .natLe, [a, b] | .natEq, [a, b] => W.natBin r o a b
  | .intAdd, [a, b] | .intSub, [a, b] | .intMul, [a, b] | .intDiv, [a, b]
  | .intMod, [a, b] | .intLt, [a, b] | .intLe, [a, b] | .intEq, [a, b] => W.intBin r o a b
  | .strEq, [a, b] => W.strEq r a b
  | .strLt, es => W.strLt r es
  | .strAppend, [a, b] => E.bind (r .str a) fun x => E.bind (r .str b) fun y => E.pure (W.strAppend x y)
  | .intOfNat, [a] => W.intOfNat r a
  | .intToNat, [a] => E.bind (r .int a) fun x => E.pure (W.intToNat x)
  | .uOfNat w, [a] => if ToJS.width w then exOfNat E W r w a else E.fail
  | .uToNat w, [a] =>
    if W.checkUToNatWidth && !ToJS.width w then E.fail
    else E.bind (r (.u w) a) fun x => E.pure (W.uToNat w x)
  | .charToNat, [a] => E.bind (r .char a) fun x => E.pure (W.charToNat x)
  | .uAdd w, [a, b] | .uSub w, [a, b] | .uMul w, [a, b] | .uXor w, [a, b] => W.uBin r w o a b
  | .uShr w, [a, b] => if ToJS.width w then exShr E W r w a b else E.fail
  | .strChars, es => W.strChars r c t es
  | .strOfChars, es => W.strOfChars r c es
  | .natRepr, [a] => E.bind (r .nat a) fun x => E.pure (W.natRepr x)
  | .charOfNat, [a] => E.bind (r .nat a) fun x => E.pure (W.charOfNat x)
  | .arrEmpty _, [] => E.pure W.arrEmpty
  | .arrSize, [a] =>
    E.bind (E.ofOpt ((ty c a).bind arrOf)) fun u =>
      E.bind (r (.arr u) a) fun x => E.pure (W.arrSize x)
  | .arrGet, [a, i] => W.arrGet r c a i
  | .arrSet, es => E.bind (E.ofOpt (arrOf t)) fun u => W.arrSet r t u es
  | .arrPush, es => E.bind (E.ofOpt (arrOf t)) fun u => W.arrPush r t u es
  | .arrAppend, es => if (arrOf t).isSome then W.arrAppend r t es else E.fail
  | .arrSlice, es => if (arrOf t).isSome then W.arrSlice r t es else E.fail
  | .arrOfList, es =>
    E.bind (E.ofOpt (arrOf t)) fun u =>
      if elemOf c (listOf u) == some u then W.arrOfList r c u es else E.fail
  | .arrToList, es => E.bind (E.ofOpt (elemOf c t)) fun u => W.arrToList r c t u es
  | .listRevAppend, [a, b] =>
    if (elemOf c t).isNone then E.fail
    else if b matches .null then W.listRev r c t a else W.listRevOnto r c t a b
  | _, _ => E.fail

end
end Leanto.Backend.Typed
