import Leanto.Backend.Dyn.Tree
/-!
# Operations of Python, Ruby and Java

`common`: those that the three write alike, but for names: calls of the runtime, lists and arrays. `whole`: these and the others, for Python and
Ruby, whose numbers are all of one kind. OpsProof.lean and WholeProof.lean have the proofs.
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read Leanto.Backend.Tree Leanto.Backend.Dyn

/-- How a language writes what `common` has. -/
structure Words where
  -- functions of the runtime
  natSub : String
  natDiv : String
  natMod : String
  intDiv : String
  intMod : String
  intToNat : String
  chars : String
  string : String
  charOfNat : String
  arrSet : String
  array : String
  list : String
  reverse : String
  reverseOnto : String
  -- and what the three write each in its own way
  null : X
  empty : X
  repr : X → X
  size : X → X
  push : X → X → X
  append : X → X → X
  slice : X → X → X → X

section
variable (S : Words) (r : Rec) (c : Cx)
/-- A call at arguments of these types. -/
def fnOf (f : String) (ts : List Ty) (es : List JE) : Option X := do some (.call (.id f) (← all (r c) ts es))
def common (t : Ty) (o : Op) (es : List JE) : Option X := match o, es with
  | .natSub, es => fnOf r c S.natSub [.nat, .nat] es
  | .natDiv, es => fnOf r c S.natDiv [.nat, .nat] es
  | .natMod, es => fnOf r c S.natMod [.nat, .nat] es
  | .intDiv, es => fnOf r c S.intDiv [.int, .int] es
  | .intMod, es => fnOf r c S.intMod [.int, .int] es
  | .strAppend, [a, b] => two r c "+" .str a b
  | .intOfNat, [a] => r c .nat a
  | .intToNat, es => fnOf r c S.intToNat [.int] es
  | .strChars, es => if elemOf c (listOf .char) = some .char then fnOf r c S.chars [.str] es else none
  | .strOfChars, es => if elemOf c (listOf .char) = some .char then fnOf r c S.string [listOf .char] es else none
  | .natRepr, [a] => do some (S.repr (← r c .nat a))
  | .charOfNat, es => fnOf r c S.charOfNat [.nat] es
  | .arrEmpty _, [] => some S.empty
  | .arrSize, [a] => do let (u, x) ← on r c a; if (arrOf u).isSome then some (S.size x) else none
  | .arrSet, es => do fnOf r c S.arrSet [t, .nat, ← arrOf t] es
  | .arrPush, [a, x] => do let u ← arrOf t; some (S.push (← r c t a) (← r c u x))
  | .arrAppend, [a, b] => if (arrOf t).isSome then do some (S.append (← r c t a) (← r c t b)) else none
  | .arrSlice, [a, i, j] => if (arrOf t).isSome then do some (S.slice (← r c t a) (← r c .nat i) (← r c .nat j)) else none
  | .listRevAppend, [a, b] => if (elemOf c t).isNone then none else if b matches .null then fnOf r c S.reverse [t] [a] else fnOf r c S.reverseOnto [t, t] [a, b]
  | .arrOfList, [.null] => if (arrOf t).isSome then some (.call (.id S.array) [S.null]) else none
  | .arrOfList, [a] => do
    let u ← arrOf t
    -- (a list that is written out says nothing of its type)
    let l := (ty c a).getD (listOf u)
    if elemOf c l = some u then fnOf r c S.array [l] [a] else none
  | .arrToList, [a] => do fnOf r c S.list [.arr (← elemOf c t)] [a]
  | _, _ => none

end

/-- `div`: the operator that divides. -/
def whole (S : Words) (div : String) (r : Rec) (c : Cx) (t : Ty) (o : Op) (es : List JE) : Option X := match o, es with
  | .natAdd, [a, b] => two r c "+" .nat a b | .intAdd, [a, b] => two r c "+" .int a b
  | .natMul, [a, b] => two r c "*" .nat a b | .intMul, [a, b] => two r c "*" .int a b
  | .intSub, [a, b] => two r c "-" .int a b
  | .natDiv, [a, b] => if positive b then two r c div .nat a b else common S r c t .natDiv [a, b]
  | .natMod, [a, b] => if positive b then two r c "%" .nat a b else common S r c t .natMod [a, b]
  | .intDiv, [a, b] => if positive b then two r c div .int a b else common S r c t .intDiv [a, b]
  | .intMod, [a, b] => if positive b then two r c "%" .int a b else common S r c t .intMod [a, b]
  | .natLt, [a, b] => two r c "<" .nat a b | .intLt, [a, b] => two r c "<" .int a b
  | .natLe, [a, b] => two r c "<=" .nat a b | .intLe, [a, b] => two r c "<=" .int a b
  | .natEq, [a, b] => two r c "==" .nat a b | .intEq, [a, b] => two r c "==" .int a b
  | .strEq, [a, b] => two r c "==" .str a b
  | .strLt, [a, b] => two r c "<" .str a b
  | .charToNat, [a] => r c .char a
  | .uToNat w, [a] => r c (.u w) a
  | .uOfNat w, [a] => if ToJS.width w then exOfNat r c w a else none
  | .uAdd w, [a, b] => do some (low w (← two r c "+" (.u w) a b))
  | .uSub w, [a, b] => do some (low w (← two r c "-" (.u w) a b))
  | .uMul w, [a, b] => do some (low w (← two r c "*" (.u w) a b))
  | .uXor w, [a, b] => two r c "^" (.u w) a b
  | .uShr w, [a, b] => do if ToJS.width w then some (.bin ">>" (← r c (.u w) a) (← exBy r c w b)) else none
  | .arrGet, [a, i] => do let (u, x) ← on r c a; if (arrOf u).isSome then some (.idx x (← r c .nat i)) else none
  | o, es => common S r c t o es
end Leanto.Backend.Dyn.Tree
