import Leanto.Backend.TypeScript.TSSyntax
import Leanto.Frontend.Translate
import Leanto.Verification.JS
/-!
# JavaScript trees to trees of TypeScript's syntax

How generated code is written: `expr` for an expression, and what its statements (TSStmts.lean) are put together with. `expr` is a total
function, so that what it writes can be proved to mean what the tree of Leanto/Verification/JS.lean means.
-/
namespace Leanto.Backend.TypeScript
open Leanto.Frontend Leanto.Verification Leanto.Core
attribute [local instance high] Names.dec

/-- A function's own name, or `g.f` for the function `f` of the file `g`. -/
def path (f : String) : X :=
  let l := f.toByteArray.data.toList.map (·.toNat)
  let word (l : List Nat) := String.ofList (l.map Char.ofNat)
  if l.any (Nat.beq · 46) && l.all (Nat.ble · 127) then .mem (.id (word (l.takeWhile fun c => !Nat.beq c 46))) (word ((l.dropWhile fun c => !Nat.beq c 46).drop 1))
  else .id f

/-- An operation at its arguments. -/
def opX (o : Op) (as : List X) : X :=
  let a := as[0]?.getD (.id "")
  let b := as[1]?.getD (.id "")
  let global (f : String) (a : X) : X := .call (.id f) [a]
  let rt (f : String) : X := .call (.mem (.id "rt") f) as
  let w (f : String) (n : Nat) : X := rt s!"{f}{n}"
  match o with
  | .natAdd | .intAdd | .strAppend => .bin "+" a b
  | .natMul | .intMul => .bin "*" a b
  | .intSub => .bin "-" a b
  | .natLt | .intLt => .bin "<" a b
  | .natLe | .intLe => .bin "<=" a b
  | .natEq | .intEq | .strEq => .bin "===" a b
  | .intOfNat | .uToNat 64 => a
  | .charToNat | .uToNat _ => global "BigInt" a
  | .natRepr => .call (.mem a "toString") []
  | .arrEmpty _ => .arr []
  | .arrSize => global "BigInt" (.mem a "length")
  | .arrGet => .bang (.idx a (global "Number" b))
  | .arrAppend => .arr [.dots a, .dots b]
  | .arrSlice => .call (.mem a "slice") [global "Number" b, global "Number" (as[2]?.getD (.id ""))]
  | .arrPush => .arr [.dots a, b]
  | .uOfNat n => w "uOfNat" n | .uAdd n => w "uAdd" n | .uSub n => w "uSub" n | .uMul n => w "uMul" n
  | .uXor n => w "uXor" n | .uShr n => w "uShr" n
  -- (written out, for the proofs: `opName` is made for reading)
  | .natSub => rt "natSub" | .natDiv => rt "natDiv" | .natMod => rt "natMod"
  | .intDiv => rt "intDiv" | .intMod => rt "intMod" | .intToNat => rt "intToNat"
  | .strLt => rt "strLt" | .strChars => rt "strChars" | .strOfChars => rt "strOfChars" | .charOfNat => rt "charOfNat"
  | .arrSet => rt "arrSet" | .arrOfList => rt "arrOfList" | .arrToList => rt "arrToList" | .listRevAppend => rt "listRevAppend"

/-- `!e`, where `x` is how `e` is written. -/
def negate (e : JE) (x : X) : X :=
  match e, x with
  | .isNull _, .bin _ a b | .eqs _ _, .bin _ a b => .bin "!==" a b
  | .ncmp .eq _ _, .bin _ a b | .prim .natEq [_, _], .bin _ a b | .prim .intEq [_, _], .bin _ a b | .prim .strEq [_, _], .bin _ a b => .bin "!==" a b
  -- of BigInts and whole numbers, `<` and `>=` are each other's opposite
  | .ncmp .lt _ _, .bin _ a b | .prim .natLt [_, _], .bin _ a b | .prim .intLt [_, _], .bin _ a b => .bin ">=" a b
  | .ncmp .le _ _, .bin _ a b | .prim .natLe [_, _], .bin _ a b | .prim .intLe [_, _], .bin _ a b => .bin ">" a b
  | _, x => .not x

/-- What a function's code is written in: the names that the module's functions are given, where they aren't their own. -/
structure Cx where
  names : List (String × String) := []
def Cx.name (C : Cx) (f : String) : String := (Names.look f C.names).getD f

/-- The function of rt.ts that checks what a host's function returned, for each result type that can go wrong. -/
def hostCheck : Ty → Option String
  | .nat => some "hostNat" | .int => some "hostInt" | .str => some "hostStr" | .char => some "hostChar"
  | .u 8 => some "hostU8" | .u 16 => some "hostU16" | .u 32 => some "hostU32" | .u 64 => some "hostU64"
  | .data "Bool" => some "hostBool" | _ => none

mutual
def expr (C : Cx) (e : JE) : X :=
  match e with
  | .var x => .id x
  | .big i _ => if i < 0 then .neg (.big i.natAbs) else .big i.natAbs
  | .num n char => .num n char
  | .ncmp o a b => .bin (match o with | .lt => "<" | .le => "<=" | .eq => "===") (expr C a) (expr C b)
  | .str s => .str s
  | .bool b => .bool b
  | .null => .null
  | .obj fs es => .obj (fs.zipWith (fun f x => (some f, x)) (exprs C es))
  | .arr es => .arr (exprs C es)
  | .spread b fs es => .obj ((none, expr C b) :: fs.zipWith (fun f x => (some f, x)) (exprs C es))
  | .mem e f => .mem (expr C e) f
  | .idx e i => .idx (expr C e) (.num i false)
  | .isNull e => .bin "===" (expr C e) .null
  | .eqs e s => .bin "===" (expr C e) (.str s)
  | .not e => negate e (expr C e)
  | .and a b => .bin "&&" (expr C a) (expr C b)
  | .or a b => .bin "||" (expr C a) (expr C b)
  | .cond c a b => .cond (expr C c) (expr C a) (expr C b)
  | .call f es => .call (path (C.name f)) (exprs C es)
  | .host f r es =>
    let call := X.call (expr C f) (exprs C es)
    match f with
    | .var _ => match hostCheck r with
      | some c => .call (.mem (.id "rt") c) [call]
      | none => call
    | _ => call
  | .prim o es => opX o (exprs C es)
def exprs (C : Cx) : List JE → List X
  | [] => []
  | e :: es => expr C e :: exprs C es
end

mutual
/-- Without `as const` TypeScript forgets that a pair has two parts, and which tag a value has. -/
def needsConst : JE → Bool
  | .arr _ | .str _ => true
  | .obj _ es | .spread _ _ es => needsConstL es
  | _ => false
def needsConstL : List JE → Bool
  | [] => false
  | e :: es => needsConst e || needsConstL es
end

/-- An expression that is given a name: the types of its parts are kept as they are written. -/
def named (C : Cx) (e : JE) : X :=
  match e with
  | .obj .. | .arr _ | .spread .. => if needsConst e then .as (expr C e) "const" else expr C e
  | .cond c a b => .cond (expr C c) (named C a) (named C b)
  | e => expr C e

/-- What `e` says of its value's constructor is less than its type does: TypeScript would take it for the whole type. -/
def written : JE → Bool
  | .null | .arr _ | .str _ | .obj .. | .spread .. => true
  | .cond _ a b => written a || written b
  | _ => false
/-- `e`, given a name. `T`: the text of a type that has several constructors somewhere, if it does. -/
def value (C : Cx) (T : Ty → Option String) (t : Option Ty) (e : JE) : X :=
  match t.bind T with
  | some ty => if written e then .as (expr C e) ty else expr C e
  | none => named C e

/-! ## Equality of trees -/

mutual
def X.same (a b : X) : Bool :=
  match a, b with
  | .id x, .id y | .str x, .str y => decide (x = y)
  | .big m, .big n => decide (m = n)
  | .num m c, .num n d => decide (m = n) && c == d
  | .bool a, .bool b => a == b
  | .null, .null => true
  | .obj fs, .obj gs => X.sameF fs gs
  | .arr es, .arr es' => X.sameL es es'
  | .dots a, .dots b | .neg a, .neg b | .not a, .not b | .bang a, .bang b | .typeof a, .typeof b => X.same a b
  | .mem a f, .mem b g | .as a f, .as b g => X.same a b && decide (f = g)
  | .idx a i, .idx b j => X.same a b && X.same i j
  | .call f es, .call g es' => X.same f g && X.sameL es es'
  | .bin o a b, .bin o' a' b' => decide (o = o') && X.same a a' && X.same b b'
  | .cond c a b, .cond c' a' b' => X.same c c' && X.same a a' && X.same b b'
  | _, _ => false
def X.sameL (a b : List X) : Bool :=
  match a, b with
  | [], [] => true
  | x :: a, y :: b => X.same x y && X.sameL a b
  | _, _ => false
def X.sameF (a b : List (Option String × X)) : Bool :=
  match a, b with
  | [], [] => true
  | (f, x) :: a, (g, y) :: b => decide (f = g) && X.same x y && X.sameF a b
  | _, _ => false
end
mutual
def S.same (a b : S) : Bool :=
  match a, b with
  | .const x e, .const y e' | .set x e, .set y e' | .letE x e, .letE y e' | .push x e, .push y e' => decide (x = y) && X.same e e'
  | .decl x, .decl y => decide (x = y)
  | .ret e, .ret e' => X.same e e'
  | .cont, .cont | .brk, .brk => true
  | .block b, .block b' | .loop b, .loop b' => S.sameL b b'
  | .whileS c b, .whileS c' b' | .ifS c b none, .ifS c' b' none => X.same c c' && S.sameL b b'
  | .ifS c a (some b), .ifS c' a' (some b') => X.same c c' && S.sameL a a' && S.sameL b b'
  | .switch k cs d, .switch k' cs' d' => X.same k k' && S.sameC cs cs' && S.sameL d d'
  | .setAt x i e, .setAt y j e' => decide (x = y) && X.same i j && X.same e e'
  | _, _ => false
def S.sameL (a b : List S) : Bool :=
  match a, b with
  | [], [] => true
  | x :: a, y :: b => S.same x y && S.sameL a b
  | _, _ => false
def S.sameC (a b : List (List String × List S)) : Bool :=
  match a, b with
  | [], [] => true
  | (ns, x) :: a, (ms, y) :: b => decide (ns = ms) && S.sameL x y && S.sameC a b
  | _, _ => false
end

/-! ## Statements -/

def S.names : S → Bool | .const .. | .decl .. => true | _ => false
/-- `ss`, among other statements: in braces if they name anything. -/
def inBraces (ss : List S) : List S := if ss.any S.names then [.block ss] else ss
/-- `b`, the case `n`, with the cases before it: those that do the same are written together. -/
def addCase (n : String) (b : List S) (gs : List (List String × List S)) : List (List String × List S) :=
  match gs with
  | [] => [([n], b)]
  | (ns, c) :: gs => if S.sameL c b then (ns ++ [n], c) :: gs else (ns, c) :: addCase n b gs
/-- A `switch` on `k`: `dl` are the default's statements, and `cs` the cases that are left, each with whether it always
leaves, as `out` says of the default. -/
def switchS (k : X) (cs : List (String × List S × Bool)) (dl : List S) (out : Bool) : List S :=
  let after := if out && cs.all (fun c => !S.sameL c.2.1 dl || c.2.2) then dl else inBraces dl
  -- cases that do what the default does are the default
  match cs.filter (fun c => !S.sameL c.2.1 dl) with
  | [] => after
  | [(n, b, out)] =>
    let c := X.bin "===" k (.str n)
    if out then .ifS c b none :: after else [.ifS c b (some dl)]
  | cs => [.switch k (cs.foldl (init := []) fun gs (n, b, out) => addCase n (if out then b else b ++ [.brk]) gs) dl]

end Leanto.Backend.TypeScript
