import Leanto.Backend.TypeScript.TSSyntax
import Leanto.Backend.Check.Same
import Leanto.Frontend.Translate
import Leanto.Verification.JS
/-!
# JavaScript trees to trees of TypeScript's syntax

How generated code is written: `expr` for an expression, and what its statements (TSStmts.lean) are put together with. `expr` is a total
function, so that what it writes can be proved to mean what the tree of Leanto/Verification/JS.lean means.
-/
namespace Leanto.Backend.TypeScript
open Leanto.Frontend Leanto.Verification Leanto.Core
open Check.Read (X S oneSs)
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
  | .arrGet => .cast "" (.idx a (global "Number" b))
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
  | _, x => .un "!" x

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
  | .big i _ => if i < 0 then .un "-" (.int i.natAbs "n") else .int i.natAbs "n"
  | .num n char => if char then .chr n else .int n
  | .ncmp o a b => .bin (match o with | .lt => "<" | .le => "<=" | .eq => "===") (expr C a) (expr C b)
  | .str s => .str s
  | .bool b => X.bool b
  | .null => .sym "null"
  | .obj fs es => .obj "" (fs.zip (exprs C es))
  | .arr es => .arr (exprs C es)
  | .spread b fs es => .obj "" (("", .dots (expr C b)) :: fs.zip (exprs C es))
  | .mem e f => .mem (expr C e) f
  | .idx e i => .idx (expr C e) (.int i)
  | .isNull e => .bin "===" (expr C e) (.sym "null")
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
  | .obj .. | .arr _ | .spread .. => if needsConst e then .cast "const" (expr C e) else expr C e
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
  | some ty => if written e then .cast ty (expr C e) else expr C e
  | none => named C e

/-! ## Statements -/

def S.names : S → Bool | .decl .. => true | _ => false
/-- `ss`, among other statements: in braces if they name anything. -/
def inBraces (ss : List S) : List S := if ss.any S.names then [.block ss] else ss
/-- `b`, the case `n`, with the cases before it: those that do the same are written together. -/
def addCase (n : String) (b : List S) (gs : List (List X × Option String × List S)) : List (List X × Option String × List S) :=
  match gs with
  | [] => [([.str n], none, b)]
  | (ns, y, c) :: gs => if oneSs c b then (ns ++ [.str n], y, c) :: gs else (ns, y, c) :: addCase n b gs
/-- A `switch` on `k`: `dl` are the default's statements, and `cs` the cases that are left, each with whether it always
leaves, as `out` says of the default. -/
def switchS (k : X) (cs : List (String × List S × Bool)) (dl : List S) (out : Bool) : List S :=
  let after := if out && cs.all (fun c => !oneSs c.2.1 dl || c.2.2) then dl else inBraces dl
  -- cases that do what the default does are the default
  match cs.filter (fun c => !oneSs c.2.1 dl) with
  | [] => after
  | [(n, b, out)] =>
    let c := X.bin "===" k (.str n)
    if out then .ifS c b [] :: after else [.ifS c b dl]
  | cs => [.switch k (cs.foldl (init := []) fun gs (n, b, out) => addCase n (if out then b else b ++ [.brk]) gs) (some dl)]

end Leanto.Backend.TypeScript
