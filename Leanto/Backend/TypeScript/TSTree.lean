import Leanto.Backend.TypeScript.TSSyntax
import Leanto.Frontend.Translate
import Leanto.Verification.JS
/-!
# JavaScript trees to trees of TypeScript's syntax

All that is decided about how generated code is written: `expr` for an expression, `stmts` for statements. These are total
functions, so that what they write can be proved to mean what the tree of Leanto/Verification/JS.lean means.
-/
namespace Leanto.Backend.TypeScript
open Leanto.Frontend Leanto.Verification Leanto.Core

/-- `rt.f`, or a function's own name. -/
def path (f : String) : X :=
  if f.toList.contains '.' then match f.splitOn "." with | x :: fs => fs.foldl .mem (.id x) | [] => .id f else .id f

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
  | o => rt (opName o)

/-- `!e`, where `x` is how `e` is written. -/
def negate (e : JE) (x : X) : X :=
  match e, x with
  | .isNull _, .bin _ a b | .eqs _ _, .bin _ a b => .bin "!==" a b
  | .ncmp .eq _ _, .bin _ a b | .prim .natEq [_, _], .bin _ a b | .prim .intEq [_, _], .bin _ a b | .prim .strEq [_, _], .bin _ a b => .bin "!==" a b
  -- of BigInts and whole numbers, `<` and `>=` are each other's opposite
  | .ncmp .lt _ _, .bin _ a b | .prim .natLt [_, _], .bin _ a b | .prim .intLt [_, _], .bin _ a b => .bin ">=" a b
  | .ncmp .le _ _, .bin _ a b | .prim .natLe [_, _], .bin _ a b | .prim .intLe [_, _], .bin _ a b => .bin ">" a b
  | _, x => .not x

mutual
def expr (e : JE) : X :=
  match e with
  | .var x => .id x
  | .big i _ => if i < 0 then .neg (.big i.natAbs) else .big i.natAbs
  | .num n char => .num n char
  | .ncmp o a b => .bin (match o with | .lt => "<" | .le => "<=" | .eq => "===") (expr a) (expr b)
  | .str s => .str s
  | .bool b => .bool b
  | .null => .null
  | .obj fs es => .obj (fs.zipWith (fun f x => (some f, x)) (exprs es))
  | .arr es => .arr (exprs es)
  | .spread b fs es => .obj ((none, expr b) :: fs.zipWith (fun f x => (some f, x)) (exprs es))
  | .mem e f => .mem (expr e) f
  | .idx e i => .idx (expr e) (.num i false)
  | .isNull e => .bin "===" (expr e) .null
  | .eqs e s => .bin "===" (expr e) (.str s)
  | .not e => negate e (expr e)
  | .and a b => .bin "&&" (expr a) (expr b)
  | .or a b => .bin "||" (expr a) (expr b)
  | .cond c a b => .cond (expr c) (expr a) (expr b)
  | .call f es => .call (path f) (exprs es)
  | .host f es => .call (expr f) (exprs es)
  | .prim o es => opX o (exprs es)
def exprs : List JE → List X
  | [] => []
  | e :: es => expr e :: exprs es
end

/-- Without `as const` TypeScript forgets that a pair has two parts, and which tag a value has. -/
partial def needsConst : JE → Bool
  | .arr _ | .str _ => true
  | .obj _ es | .spread _ _ es => es.any needsConst
  | _ => false

/-- An expression that is given a name: the types of its parts are kept as they are written. -/
def named (e : JE) : X :=
  match e with
  | .obj .. | .arr _ | .spread .. => if needsConst e then .as (expr e) "const" else expr e
  | .cond c a b => .cond (expr c) (named a) (named b)
  | e => expr e

/-- `b` always returns, or goes round the loop. -/
partial def leaves (b : List JS) : Bool :=
  match b.getLast? with
  | some (.ret _) | some .cont => true
  | some (.ifS _ a []) => leaves a && false
  | some (.ifS _ a b) => leaves a && leaves b
  | some (.switch _ cs d) => cs.all (fun c => leaves c.2) && leaves d
  | some (.block b) => leaves b
  | _ => false

/-- What `e` says of its value's constructor is less than its type does: TypeScript would take it for the whole type. -/
partial def written : JE → Bool
  | .null | .arr _ | .str _ | .obj .. | .spread .. => true
  | .cond _ a b => written a || written b
  | _ => false
/-- `e`, given a name. `T`: the text of a type that has several constructors somewhere, if it does. -/
def value (T : Ty → Option String) (t : Option Ty) (e : JE) : X :=
  match t.bind T with
  | some ty => if written e then .as (expr e) ty else expr e
  | none => named e

/-- What the code before has found: `key`, a constructor's name, is `name`, or isn't. TypeScript knows it too, and refuses to
test it again. -/
structure Fact where
  key : String
  name : String
  is : Bool
def told (F : List Fact) (key n : String) : Option Bool :=
  F.findSome? fun f => if f.key != key then none else if f.name == n then some f.is else if f.is then some false else none
/-- The variables that a statement gives a value. -/
partial def sets : JS → List String
  | .set x _ | .const x _ _ | .decl x _ => [x]
  | .block b => b.flatMap sets
  | .ifS _ a b => (a ++ b).flatMap sets
  | .switch _ cs d => (cs.flatMap (·.2) ++ d).flatMap sets
  | _ => []
def forget (s : JS) (F : List Fact) : List Fact :=
  let xs := sets s
  F.filter fun f => !xs.any fun x => f.key == x || f.key.startsWith (x ++ ".") || f.key.startsWith (x ++ "[")

/-- `ss`, the statements `b` as they are written, in braces if they name anything. -/
def inBraces (b : List JS) (ss : List S) : List S :=
  if b.any fun | .const .. | .decl .. => true | _ => false then [.block ss] else ss
/-- An `else`, if there is anything in it. -/
def orElse (b : List JS) (ss : List S) : Option (List S) := if b.isEmpty then none else some ss
/-- A `switch`: `dl` are the default's statements, and `cs` the cases that are left, each with whether it always leaves. -/
def switchS (k : JE) (cs : List (String × List S × Bool)) (dl : List S) : List S :=
  -- cases that do what the default does are the default; cases that do the same are written together
  match cs.filter (·.2.1 != dl) with
  | [] => dl
  | [(n, b, out)] =>
    let c := X.bin "===" (expr k) (.str n)
    if out then .ifS c b none :: dl else [.ifS c b (some dl)]
  | cs =>
    let groups := cs.foldl (init := ([] : List (List String × List S))) fun gs (n, b, out) =>
      let b := if out then b else b ++ [.brk]
      if gs.any (·.2 == b) then gs.map fun g => if g.2 == b then (g.1 ++ [n], b) else g else gs ++ [([n], b)]
    [.switch (expr k) groups dl]

mutual
/-- Some statements, as they are written. `last`: they are the end of the loop's body, where `continue` says nothing. -/
def stmts (T : Ty → Option String) (Γ : List (String × Ty)) (F : List Fact) (last : Bool) (ss : List JS) : List S :=
  match ss with
  | [] => []
  | s :: r => stmtS T Γ F (last && r.isEmpty) s ++
    stmts T (match s with | .const x t _ | .decl x t => (x, t) :: Γ | _ => Γ) (forget s F) last r
def stmtS (T : Ty → Option String) (Γ : List (String × Ty)) (F : List Fact) (last : Bool) (s : JS) : List S :=
  match s with
  | .const x t e => [.const x (value T (some t) e)]
  | .decl x _ => [.decl x]
  | .set x e => [.set x (value T (Γ.lookup x) e)]
  | .ret e => [.ret (expr e)]
  | .cont => if last then [] else [.cont]
  | .block b => inBraces b (stmts T Γ F false b)
  | .ifS (.eqs k n) a b =>
    let key := (expr k).text.1
    match told F key n with
    | some true => inBraces a (stmts T Γ F false a)
    | some false => inBraces b (stmts T Γ F false b)
    | none => [.ifS (expr (.eqs k n)) (stmts T Γ (⟨key, n, true⟩ :: F) false a) (orElse b (stmts T Γ (⟨key, n, false⟩ :: F) false b))]
  | .ifS c a b => [.ifS (expr c) (stmts T Γ F false a) (orElse b (stmts T Γ F false b))]
  | .switch k cs d =>
    let key := (expr k).text.1
    switchS k (casesS T Γ F key cs) (stmts T Γ (cs.map (fun (n, _) => ⟨key, n, false⟩) ++ F) false d)
/-- The cases of a `switch` on `key` that it can still be. -/
def casesS (T : Ty → Option String) (Γ : List (String × Ty)) (F : List Fact) (key : String) (cs : List (String × List JS)) :
    List (String × List S × Bool) :=
  match cs with
  | [] => []
  | (n, b) :: cs =>
    let rest := casesS T Γ F key cs
    if told F key n == some false then rest else (n, stmts T Γ (⟨key, n, true⟩ :: F) false b, leaves b) :: rest
end

end Leanto.Backend.TypeScript
