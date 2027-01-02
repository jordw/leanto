import Leanto.Backend.Dyn.Rt
import Leanto.Backend.Java.JavaRuntime
import Leanto.Backend.Java.JavaModel
import Leanto.Backend.Java.JavaRtTree
/-!
# What Rt.java does

`rt` is the static methods of the runtime (JavaRtTree.lean) that the proofs have words for, without their types (`modelled`). The theorems
(JavaRtProof.lean) are about `rt`. What those methods do is Dyn/Rt.lean's to say, with what is Java's own (`javaLib`). Trusted: that Java does
this, and that it reads Rt.java as the tree.

* An `int` is 32 bits, a `long` 64 and a `char` 16. An `Array`, an `Object[]` and a `java.util.List` have a tuple's values; no array and
  no string is of 2 ^ 31 or more: of the length of one nothing is said.
* A string is one that has no half of a surrogate pair, and its indexes are of its UTF-16 units. A `StringBuilder` is the string in it.
* One is cast to `Array<A>` that is an `Array`.
-/
namespace Leanto.Backend.Java.Rt
open Lean Check.Code
open Leanto.Backend.Dyn (Val Env clsVal)
open Leanto.Backend.Dyn.Rt
open Correctness.Runtime.TSString (enc codePointAt)

/-! ## The methods and classes -/

/-- An expression without its types. `new Array<>(r)` is `r`. -/
partial def exprOf (e : Ast.E) : Option X := do
  let all (es : List Ast.E) : Option (List X) := es.mapM exprOf
  match e with
  | .id x => return .id x
  | .int n long => return .int n (if long then "L" else "")
  | .str s => return .str s
  | .un o e => return .un o (← exprOf e)
  | .bin "==" e (.id "null") => return .isNull (← exprOf e)
  | .bin "!=" e (.id "null") => return .un "!" (.isNull (← exprOf e))
  | .bin o a b => return .bin o (← exprOf a) (← exprOf b)
  | .cond q a b => return .cond (← exprOf q) (← exprOf a) (← exprOf b)
  -- (a check that is passed in)
  | .call (.mem (.id "bad") "test") es => return .call (.id "bad") (← all es)
  | .call (.id f) es => return .call (.id f) (← all es)
  | .call (.mem e m) es => return .call (.mem (← exprOf e) m) (← all es)
  | .mem e f => return .mem (← exprOf e) f
  | .idx e i => return .idx (← exprOf e) (← exprOf i)
  | .new "Array" true [e] => exprOf e
  | .new "List" true es => return .new "Rt.List" (← all es)
  | .new c false es => return .call (.id s!"new {c}") (← all es)
  | .array (.app "Object" []) n => return .call (.id "new Object[]") [← exprOf n]
  | .type (.arr (.app "Object" [])) => return .cls "Object[]"
  | .cast (.app "Array" [.app "A" []]) (.id x) => return .id x
  | _ => none
/-- The statements that it is. -/
partial def stmtOf (s : Ast.S) : Option (List St) := do
  let body (b : List Ast.S) : Option (List St) := return (← b.mapM stmtOf).flatten
  match s with
  | .decl x _ (some e) | .set (.id x) e => return [.set x (← exprOf e)]
  | .set (.idx (.id r) i) e => return [.setAt r (← exprOf i) (← exprOf e)]
  | .ret e => return [.ret (← exprOf e)]
  | .throw e => return [.raise (← exprOf e)]
  | .run (.call (.mem (.id b) "appendCodePoint") [e]) => return [.push b (← exprOf e)]
  -- (it changes what its third is)
  | .run e@(.call (.id "System.arraycopy") [_, _, .id r, _, _]) => return [.set r (← exprOf e)]
  | .ifS (.is (.id x) t (some y)) a [] => return [.ifS (.isA (.id x) [t.text] none) (.set y (.id x) :: (← body a)) []]
  | .ifS q a b => return [.ifS (← exprOf q) (← body a) (← body b)]
  | .whileS q b => return [.whileS (← exprOf q) (← body b)]
  | _ => none
/-- (One of any number of arguments is for other code.) -/
def funcOf (m : Ast.Method) : Option Func :=
  if m.params.any (·.2 matches .dots _) then none else return ⟨m.name, m.params.map (·.1), none, (← m.body.mapM stmtOf).flatten⟩
/-- The static methods that the proofs have words for, `Array`'s by its name, and the others' names. -/
def modelled (f : Ast.File) : List Func × List String :=
  let statics (is : List Ast.Item) : List Ast.Method := is.filterMap fun | .method m => if m.mods.endsWith "static" then some m else none | _ => none
  let arrays := f.has.flatMap fun | .cls _ _ "Array" _ _ _ is => statics is | _ => []
  (statics f.has ++ arrays.map fun (m : Ast.Method) => { m with name := "Array." ++ m.name }).foldr (fun m (out, no) => match funcOf m with | some g => (g :: out, no) | none => (out, m.name :: no)) ([], [])
/-- What holds something, by its name in generated code: the records, and `Map`, which keeps what it is made with and gives it, as a record does. -/
def classesOf (f : Ast.File) : Except String (List Dyn.Cls) := do
  let made (n : String) (fs : List (String × Ast.Ty)) : Dyn.Cls := { name := "Rt." ++ n, params := fs.map (·.1), inits := fs.map fun (x, _) => (x, .id x) }
  return (← f.has.mapM fun
    | .record _ _ n _ fs _ is => do
      if is.any (fun | .ctor .. => true | .method m => fs.any (·.1 == m.name) | _ => false) then throw s!"{n} makes something of what it is given"
      return [made n fs]
    | .cls _ _ "Map" _ _ _ is => do
      let [(ps, b)] := is.filterMap (fun | .ctor _ _ _ ps b => some (ps.getD [], b) | _ => none) | throw "Map is made in more than one way"
      unless b == ps.map (fun (x, _) => .set (.mem (.id "this") x) (.id x)) do throw "Map makes something of what it is given"
      for (x, _) in ps do unless is.any (fun | .method m => m.name == x && m.params.isEmpty && m.body == [.ret (.id x)] | _ => false) do throw s!"Map doesn't give its {x}"
      return [made "Map" ps]
    | _ => return []).flatten
/-- What is taken for granted of `Array` and `TWO_64`, and isn't so. -/
def notSo (f : Ast.File) : List String :=
  let arrays := f.has.flatMap fun | .cls _ _ "Array" _ _ _ is => is | _ => []
  let gives (m : String) (ps : List String) (e : Ast.E) : Bool := arrays.any fun | .method n => n.name == m && n.params.map (·.1) == ps && n.body == [.ret e] | _ => false
  (if arrays.any fun | .ctor _ _ _ (some [("xs", _)]) b => b == [.set (.mem (.id "this") "xs") (.id "xs")] | _ => false then [] else ["new Array<>(xs)"]) ++
    (if gives "get" ["i"] (.cast (.name "A") (.idx (.id "xs") (.id "i"))) then [] else ["xs.get(i)"]) ++ (if gives "size" [] (.mem (.id "xs") "length") then [] else ["xs.size()"]) ++
    (if f.has.any fun | .field _ _ _ "TWO_64" (some e) => e == .call (.mem (.id "BigInteger.ONE") "shiftLeft") [.int 64] | _ => false then [] else ["TWO_64"]) ++ f.odd

/-! ## As a term -/

deriving instance ToExpr for Dyn.Cls

elab "java_rt_classes" : term => do match classesOf file with | .ok cs => return toExpr cs | .error e => throwError "Rt.java: {e}"
elab "java_rt_functions" : term => do
  unless (notSo file).isEmpty do throwError "Rt.java doesn't have what is taken for granted of it: {notSo file}"
  return toExpr (modelled file).1
/-- `java_rt_function "f"`: the method `f` of Rt.java, written out. -/
elab "java_rt_function " n:str : term => do
  let some f := (modelled file).1.find? (·.name == n.getString) | throwError "Rt.java has no method {n.getString} that the model has words for: {(modelled file).2}"
  return toExpr f

/-- The static methods of Rt.java. -/
def rt : List Func := java_rt_functions
/-- What it has that holds something. -/
@[reducible] def classes : List Dyn.Cls := java_rt_classes

/-! ## What Java has -/

/-- An `int`, of a number that is none too great. -/
def int? (n : Nat) : Option Val := if n < 2 ^ 31 then some (.fix 32 n) else none
def global (x : String) : Option Val := if x = "BigInteger.ZERO" then some (.int 0) else if x = "BigInteger.ONE" then some (.int 1) else if x = "TWO_64" then some (.int (2 ^ 64)) else Model.global x
/-- `/` and `%` go towards zero; the others are as generated code has them. -/
def binop (o : String) (a b : Val) : Option Val :=
  if o = "/" ∨ o = "%" then match a, b with
    | .fix v a, .fix w b => if v = w ∧ Model.signed w b ≠ 0 then
        some (.fix w ((if o = "/" then (Model.signed w a).tdiv (Model.signed w b) else (Model.signed w a).tmod (Model.signed w b)) % 2 ^ w).toNat) else none
    | _, _ => none
  else Model.binop o a b
def field (v : Val) (f : String) : Option Val := match v with
  | .tup vs => if f = "xs" then some (.tup vs) else if f = "length" then int? vs.length else none
  | .data _ fs => fs.lookup f
  | _ => none
/-- The index that an `int` is, where it is no less than zero. -/
def at? : Val → Option Nat | .fix 32 n => if n < 2 ^ 31 then some n else none | _ => none
/-- `s.codePointBefore(i)`; its index is no less than 1. -/
def before (s : String) (i : Nat) : Option Val := if 0 < i ∧ i ≤ (enc s.toList).length then some (.fix 32 (Model.Runtime.codePointBefore (enc s.toList) i)) else none
def method (v : Val) (m : String) (vs : List Val) : Option Val := match v, vs with
  | .int a, [] =>
    if m = "signum" then some (Model.sign a) else if m = "abs" then some (.int a.natAbs)
    else if m = "bitLength" then (if 0 ≤ a then int? (Model.Runtime.bitLength a.toNat) else none)
    else if m = "longValue" then some (.fix 64 (a % 2 ^ 64).toNat) else if m = "intValue" then some (.fix 32 (a % 2 ^ 32).toNat) else none
  | .int a, [.int b] =>
    if m = "compareTo" then some (Model.sign (a - b)) else if m = "add" then some (.int (a + b)) else if m = "subtract" then some (.int (a - b))
    else if m = "divide" then (if b = 0 then none else some (.int (a.tdiv b))) else if m = "mod" then (if 0 < b then some (.int (a % b)) else none)
    else if m = "divideAndRemainder" then (if b = 0 then none else some (.tup [.int (a.tdiv b), .int (a.tmod b)])) else none
  | .tup us, [] => if m = "size" then int? us.length else if m = "clone" ∨ m = "toArray" then some (.tup us) else none
  | .tup us, [i] => if m = "get" then (at? i).bind (us[·]?) else none
  | .str s, [] => if m = "length" then int? (enc s.toList).length else if m = "toString" then some (.str s) else none
  | .str s, [i] => (at? i).bind fun i =>
    if m = "codePointBefore" then before s i
    else if i < (enc s.toList).length then
      (if m = "codePointAt" then some (.fix 32 (codePointAt (enc s.toList) i)) else if m = "charAt" then some (.fix 16 (enc s.toList)[i]!) else none)
    else none
  | _, _ => none
def builtin (f : String) (vs : List Val) : Option Val := match vs with
  | [.fix w n] =>
    if f = "BigInteger.valueOf" then some (.int (Model.signed w n))
    else if f = "Character.charCount" then (if w = 32 then some (.fix 32 (Model.Runtime.charCount n)) else none)
    else if f = "Character.isSurrogate" then (if w = 16 then some (.bool (decide (0xD800 ≤ n ∧ n ≤ 0xDFFF))) else none)
    else if f = "Character.isHighSurrogate" then (if w = 16 then some (.bool (decide (0xD800 ≤ n ∧ n ≤ 0xDBFF))) else none)
    else if f = "Character.isLowSurrogate" then (if w = 16 then some (.bool (decide (0xDC00 ≤ n ∧ n ≤ 0xDFFF))) else none)
    else if f = "new Object[]" then (at? (.fix w n)).map fun n => .tup (List.replicate n .nil)
    else none
  | [] => if f = "new StringBuilder" then some (.str "") else none
  | [.fix 32 a, .fix 32 b] => if f = "Math.min" ∧ a < 2 ^ 31 ∧ b < 2 ^ 31 then some (.fix 32 (min a b)) else none
  -- (the class is that of what it makes)
  | .tup us :: n :: more => if f = "Arrays.copyOf" then (at? n).map fun n => .tup (Model.Runtime.copyOf us n)
    else match more with
      | [b] => if f = "Arrays.copyOfRange" then (at? n).bind fun a => (at? b).bind fun b => if a ≤ b ∧ b ≤ us.length then some (.tup ((us.drop a).take (b - a))) else none else none
      | [.tup r, j, k] => if f = "System.arraycopy" then (at? n).bind fun i => (at? j).bind fun j => (at? k).bind fun k =>
          if i = 0 ∧ k = us.length ∧ j + k ≤ r.length then some (.tup (Model.Runtime.arraycopy us r j)) else none else none
      | _ => none
  | _ => none
/-- An index is that of an element. -/
def setIn (l i v : Val) : Option Val := match l with | .tup vs => (at? i).bind fun i => if i < vs.length then some (.tup (vs.set i v)) else none | _ => none
/-- `b.appendCodePoint(c)`, of a character. -/
def pushIn (l v : Val) : Option Val := match l, v with | .str s, .fix 32 c => if c.isValidChar then some (.str (s ++ String.singleton (Char.ofNat c))) else none | _, _ => none
def new (t : String) (vs : List Val) : Option Val := (classes.find? (·.name == t)).bind fun c => if c.params.length = vs.length then some (.data t (c.params.zip vs)) else none
/-- Java. `mine`: whether an array that another passes in is an `Array`, or another `java.util.List`. -/
@[reducible] def javaLib (mine : Bool) : Lib where
  global := global
  int := Model.int
  unop := Model.unop
  binop := binop
  field := field
  index a i := match a with | .tup vs => (at? i).bind (vs[·]?) | _ => none
  isA v t := if t = "Array<?>" then mine && (v matches .tup _) else false
  builtin f vs := ok (builtin f vs)
  method v m vs := ok (method v m vs)
  new := new
  arr := .tup
  mapped := .tup
  iter _ := none
  setIn := setIn
  pushIn := pushIn

/-- Rt.java, given what the checks that are passed to it answer. -/
def rtMod (mine : Bool) (h : Nat → List Val → Option Val) : Mod := ⟨rt, javaLib mine, h⟩
end Leanto.Backend.Java.Rt
