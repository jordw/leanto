import Leanto.Backend.Ruby.RbRtTree
import Leanto.Backend.Ruby.RbRuntime
/-!
# What rt.rb does

`rt` is the functions of the runtime (RbRtTree.lean) that the proofs have words for. The theorems (RbRtProof.lean) are about `rt`. What those
functions do is Dyn/Rt.lean's to say, with what is Ruby's own (`rbLib`). Trusted: that Ruby does this, and that it reads rt.rb as the tree.

* An array has a tuple's values. A string is one of UTF-8 that is valid.
* What `refuse` is given, the text of an error, is left out; that it raises is all that is said.
* A block is a function that is given last, as `&`; `yield` calls it.
-/
namespace Leanto.Backend.Ruby.Rt
open Lean Check.Read
open Leanto.Backend.Dyn (Val Env clsVal)
open Leanto.Backend.Dyn.Rt

/-! ## The methods and classes -/

/-- Those that the proofs have words for, and the others' names. -/
def modelled (fs : List RtFn) : List Func × List String := fs.foldr (fun f (out, no) => match f.erase with | some g => (g :: out, no) | none => (out, f.name :: no)) ([], [])
/-- By their names in generated code: those that hold something. -/
def classesOf (cs : List RtClass) : List Dyn.Cls := (cs.filter (!·.fields.isEmpty)).map fun c =>
  { name := "Rt::" ++ c.name, params := c.fields, inits := c.fields.map fun f => (f, .id f), copies := c.copies }

deriving instance ToExpr for Dyn.Cls

elab "rb_rt_classes" : term => return toExpr (classesOf rtClasses')
elab "rb_rt_functions" : term => do
  -- (that it raises is said of `refuse`)
  unless rtFns.any fun f => f.name == "refuse" && f.body matches [.raise (.new "::ArgumentError" [_]) false] do throwError "rt.rb's refuse does something else"
  return toExpr (modelled rtFns).1
/-- `rb_rt_function "f"`: the function `f` of rt.rb, written out. -/
elab "rb_rt_function " n:str : term => do
  let some f := (modelled rtFns).1.find? (·.name == n.getString) | throwError "rt.rb has no function {n.getString} that the model has words for: {(modelled rtFns).2}"
  return toExpr f

/-- The functions of rt.rb. -/
def rt : List Func := rb_rt_functions
/-- Its classes. -/
@[reducible] def classes : List Dyn.Cls := rb_rt_classes

/-! ## What Ruby has -/

def ints? : List Val → Option (List Int) | [] => some [] | .int i :: vs => (ints? vs).map (i :: ·) | _ => none
/-- `==`; an object of another kind is no `true` or `false`, and of two classes it is asked whether they are one. -/
def binop (o : String) (a b : Val) : Option Val :=
  if o = "==" then match a, b with
    | .bool a, .bool b => some (.bool (a == b))
    | _, .bool _ => some (.bool false)
    | .data "class" [(a, .nil)], .data "class" [(b, .nil)] => some (.bool (a == b))
    | a, b => Model.binop o a b
  else Model.binop o a b
/-- A method that takes nothing. -/
def field (v : Val) (f : String) : Option Val := match v with
  | .int i =>
    if f = "zero?" then some (.bool (decide (i = 0))) else if f = "negative?" then some (.bool (decide (i < 0))) else if f = "abs" then some (.int (Correctness.Runtime.Ruby.HostRbAbs i))
    else if f = "bit_length" then (if 0 ≤ i then some (.int (Model.Runtime.HostRbBitLength i.toNat)) else none) else none
  | .str s =>
    if f = "codepoints" then some (.tup (s.toList.map fun c => .int c.toNat)) else if f = "encoding" then some (clsVal "::Encoding::UTF_8")
    else if f = "valid_encoding?" then some (.bool true) else none
  | .tup vs =>
    if f = "length" then some (.int vs.length) else if f = "empty?" then some (.bool vs.isEmpty) else if f = "dup" then some (.tup vs)
    else if f = "min" then (ints? vs).bind fun is => is.min?.map .int else none
  | .data _ fs => fs.lookup f
  | _ => none
/-- A method that takes something. `is`: whether a value is of a class. -/
def method (is : Val → String → Bool) (v : Val) (m : String) (vs : List Val) : Option (Out Val) := match m, v, vs with
  | "div", .int a, [.int b] => if b = 0 then none else some (.ok (.int (Correctness.Runtime.Ruby.HostRbFloorDiv a b)))
  | "is_a?", v, [c] => (Model.cls? c).map fun c => .ok (.bool (is v c))
  | "all?", .tup vs, [c] => (Model.cls? c).map fun c => .ok (.bool (vs.all (is · c)))
  | "include?", .tup vs, [.sym s] => (Model.syms? vs).map fun ss => .ok (.bool (ss.contains s))
  | "pack", .tup vs, [.str f] => if f = "U*" then (Model.chars? vs).map fun ns => .ok (.str (String.ofList (ns.map Char.ofNat))) else none
  | _, _, _ => none
/-- An index isn't negative, and is that of an element. -/
def setIn (l i v : Val) : Option Val := match l, i with | .tup vs, .int i => if 0 ≤ i ∧ i.toNat < vs.length then some (.tup (vs.set i.toNat v)) else none | _, _ => none
def pushIn (l v : Val) : Option Val := match l with | .tup vs => some (.tup (vs ++ [v])) | _ => none
/-- `xs[i, n]`: `n` elements from the one at `i`. -/
def slice : Val → Val → Val → Option Val
  | .tup vs, .int i, .int n => if 0 ≤ i ∧ i.toNat ≤ vs.length ∧ 0 ≤ n then some (.tup ((vs.drop i.toNat).take n.toNat)) else none | _, _, _ => none
def new (t : String) (vs : List Val) : Option Val := (classes.find? (·.name == t)).bind fun c => if c.params.length = vs.length then some (.data t (c.params.zip vs)) else none
/-- Ruby. -/
@[reducible] def rbLib (is : Val → String → Bool) : Lib where
  global := Model.global
  int k s := if s = "" then some (.int k) else none
  unop := Model.unop
  binop := binop
  field := field
  index := Model.index
  slice := slice
  isA := is
  builtin f _ := if f = "refuse" then some (.raised "ArgumentError") else none
  method := method is
  new := new
  arr := .tup
  mapped := .tup
  iter | .tup vs => some vs | _ => none
  setIn := setIn
  pushIn := pushIn

/-- rt.rb, given what class a value is of, and what the blocks that are passed to it answer. -/
def rtMod (is : Val → String → Bool) (h : Nat → List Val → Option Val) : Mod := ⟨rt, rbLib is, h⟩
end Leanto.Backend.Ruby.Rt
