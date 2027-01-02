import Leanto.Backend.Dyn.Rt
import Leanto.Backend.Check.Quote
import Leanto.Backend.Python.PyModel
import Leanto.Backend.Python.PyRtTree
/-!
# What rt.py does

`rt` is the functions of the runtime that gen writes beside generated code, as `modelled` makes them of its tree (PyRtTree.lean) when this file is
built: without their types. The theorems (PyRtProof.lean) are about `rt`.

What those do is Dyn/Rt.lean's to say, with what is Python's own (`pyLib`). Trusted: that Python does this.
-/
namespace Leanto.Backend.Python.Rt
open Lean Check.Code
open Leanto.Backend.Dyn (Val Env)
open Leanto.Backend.Dyn.Rt

/-! ## The functions and classes -/

/-- Those that the proofs have words for, and the others' names. -/
def modelled (is : List RtItem) : List Func × List String := is.foldr (fun i (fs, no) => match i with
  | .fn f => match f.erase with | some g => (g :: fs, no) | none => (fs, f.name :: no)
  | _ => (fs, no)) ([], [])
/-- By their names in generated code. (`record` is trusted to make them classes whose objects have those fields; `Checked` gives a class a place
that only `bad_map` reads.) -/
def classesOf (is : List RtItem) : List Dyn.Cls := is.filterMap fun
  | .record _ n _ _ fs => some { name := "rt." ++ n, params := fs.map (·.1), inits := fs.map fun (f, _) => (f, .id f) }
  | _ => none

deriving instance ToExpr for Dyn.Cls

elab "rt_classes" : term => return toExpr (classesOf rtItems)
elab "rt_functions" : term => return toExpr (modelled rtItems).1
/-- `rt_function "f"`: the function `f` of rt.py, written out. -/
elab "rt_function " n:str : term => do
  let some f := (modelled rtItems).1.find? (·.name == n.getString) | throwError "rt.py has no function {n.getString} that the model has words for: {(modelled rtItems).2}"
  return toExpr f

/-- The functions of rt.py. -/
def rt : List Func := rt_functions

/-! ## What it does -/

/-- A list, a set, or what `map` and `reversed` give: not a tuple, and with values in it. (No class that is declared has a field of this name.) -/
def holding (kind : String) (vs : List Val) : Val := .data kind [("", .tup vs)]
/-- What a `for` goes through. -/
def iter : Val → Option (List Val)
  | .tup vs => some vs
  | .str s => some (s.toList.map fun c => .str (String.singleton c))
  | .data _ [(k, .tup vs)] => if k = "" then some vs else none
  | _ => none
/-- `type(v)`, by its name; of what isn't Python's, nothing that has one. -/
def typeOf : Val → Val
  | .int _ => .str "int" | .bool _ => .str "bool" | .str _ => .str "str" | .tup _ => .str "tuple"
  | .data u _ => if ["int", "bool", "str", "tuple"].contains u then .nil else .str u
  | _ => .nil
def ints? : List Val → Option (List Int) | [] => some [] | .int i :: vs => (ints? vs).map (i :: ·) | _ => none
def global : String → Option Val
  | "True" => some (.bool true) | "False" => some (.bool false) | "None" => some .nil
  | "int" => some (.str "int") | "bool" => some (.str "bool") | "str" => some (.str "str") | "tuple" => some (.str "tuple")
  | _ => none
/-- Python writes numbers of no more digits (Python reference, "Integer string conversion length limitation"). -/
def maxDigits : Nat := 4300
def writable (n : Nat) : Bool := decide (n < 10 ^ maxDigits)
/-- Python's own functions. -/
def builtin (f : String) (vs : List Val) : Option (Out Val) := match f, vs with
  | "type", [v] => some (.ok (typeOf v))
  | "len", [.tup vs] => some (.ok (.int vs.length))
  | "abs", [.int a] => some (.ok (.int (Correctness.Runtime.Python.HostPyAbs a)))
  | "min", [.tup (v :: vs)] => (ints? (v :: vs)).bind fun is => is.min?.map (.ok <| .int ·)
  | "divmod", [.int a, .int b] => if b = 0 then none else some (.ok (.tup [.int (Int.fdiv a b), .int (Int.fmod a b)]))
  | "str", [.int n] => if 0 ≤ n then (if writable n.toNat then some (.ok (.str (Nat.repr n.toNat))) else some (.raised "ValueError")) else none
  | "ord", [.str s] => match s.toList with | [c] => some (.ok (.int c.toNat)) | _ => none
  -- (half of a surrogate pair is one in Python, and none here)
  | "chr", [.int i] => if 0 ≤ i ∧ i.toNat.isValidChar then some (.ok (.str (String.singleton (Char.ofNat i.toNat)))) else none
  | "tuple", [v] => (iter v).map (.ok <| .tup ·)
  | "list", [v] => (iter v).map (.ok <| holding "list" ·)
  | "set", [v] => (iter v).map (.ok <| holding "set" ·)
  | "reversed", [v] => (iter v).map (.ok <| holding "reversed" ·.reverse)
  | "any", [v] => ((iter v).bind Model.bools?).map (.ok <| .bool <| ·.any id)
  | _, _ => none
/-- The methods of its values. -/
def method (v : Val) (m : String) (vs : List Val) : Option (Out Val) := match m, v, vs with
  | "isascii", .str s, [] => some (.ok (.bool (s.toList.all (·.toNat < 128))))
  -- (a string here has no half of a surrogate pair)
  | "encode", .str _, [] => some (.ok (.data "bytes" []))
  | "bit_length", .int n, [] => if 0 < n then some (.ok (.int (n.toNat.log2 + 1 : Nat))) else none
  | "rjust", .str s, [.int k, .str c] => match c.toList with
    | [c] => if 0 ≤ k then some (.ok (.str (String.ofList (List.replicate (k.toNat - s.toList.length) c ++ s.toList)))) else none
    | _ => none
  | "join", .str s, [v] => if s = "" then ((iter v).bind Model.strs?).map (.ok <| .str <| String.join ·) else none
  | _, _, _ => none
def pow : Val → Val → Option Val | .int a, .int b => if 0 ≤ b then some (.int (a ^ b.toNat)) else none | _, _ => none
/-- `<=`: of two sets, whether each of `a` is in `b`, whose elements are names of classes. -/
def atMost : Val → Val → Option Val
  | .data "set" [("", .tup a)], .data "set" [("", .tup b)] => (Model.strs? b).map fun b => .bool (a.all fun v => match v with | .str s => b.contains s | _ => false)
  | a, b => Model.binop "<=" a b
def binop (o : String) (a b : Val) : Option Val := if o = "**" then pow a b else if o = "<=" then atMost a b else Model.binop o a b
/-- `x[i] = v`, in a list. -/
def setIn (l i v : Val) : Option Val := match l, i with
  | .data "list" [("", .tup vs)], .int i => if 0 ≤ i ∧ i.toNat < vs.length then some (holding "list" (vs.set i.toNat v)) else none
  | _, _ => none
def pushIn (l v : Val) : Option Val := match l with | .data "list" [("", .tup vs)] => some (holding "list" (vs ++ [v])) | _ => none
/-- Python. -/
@[reducible] def pyLib : Lib where
  global := global
  int k s := if s = "" then some (.int k) else none
  unop := Model.unop
  binop := binop
  index := Model.index
  isA := Model.typeIs
  builtin := builtin
  method := method
  arr := holding "list"
  mapped := holding "map"
  iter := iter
  setIn := setIn
  pushIn := pushIn

/-- rt.py, given what the functions that are passed to it answer. -/
def rtMod (h : Nat → List Val → Option Val) : Mod := ⟨rt, pyLib, h⟩
/-- A call of rt.py's function `f` returns `v`. -/
abbrev Returns (h : Nat → List Val → Option Val) (f : String) (vs : List Val) (v : Val) : Prop := Dyn.Rt.Returns (rtMod h) f vs v

end Leanto.Backend.Python.Rt
