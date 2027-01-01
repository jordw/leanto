import Leanto.Backend.Dyn.Same
import Leanto.Backend.Python.PyOps
/-!
# What generated Python means

What Dyn/Model.lean leaves to Python: its operators, the functions that the code calls (`rt.` those of rt.py: PyRtProof.lean proves
this of its text, and PyReal.lean puts what was read from it in the place of this) and what kind a value is of. Trusted, but for rt.py: that Python does this.

* A number is an `int`, a character too; an object of a class says its class; a list is `None`, or a tuple of its head and its tail.
* `==` is asked of two of one kind only, and `<` of two numbers or strings. (`True == 1` has no meaning here.)
* An index isn't negative, and one that is too great raises. Of a slice, neither end is negative.
-/
namespace Leanto.Backend.Python.Model
open Leanto.Verification Correctness.Runtime.Python
open Correctness.Runtime.Floor (isMask)
open Check.Read hiding Lang
open Leanto.Backend.Dyn

/-- What a list holds. -/
def items : Val → Option (List Val)
  | .nil => some []
  | .tup [h, t] => (items t).map (h :: ·)
  | _ => none
def ofItems (vs : List Val) (r : Val := .nil) : Val := vs.foldr (fun h t => .tup [h, t]) r
def chars? : List Val → Option (List Nat)
  | [] => some []
  | .int i :: vs => if 0 ≤ i ∧ i.toNat.isValidChar then (chars? vs).map (i.toNat :: ·) else none
  | _ => none
def bools? : List Val → Option (List Bool)
  | [] => some [] | .bool b :: vs => (bools? vs).map (b :: ·) | _ => none
def strs? : List Val → Option (List String)
  | [] => some [] | .str s :: vs => (strs? vs).map (s :: ·) | _ => none
/-- The heads of a list as far as it is one, and whether it is one to its end. -/
def heads : Val → List Val × Bool
  | .nil => ([], true)
  | .tup [h, t] => (h :: (heads t).1, (heads t).2)
  | _ => ([], false)

/-- `type(v)` -/
def typeIs (v : Val) (t : String) : Bool := match v with
  | .int _ => t == "int" | .bool _ => t == "bool" | .str _ => t == "str" | .tup _ => t == "tuple" | .data u _ => u == t && !["int", "bool", "str", "tuple"].contains t | _ => false
def global : String → Option Val
  | "True" => some (.bool true) | "False" => some (.bool false) | "None" => some .nil | _ => none
def unop : String → Val → Option Val
  | "!", .bool b => some (.bool !b) | "-", .int i => some (.int (-i)) | _, _ => none
def binop (o : String) (a b : Val) : Option Val := match a, b with
  | .int a, .int b => match o with
    | "+" => some (.int (a + b)) | "-" => some (.int (a - b)) | "*" => some (.int (a * b))
    | "//" => if b = 0 then none else some (.int (HostPyFloorDiv a b))
    | "%" => if b = 0 then none else some (.int (HostPyFloorMod a b))
    | "&" => if isMask b then some (.int (HostPyBitAnd a b)) else none
    | "^" => if 0 ≤ a ∧ 0 ≤ b then some (.int (a.toNat ^^^ b.toNat : Nat)) else none
    | ">>" => if 0 ≤ a ∧ 0 ≤ b then some (.int (a.toNat >>> b.toNat : Nat)) else none
    | "==" => some (.bool (decide (a = b))) | "!=" => some (.bool !(decide (a = b)))
    | "<" => some (.bool (decide (a < b))) | "<=" => some (.bool (decide (a ≤ b)))
    | ">" => some (.bool (decide (b < a))) | ">=" => some (.bool (decide (b ≤ a)))
    | _ => none
  | .str a, .str b => match o with
    | "+" => some (.str (a ++ b))
    | "==" => some (.bool (decide (a = b))) | "!=" => some (.bool !(decide (a = b)))
    -- (by the characters' numbers)
    | "<" => some (.bool (Go.runeLt a.toList b.toList))
    | _ => none
  | .tup a, .tup b => match o with | "+" => some (.tup (a ++ b)) | _ => none
  | _, _ => none
def field (v : Val) (f : String) : Option Val := match v with | .data _ fs => fs.lookup f | _ => none
def index : Val → Val → Option Val
  | .tup vs, .int i => if 0 ≤ i then vs[i.toNat]? else none | _, _ => none
def slice : Val → Val → Val → Option Val
  | .tup vs, .int i, .int j => if 0 ≤ i ∧ 0 ≤ j then some (.tup ((vs.drop i.toNat).take (j.toNat - i.toNat))) else none | _, _, _ => none

def isNat : Val → Bool | .int i => decide (0 ≤ i) | _ => false
/-- A function that the code calls. -/
def fn (f : String) (vs : List Val) : Option Val := match f, vs with
  | "rt.nat_sub", [.int a, .int b] => some (.int (rt_nat_sub a b))
  | "rt.nat_div", [.int a, .int b] => some (.int (rt_nat_div a b))
  | "rt.nat_mod", [.int a, .int b] => some (.int (rt_nat_mod a b))
  | "rt.int_div", [.int a, .int b] => some (.int (rt_int_div a b))
  | "rt.int_mod", [.int a, .int b] => some (.int (rt_int_mod a b))
  | "rt.int_to_nat", [.int a] => some (.int (if a > 0 then a else 0))
  | "rt.nat_repr", [.int a] => if 0 ≤ a then some (.str (Nat.repr a.toNat)) else none
  | "rt.chars", [.str s] => some (ofItems (s.toList.map fun c => .int c.toNat))
  | "rt.string", [l] => (items l).bind fun vs => (chars? vs).map fun ns => .str (String.ofList (ns.map Char.ofNat))
  | "rt.char_of_nat", [.int a] => if 0 ≤ a then some (.int (rt_char_of_nat a.toNat)) else none
  | "rt.arr_set", [.tup vs, .int i, v] => if 0 ≤ i ∧ i.toNat < vs.length then some (.tup (vs.set i.toNat v)) else none
  | "rt.push", [.tup vs, v] => some (.tup (vs ++ [v]))
  | "rt.array", [l] => (items l).map .tup
  | "rt.list_of", [.tup vs] => some (ofItems vs)
  | "rt.reverse", [l] => (items l).map fun vs => ofItems vs.reverse
  | "rt.reverse_onto", [l, r] => (items l).map fun vs => ofItems vs.reverse r
  | "rt.bad_str", [v] => some (.bool !(v matches .str _))
  | "rt.bad_char", [v] => some (.bool !(match v with | .int i => decide (0 ≤ i ∧ i.toNat.isValidChar) | _ => false))
  | "rt.bad_nats", [v] => some (.bool !(match v with | .tup vs => vs.all isNat | _ => false))
  -- (the class is written as its name)
  | "rt.bad_types", [v, .str t] => some (.bool !(match v with | .tup vs => vs.all (typeIs · t) | _ => false))
  -- it doesn't look into what a type parameter stands for
  | "rt.untyped", [v] => some v
  | "len", [.tup vs] => some (.int vs.length)
  | "callable", [v] => some (.bool (v matches .fn _))
  -- `v in (…)`, of names
  | "in", .str s :: vs => (strs? vs).map fun ss => .bool (ss.contains s)
  | "in", _ :: vs => (strs? vs).map fun _ => .bool false
  | _, _ => none
/-- The names of these, and of the values that have one. -/
def builtins : List String := ["True", "False", "None", "len", "in", "callable", "rt.nat_sub", "rt.nat_div", "rt.nat_mod", "rt.int_div", "rt.int_mod", "rt.int_to_nat",
  "rt.nat_repr", "rt.chars", "rt.string", "rt.char_of_nat", "rt.arr_set", "rt.push", "rt.array", "rt.list_of", "rt.reverse", "rt.reverse_onto", "rt.bad_str", "rt.bad_char",
  "rt.bad_nats", "rt.bad_types", "rt.untyped", "rt.host_result", "rt.bad_array", "rt.bad_list", "rt.bad_map"]
/-- The functions of rt.py that are given a check. -/
def parts : String → Val → Option (List Val)
  | "rt.host_result", v => some [v]
  | "rt.bad_array", .tup vs => some vs | "rt.bad_array", _ => some []
  | "rt.bad_list", v => some (heads v).1
  -- (that it doesn't ask again about a node that has passed isn't said: `Runtime.ofModel`)
  | "rt.bad_map", v => some (nodes "rt.Node" v).1
  | _, _ => none
def whole (f : String) (v : Val) (us : List Val) : Option Val := (bools? us).bind fun bs => match f with
  -- (it raises)
  | "rt.host_result" => if bs.any id then none else some v
  | "rt.bad_array" => some (.bool (!(v matches .tup _) || bs.any id))
  | "rt.bad_list" => some (.bool (bs.any id || !(heads v).2))
  | "rt.bad_map" => some (.bool (bs.any id || !(nodes "rt.Node" v).2))
  | _ => none

/-- Python. -/
@[reducible] def pyDy : Dy where
  global := global
  int k s := if s = "" then some (.int k) else none
  unop := unop
  binop := binop
  field := field
  index := index
  slice := slice
  fn _ := fn
  method _ _ _ := none
  applies _ := false
  parts := parts
  whole := whole
  isA := typeIs
  cast _ _ := none
  label _ := none
/-- How Python holds things. -/
@[reducible] def pyHold : Hold where
  chr n := .int n
  u _ n := .int n
  cons a b := .tup [a, b]
  pair := .tup
  enum _ s := .str s
  chr_inj h := by cases h; rfl
  u_inj h := by cases h; rfl
  cons_inj h := by cases h; exact ⟨rfl, rfl⟩
  pair_inj h := by cases h; rfl
  enum_inj h := by cases h; rfl
  held := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  full := ⟨nofun, nofun, nofun, nofun, nofun⟩
end Leanto.Backend.Python.Model
