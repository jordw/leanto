import Leanto.Backend.Dyn.Same
import Leanto.Backend.Ruby.RbOps
/-!
# What generated Ruby means

What Dyn/Model.lean leaves to Ruby: its operators, the methods and functions that the code calls (`Rt.` those of rt.rb: RbRtProof.lean
proves this of its text, and RbReal.lean puts what was read from it in the place of this) and what kind a value is of. Trusted, but for rt.rb: that Ruby does this.

* A number is an `Integer`, a character too; a constructor that holds nothing is a symbol; an array has a tuple's values; an object of
  a class says its class; a list is `nil`, or a `Rt::Cons`.
* `==` is asked of two of one kind only, and `<` of two numbers or strings (the order of strings is that of their bytes).
* An index isn't negative, and none is past the end (Ruby gives `nil` there; nothing is said of it).
* A check of rt.rb gives what it is given, or raises.
-/
namespace Leanto.Backend.Ruby.Model
open Leanto.Verification Correctness.Runtime.Ruby
open Check.Read hiding Lang
open Leanto.Backend.Dyn

def cons (h t : Val) : Val := .data "Rt::Cons" [("head", h), ("tail", t)]
/-- What a list holds. -/
def items : Val → Option (List Val)
  | .nil => some []
  | .data "Rt::Cons" [("head", h), ("tail", t)] => (items t).map (h :: ·)
  | _ => none
def ofItems (vs : List Val) (r : Val := .nil) : Val := vs.foldr cons r
def chars? : List Val → Option (List Nat)
  | [] => some []
  | .int i :: vs => if 0 ≤ i ∧ i.toNat.isValidChar then (chars? vs).map (i.toNat :: ·) else none
  | _ => none
def syms? : List Val → Option (List String)
  | [] => some [] | .sym s :: vs => (syms? vs).map (s :: ·) | _ => none

/-- `v.is_a?(t)`, of what is no object of a class of the files. -/
def isKind (v : Val) (t : String) : Bool := match v with
  | .int _ => t == "::Integer" | .str _ => t == "::String" | .tup _ => t == "::Array" | .fn _ => t == "::Proc" | _ => false
def global : String → Option Val
  | "true" => some (.bool true) | "false" => some (.bool false) | "nil" => some .nil | _ => none
def unop : String → Val → Option Val
  | "!", .bool b => some (.bool !b) | "-", .int i => some (.int (-i)) | _, _ => none
/-- `2 ^ k - 1` is one: `&` with it gives the remainder. -/
def isMask (m : Int) : Bool := decide (m = 2 ^ (Nat.log2 (m + 1).toNat) - 1)
def binop (o : String) (a b : Val) : Option Val := match a, b with
  | .int a, .int b => match o with
    | "+" => some (.int (a + b)) | "-" => some (.int (a - b)) | "*" => some (.int (a * b))
    | "/" => if b = 0 then none else some (.int (HostRbFloorDiv a b))
    | "%" => if b = 0 then none else some (.int (HostRbFloorMod a b))
    | "&" => if isMask b then some (.int (HostRbBitAnd a b)) else none
    | "^" => if 0 ≤ a ∧ 0 ≤ b then some (.int (a.toNat ^^^ b.toNat : Nat)) else none
    | ">>" => if 0 ≤ a ∧ 0 ≤ b then some (.int (a.toNat >>> b.toNat : Nat)) else none
    | "==" => some (.bool (decide (a = b))) | "!=" => some (.bool !(decide (a = b)))
    | "<" => some (.bool (decide (a < b))) | "<=" => some (.bool (decide (a ≤ b)))
    | ">" => some (.bool (decide (b < a))) | ">=" => some (.bool (decide (b ≤ a)))
    | _ => none
  | .str a, .str b => match o with
    | "+" => some (.str (a ++ b))
    | "==" => some (.bool (decide (a = b))) | "!=" => some (.bool !(decide (a = b)))
    | "<" => some (.bool (bytesLt (bytes a.toList) (bytes b.toList)))
    | _ => none
  | .sym a, .sym b => match o with
    | "==" => some (.bool (decide (a = b))) | "!=" => some (.bool !(decide (a = b)))
    | _ => none
  | .tup a, .tup b => match o with | "+" => some (.tup (a ++ b)) | _ => none
  | _, _ => none
/-- A method that takes nothing. -/
def field (v : Val) (f : String) : Option Val := match v with
  | .data _ fs => fs.lookup f
  | .tup vs => if f = "length" then some (.int vs.length) else none
  | .int i => if f = "to_s" ∧ 0 ≤ i then some (.str (Nat.repr i.toNat)) else none
  | _ => none
def index : Val → Val → Option Val
  | .tup vs, .int i => if 0 ≤ i then vs[i.toNat]? else none | _, _ => none

def isNat : Val → Bool | .int i => decide (0 ≤ i) | _ => false
def isChar : Val → Bool | .int i => decide (0 ≤ i ∧ i.toNat.isValidChar) | _ => false
-- model: `n.bit_length` for `n` ≥ 0 (Ruby reference, `Integer#bit_length`): the least `k` for which `n < 2 ** k`.
def HostRbBitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1
/-- A check that gives what it is given. -/
def pass (b : Bool) (v : Val) : Option Val := if b then some v else none
/-- The class that a value is. -/
def cls? : Val → Option String | .data "class" [(c, .nil)] => some c | _ => none
/-- A function that the code calls. `is`: whether a value is of a class. -/
def fn (is : Val → String → Bool) (f : String) (vs : List Val) : Option Val := match f, vs with
  | "Rt.nat_sub", [.int a, .int b] => some (.int (rb_nat_sub a b))
  | "Rt.nat_div", [.int a, .int b] => some (.int (rb_nat_div a b))
  | "Rt.nat_mod", [.int a, .int b] => some (.int (rb_nat_mod a b))
  | "Rt.int_div", [.int a, .int b] => some (.int (rb_int_div a b))
  | "Rt.int_mod", [.int a, .int b] => some (.int (rb_int_mod a b))
  | "Rt.int_to_nat", [.int a] => some (.int (if a < 0 then 0 else a))
  | "Rt.chars", [.str s] => some (ofItems (s.toList.map fun c => .int c.toNat))
  | "Rt.str", [l] => (items l).bind fun vs => (chars? vs).map fun ns => .str (String.ofList (ns.map Char.ofNat))
  | "Rt.char_of_nat", [.int a] => if 0 ≤ a then some (.int (rb_char_of_nat a.toNat)) else none
  | "Rt.arr_set", [.tup vs, .int i, v] => if 0 ≤ i ∧ i.toNat < vs.length then some (.tup (vs.set i.toNat v)) else none
  | "Rt.arr_slice", [.tup vs, .int i, .int j] => if 0 ≤ i ∧ 0 ≤ j then some (.tup ((vs.drop i.toNat).take (j.toNat - i.toNat))) else none
  | "Rt.array", [l] => (items l).map .tup
  | "Rt.list", [.tup vs] => some (ofItems vs)
  | "Rt.reverse", [l] => (items l).map fun vs => ofItems vs.reverse
  | "Rt.reverse_onto", [l, r] => (items l).map fun vs => ofItems vs.reverse r
  -- the checks (the last string is what the value was given for)
  | "Rt.nat", [v, .str _] => pass (isNat v) v
  | "Rt.int", [v, .str _] => pass (v matches .int _) v
  | "Rt.bool", [v, .str _] => pass (v matches .bool _) v
  | "Rt.string", [v, .str _] => pass (v matches .str _) v
  | "Rt.char", [v, .str _] => pass (isChar v) v
  | "Rt.unsigned", [v, .int w, .str _] => pass (match v with | .int i => decide (0 ≤ i ∧ 0 ≤ w ∧ i.toNat < 2 ^ w.toNat) | _ => false) v
  | "Rt.is", [v, c, .str _] => (cls? c).bind fun c => pass (is v c) v
  | "Rt.optional", [v, c, .str _] => (cls? c).bind fun c => pass (isNil v || is v c) v
  | "Rt.one_of", [v, .tup vs, .str _] => (syms? vs).bind fun ss => pass (match v with | .sym s => ss.contains s | _ => false) v
  | "Rt.nats", [v, .str _] => pass (match v with | .tup vs => vs.all isNat | _ => false) v
  | "Rt.all", [v, c, .str _] => (cls? c).bind fun c => pass (match v with | .tup vs => vs.all (is · c) | _ => false) v
  | _, _ => none
/-- The names of these, and of the values that have one. -/
def builtins : List String := ["true", "false", "nil", "Rt.nat_sub", "Rt.nat_div", "Rt.nat_mod", "Rt.int_div", "Rt.int_mod", "Rt.int_to_nat", "Rt.chars", "Rt.str",
  "Rt.char_of_nat", "Rt.arr_set", "Rt.arr_slice", "Rt.array", "Rt.list", "Rt.reverse", "Rt.reverse_onto", "Rt.nat", "Rt.int", "Rt.bool", "Rt.string", "Rt.char", "Rt.unsigned",
  "Rt.is", "Rt.optional", "Rt.one_of", "Rt.nats", "Rt.all", "Rt.pair", "Rt.array_of", "Rt.list_of"]
/-- The functions of rt.rb that are given a block, which checks a part, and give what they are given. -/
def parts : String → Val → Option (List Val)
  | "Rt.pair", .tup vs => if vs.length = 2 then some [.tup vs] else none
  | "Rt.array_of", .tup vs => some vs
  | "Rt.list_of", v => items v
  | _, _ => none

/-- Ruby. -/
@[reducible] def rbDy : Dy where
  global := global
  int k s := if s = "" then some (.int k) else none
  unop := unop
  binop := binop
  field := field
  index := index
  slice _ _ _ := none
  fn := fn
  method _ _ _ := none
  applies m := m == "call"
  parts := parts
  whole _ v _ := some v
  isA := isKind
  cast _ _ := none
  label | .sym s => some (.sym s) | .str s => some (.str s) | _ => none
/-- How Ruby holds things. -/
@[reducible] def rbHold : Hold where
  chr n := .int n
  u _ n := .int n
  cons := cons
  pair := .tup
  enum _ s := .sym s
  chr_inj h := by cases h; rfl
  u_inj h := by cases h; rfl
  cons_inj h := by cases h; exact ⟨rfl, rfl⟩
  pair_inj h := by cases h; rfl
  enum_inj h := by cases h; rfl
  held := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  full := ⟨nofun, nofun, nofun, nofun, nofun⟩
end Leanto.Backend.Ruby.Model
