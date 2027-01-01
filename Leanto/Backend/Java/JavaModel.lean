import Leanto.Backend.Dyn.Same
import Leanto.Backend.Java.JavaOps
/-!
# What generated Java means

What Dyn/Model.lean leaves to Java: its operators, the methods and functions that the code calls (`Rt.` those of Rt.java, which
JavaRuntime.lean has what they do) and what a cast does. Trusted, but for Rt.java: that Java does this.

* A `BigInteger` is a whole number; an `int` (a character is one) and a `long` are their bits, and so are an `Integer` and a `Long`; an
  enum's constant is a symbol; an array (`Rt.Array`) has a tuple's values; an object of a record says its class; a list is `null`, or
  an `Rt.List`.
* JavaFile.lean, which knows the types that the text declares, writes what Java does without saying so as a cast: `long`, where a value
  is made one, and `there`, where `null` would throw. It writes `==` for two numbers or constants, not for two objects.
* An index is that of an element, or nothing is said of it: no array has 2 ^ 31 elements, so its size and the index are exact.
-/
namespace Leanto.Backend.Java.Model
open Leanto.Verification Correctness.Runtime.Java
open Check.Read hiding Lang
open Leanto.Backend.Dyn

def cons (h t : Val) : Val := .data "Rt.List" [("head", h), ("tail", t)]
def pair : List Val → Val | [a, b] => .data "Rt.Pair" [("first", a), ("second", b)] | vs => .tup vs
/-- What a list holds. -/
def items : Val → Option (List Val)
  | .nil => some []
  | .data "Rt.List" [("head", h), ("tail", t)] => (items t).map (h :: ·)
  | _ => none
def ofItems (vs : List Val) (r : Val := .nil) : Val := vs.foldr cons r
def chars? : List Val → Option (List Nat)
  | [] => some []
  | .fix 32 n :: vs => if n.isValidChar then (chars? vs).map (n :: ·) else none
  | _ => none
def bools? : List Val → Option (List Bool)
  | [] => some [] | .bool b :: vs => (bools? vs).map (b :: ·) | _ => none
/-- The heads of a list as far as it is one, and whether it is one to its end. -/
def heads : Val → List Val × Bool
  | .nil => ([], true)
  | .data "Rt.List" [("head", h), ("tail", t)] => (h :: (heads t).1, (heads t).2)
  | _ => ([], false)

/-- The number that `w` bits are, where the first is a sign. -/
def signed (w n : Nat) : Int := if n < 2 ^ (w - 1) then n else (n : Int) - 2 ^ w
/-- `v` bits as `w`, no fewer. -/
def widen (v w n : Nat) : Nat := if v = w then n else (signed v n % 2 ^ w).toNat
def global : String → Option Val
  | "true" => some (.bool true) | "false" => some (.bool false) | "null" => some .nil | _ => none
/-- `B`: a `BigInteger` that the text has. -/
def int (k : Nat) (s : String) : Option Val :=
  if s = "" then (if k < 2 ^ 31 then some (.fix 32 k) else none) else if s = "L" then (if k < 2 ^ 64 then some (.fix 64 k) else none) else if s = "B" then some (.int k) else none
def unop : String → Val → Option Val
  | "!", .bool b => some (.bool !b) | "~", .fix w n => some (.fix w (2 ^ w - 1 - n)) | "-", .int i => some (.int (-i)) | _, _ => none
/-- Two numbers of `w` bits. -/
def arith (w : Nat) (o : String) (a b : Nat) : Option Val := match o with
  | "+" => some (.fix w ((a + b) % 2 ^ w)) | "-" => some (.fix w (((a : Int) - b) % 2 ^ w).toNat) | "*" => some (.fix w (a * b % 2 ^ w))
  | "&" => some (.fix w (a &&& b)) | "^" => some (.fix w (a ^^^ b))
  | "==" => some (.bool (decide (a = b))) | "!=" => some (.bool !(decide (a = b)))
  | "<" => some (.bool (decide (signed w a < signed w b))) | "<=" => some (.bool (decide (signed w a ≤ signed w b)))
  | ">" => some (.bool (decide (signed w b < signed w a))) | ">=" => some (.bool (decide (signed w b ≤ signed w a)))
  | _ => none
def binop (o : String) (a b : Val) : Option Val := match a, b with
  | .fix v a, .fix w b =>
    -- (a shift goes by the last bits of its distance)
    if o = ">>>" then some (.fix v (a >>> (b % v)))
    -- an `int` and a `long` are two `long`s
    else let k := max v w; arith k o (widen v k a) (widen w k b)
  | .str a, .str b => if o = "+" then some (.str (a ++ b)) else none
  | .sym a, .sym b => match o with
    | "==" => some (.bool (decide (a = b))) | "!=" => some (.bool !(decide (a = b))) | _ => none
  | _, _ => none
/-- `BigInteger.valueOf(a.size())`, and a component in its record's checks; the index of an array, a `BigInteger` or a number that the text has. -/
def field (v : Val) (f : String) : Option Val := match v with | .tup vs => if f = "size()" then some (.int vs.length) else none | .data _ fs => fs.lookup f | _ => none
def index : Val → Val → Option Val
  | .tup vs, .int i => if 0 ≤ i then vs[i.toNat]? else none
  | .tup vs, .fix 32 n => if n < 2 ^ 31 then vs[n]? else none
  | _, _ => none
def sign (i : Int) : Val := .fix 32 (if 0 < i then 1 else if i = 0 then 0 else 2 ^ 32 - 1)
def method (v : Val) (m : String) (vs : List Val) : Option Val := match v, vs with
  | .int a, [.int b] => match m with
    | "add" => some (.int (a + b)) | "subtract" => some (.int (a - b)) | "multiply" => some (.int (a * b))
    | "mod" => if 0 < b then some (.int (a % b)) else none
    | "equals" => some (.bool (decide (a = b))) | "compareTo" => some (sign (a - b)) | _ => none
  | .int a, [] => match m with
    | "signum" => some (sign a) | "toString" => if 0 ≤ a then some (.str (Nat.repr a.toNat)) else none
    | "longValue" => some (.fix 64 (a % 2 ^ 64).toNat) | _ => none
  | .str a, [.str b] => if m = "equals" then some (.bool (decide (a = b))) else none
  -- a record's part
  | .data _ fs, [] => fs.lookup m
  | _, _ => none

/-- A function that the code calls. `long`, `int` and `boolean`: what a parameter that is declared so has been given is one. -/
def fn (f : String) (vs : List Val) : Option Val := match f, vs with
  | "long", [.fix 64 n] => some (.fix 64 n)
  | "int", [.fix 32 n] => some (.fix 32 n)
  | "boolean", [.bool b] => some (.bool b)
  | "BigInteger.valueOf", [.fix w n] => some (.int (signed w n))
  | "Rt.natSub", [.int a, .int b] => some (.int (natSub a b))
  | "Rt.natDiv", [.int a, .int b] => if 0 ≤ a ∧ 0 ≤ b then some (.int (natDiv a b)) else none
  | "Rt.natMod", [.int a, .int b] => if 0 ≤ a ∧ 0 ≤ b then some (.int (natMod a b)) else none
  | "Rt.intDiv", [.int a, .int b] => some (.int (intDiv a b))
  | "Rt.intMod", [.int a, .int b] => some (.int (intMod a b))
  | "Rt.intToNat", [.int a] => some (.int (if a < 0 then 0 else a))
  | "Rt.ofU64", [.fix 64 n] => some (.int n)
  | "Rt.charOfNat", [.int a] => if 0 ≤ a then some (.fix 32 (charOfNat a.toNat)) else none
  | "Rt.strLt", [.str a, .str b] => some (.bool (Go.runeLt a.toList b.toList))
  | "Rt.chars", [.str s] => some (ofItems (s.toList.map fun c => .fix 32 c.toNat))
  | "Rt.string", [l] => (items l).bind fun vs => (chars? vs).map fun ns => .str (String.ofList (ns.map Char.ofNat))
  | "Rt.empty", [] => some (.tup [])
  | "Rt.set", [.tup vs, .int i, v] => if 0 ≤ i ∧ i.toNat < vs.length then some (.tup (vs.set i.toNat v)) else none
  | "Rt.push", [.tup vs, v] => some (.tup (vs ++ [v]))
  | "Rt.append", [.tup vs, .tup us] => some (.tup (vs ++ us))
  | "Rt.slice", [.tup vs, .int i, .int j] => if 0 ≤ i ∧ 0 ≤ j then some (.tup ((vs.drop i.toNat).take (j.toNat - i.toNat))) else none
  | "Rt.array", [l] => (items l).map .tup
  | "Rt.listOf", [.tup vs] => some (ofItems vs)
  | "Rt.reverse", [l] => (items l).map fun vs => ofItems vs.reverse
  | "Rt.reverseOnto", [l, r] => (items l).map fun vs => ofItems vs.reverse r
  -- (what a `java.util.List` of the host's holds then)
  | "Rt.Array.copyOf", [.tup vs] => some (.tup vs)
  | "Rt.badNat", [v] => match v with | .nil => some (.bool true) | .int i => some (.bool (decide (i < 0))) | _ => none
  | "Rt.badChar", [v] => match v with | .nil => some (.bool true) | .fix 32 n => some (.bool !(decide n.isValidChar)) | _ => none
  -- (no string here has half of a surrogate pair)
  | "Rt.badString", [v] => match v with | .nil => some (.bool true) | .str _ => some (.bool false) | _ => none
  | _, _ => none
/-- The names of these, and of the values that have one. -/
def builtins : List String := ["true", "false", "null", "long", "int", "boolean", "BigInteger.valueOf", "Rt.natSub", "Rt.natDiv", "Rt.natMod", "Rt.intDiv", "Rt.intMod", "Rt.intToNat", "Rt.ofU64",
  "Rt.charOfNat", "Rt.strLt", "Rt.chars", "Rt.string", "Rt.empty", "Rt.set", "Rt.push", "Rt.append", "Rt.slice", "Rt.array", "Rt.listOf", "Rt.reverse", "Rt.reverseOnto", "Rt.Array.copyOf",
  "Rt.badNat", "Rt.badChar", "Rt.badString", "Rt.hostResult", "Rt.badArray", "Rt.badList", "Rt.badMap"]
/-- The functions of Rt.java that are given a check. -/
def parts : String → Val → Option (List Val)
  | "Rt.hostResult", v => some [v]
  | "Rt.badArray", .tup vs => some vs | "Rt.badArray", .nil => some []
  | "Rt.badList", v => some (heads v).1
  -- (that it doesn't ask again about a node that has passed isn't said: `Runtime.ofModel`)
  | "Rt.badMap", v => some (nodes "Rt.Map" v).1
  | _, _ => none
def whole (f : String) (v : Val) (us : List Val) : Option Val := (bools? us).bind fun bs => match f with
  -- (it throws)
  | "Rt.hostResult" => if bs.any id then none else some v
  | "Rt.badArray" => some (.bool (isNil v || bs.any id))
  | "Rt.badList" => if (heads v).2 then some (.bool (bs.any id)) else none
  | "Rt.badMap" => if (nodes "Rt.Map" v).2 then some (.bool (bs.any id)) else none
  | _ => none
/-- `there`: not `null`, which is of any class. The class of a record is asked of the object; to be an `Object` is asked of none. -/
def cast (t : String) (v : Val) : Option Val := match t, v with
  | "there", .nil => none | "there", v => some v
  | "long", .fix w n => if w = 64 ∨ w = 32 then some (.fix 64 (widen w 64 n)) else none
  | "int", .fix 32 n => some (.fix 32 n)
  | "boolean", .bool b => some (.bool b)
  | "Object", v => some v
  | "long", .nil | "int", .nil | "boolean", .nil => none | _, .nil => some .nil
  | "Long", .fix 64 n => some (.fix 64 n)
  | "Integer", .fix 32 n => some (.fix 32 n)
  | "Boolean", .bool b => some (.bool b)
  | "BigInteger", .int i => some (.int i)
  | "Rt.Array", .tup vs => some (.tup vs)
  | "String", .str s => some (.str s)
  | t, .data u fs => if u = t then some (.data u fs) else none
  | _, _ => none

/-- Java. -/
@[reducible] def javaDy : Dy where
  global := global
  int := int
  unop := unop
  binop := binop
  field := field
  index := index
  slice _ _ _ := none
  fn _ := fn
  method := method
  applies m := m == "apply"
  parts := parts
  whole := whole
  isA _ _ := false
  cast := cast
  label | .sym s => some (.sym s) | _ => none
/-- How Java holds things. -/
@[reducible] def javaHold : Hold where
  chr n := .fix 32 n
  u _ n := .fix 64 n
  cons := cons
  pair := pair
  enum _ s := .sym s
  chr_inj h := by cases h; rfl
  u_inj h := by cases h; rfl
  cons_inj h := by cases h; exact ⟨rfl, rfl⟩
  pair_inj {a b} h := by
    unfold pair at h; split at h <;> split at h <;> simp_all
  enum_inj h := by cases h; rfl
  held := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun vs => by unfold pair; split <;> rfl, fun _ _ => rfl⟩
  full := ⟨nofun, nofun, nofun, fun vs => by unfold pair; split <;> nofun, nofun⟩
end Leanto.Backend.Java.Model
