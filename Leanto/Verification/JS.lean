import Leanto.Core.Core
import Leanto.Backend.TypeScript.TS
import Leanto.Backend.TypeScript.TSString
import Leanto.Backend.Go.GoNum
import Leanto.Backend.Rust.RustNum
/-!
# The JavaScript that generated code uses, and its meaning

Trusted: that a JavaScript engine does what `JEv` says for these forms (each is one ECMAScript
expression or statement), and that `Leanto/Backend/TypeScript/TSPrint.lean` writes each form as that JavaScript.
Generated code never changes an object or an array, so a value here has no identity.
-/
namespace Leanto.Verification
open Leanto.Core

/-! ## Types, as the code's labels name them -/


/-- How the values of a type with constructors are written in JavaScript. -/
inductive Shape where
  /-- `false`, `true` -/
  | bool
  /-- `null`, or the value itself -/
  | opt
  /-- `null`, or an object of the fields -/
  | nul
  /-- `[a, b]` -/
  | pair
  /-- the constructor's name -/
  | enum
  /-- an object of the fields -/
  | struct
  /-- an object of the fields and `tag`, the constructor's name -/
  | union
  deriving DecidableEq, Repr, Inhabited

structure TyDef where
  shape : Shape
  ctors : List (String × List (String × Ty))
  deriving DecidableEq, Repr, Inhabited

abbrev Types := List (String × TyDef)

def boolDef : TyDef := ⟨.bool, [("false", []), ("true", [])]⟩
def listDef (t : Ty) (l : String) : TyDef := ⟨.nul, [("nil", []), ("cons", [("head", t), ("tail", .data l)])]⟩
def Types.get (D : Types) (l : String) : Option TyDef := if l = "Bool" then some boolDef else D.lookup l

/-! ## Values -/

inductive J where
  | big (i : Int) | num (n : Nat) | str (s : String) | bool (b : Bool) | null | undef
  | obj (fs : List (String × J)) | arr (xs : List J)
  /-- Go's `rt.Nat` and `rt.Int`. -/
  | gnat (n : RuntimeGo.GoNat) | gint (n : RuntimeGo.GoInt)
  /-- Rust's `rt::Nat` and `rt::Int`. -/
  | rnat (n : Correctness.Runtime.Rust.N) | rint (n : Correctness.Runtime.Rust.Z)
  /-- The host function `k`, of type `τ`: whatever the host passed in. -/
  | fn (k : Nat) (τ : Ty)
  deriving Inhabited

/-- What differs between target languages: how numbers are held, and what the operations do. -/
class Lang where
  nat : Nat → J
  int : Int → J
  /-- a fixed width `w` -/
  u (w : Nat) : Nat → J
  op : Op → List J → Option J

/-- The host's functions, as the language holds them: the type of the function `k`, and what it returns on arguments. A
host's own; a language has none. -/
class JHost where
  ty : Nat → Ty
  host : Nat → Ty → List J → Option J

/-- Where a theorem does not mention host functions, there are none. -/
instance (priority := low) : JHost := ⟨fun _ => .nat, fun _ _ _ => none⟩

def J.isNull : J → Bool | .null => true | _ => false

/-- The JavaScript value of constructor `t`, named `c`, with fields `ns`, at field values `js`. -/
def build (s : Shape) (t : Nat) (c : String) (ns : List String) (js : List J) : J :=
  match s with
  | .bool => .bool (t == 1)
  | .opt => js.headD .null
  | .nul => if ns.isEmpty then .null else .obj (ns.zip js)
  | .pair => .arr js
  | .enum => .str c
  | .struct => .obj (ns.zip js)
  | .union => .obj (("tag", .str c) :: ns.zip js)

mutual
/-- `w` is how JavaScript holds the core value `v` of type `τ`. -/
inductive Rep [Lang] [JHost] (D : Types) : Ty → V → J → Prop where
  | nat {n : Nat} : Rep D .nat (.nat n) (Lang.nat n)
  | int {i} : Rep D .int (.int i) (Lang.int i)
  | str {s} : Rep D .str (.str s) (.str s)
  | char {n : Nat} : n.isValidChar → Rep D .char (.nat n) (.num n)
  /-- (A function is held as the type that it has, and no other.) -/
  | fn {k a r} : JHost.ty k = .fn a r → Rep D (.fn a r) (.nat k) (.fn k (.fn a r))
  | u {w n} : n < 2 ^ w → Rep D (.u w) (.nat n) (Lang.u w n)
  | arr {t xs js} : RepL D (List.replicate xs.length t) xs js → Rep D (.arr t) (.arr xs) (.arr js)
  | data {l d t c fs vs js} : D.get l = some d → d.ctors[t]? = some (c, fs) → RepL D (fs.map (·.2)) vs js →
      Rep D (.data l) (.con t vs) (build d.shape t c (fs.map (·.1)) js)
inductive RepL [Lang] [JHost] (D : Types) : List Ty → List V → List J → Prop where
  | nil : RepL D [] [] []
  | cons {t ts v vs j js} : Rep D t v j → RepL D ts vs js → RepL D (t :: ts) (v :: vs) (j :: js)
end

/-! ## Code -/

/-- `<`, `<=`, `===` of two numbers. -/
inductive Cmp where | lt | le | eq
  deriving Inhabited, DecidableEq
def Cmp.run : Cmp → Nat → Nat → Bool
  | .lt, a, b => decide (a < b) | .le, a, b => decide (a ≤ b) | .eq, a, b => decide (a = b)

inductive JE where
  /-- A number; `char`: it is a character's. -/
  | num (n : Nat) (char : Bool)
  | ncmp (o : Cmp) (a b : JE)
  /-- A Nat (`nat`) or an Int. -/
  | big (i : Int) (nat : Bool)
  | var (x : String) | str (s : String) | bool (b : Bool) | null
  | obj (fs : List String) (es : List JE) | arr (es : List JE)
  /-- `{ ...e, f: v }` -/
  | spread (e : JE) (fs : List String) (es : List JE)
  | mem (e : JE) (f : String) | idx (e : JE) (i : Nat)
  | isNull (e : JE)
  /-- `e === "s"` -/
  | eqs (e : JE) (s : String)
  | not (e : JE) | and (a b : JE) | or (a b : JE) | cond (c a b : JE)
  | call (f : String) (es : List JE)
  /-- an operation: an operator or a function of rt.ts -/
  | prim (o : Op) (es : List JE)
  /-- a call of a function the host passed in, which returns an `r` -/
  | host (f : JE) (r : Ty) (es : List JE)
  deriving Inhabited

inductive JS where
  /-- `const x = e`; `t`, the type, is for printers. -/
  | const (x : String) (t : Ty) (e : JE)
  /-- `let x;` -/
  | decl (x : String) (t : Ty)
  | set (x : String) (e : JE)
  | ret (e : JE)
  | cont
  | block (b : List JS)
  | ifS (c : JE) (a b : List JS)
  | switch (key : JE) (cases : List (String × List JS)) (dflt : List JS)
  deriving Inhabited

/-- `loop`: the body is inside `while (true) { … }`. -/
structure JFn where
  params : List String
  loop : Bool
  body : List JS
  deriving Inhabited

abbrev JProg := List (String × JFn)
abbrev JEnv := List (String × J)

/-! ## What the operations do

Each is what `opX` (Leanto/Backend/TypeScript/TSPrint.lean) writes. Functions of rt.ts are transcribed here line by
line, or are the transcriptions `Correctness/Runtime` already has. -/

open Correctness.Runtime in
/-- The string of some characters, in UTF-16 code units, as JavaScript holds it. -/
def units (s : String) : TSString.Units := TSString.enc s.toList

def jlist (js : List J) : J := js.foldr (fun h t => .obj [("head", h), ("tail", t)]) .null

/-- `for (; l !== null; l = l.tail) …l.head…` -/
def J.list? : J → Option (List J)
  | .null => some []
  | .obj [("head", h), ("tail", t)] => (J.list? t).map (h :: ·)
  | _ => none

def J.nums? : List J → Option (List Nat)
  | [] => some []
  | .num n :: t => (J.nums? t).map (n :: ·)
  | _ => none

open Correctness.Runtime in
/-- (`none` for what never happens and isn't so: BigInts that aren't negative, and indexes of what is there, are what the
compiler gives.) -/
def jop : Op → List J → Option J
  | .natAdd, [.big a, .big b] | .intAdd, [.big a, .big b] => some (.big (a + b))
  | .natMul, [.big a, .big b] | .intMul, [.big a, .big b] => some (.big (a * b))
  | .intSub, [.big a, .big b] => some (.big (a - b))
  | .natSub, [.big a, .big b] => some (.big (TS.natSub a b))
  | .natDiv, [.big a, .big b] => some (.big (TS.natDiv a b))
  | .natMod, [.big a, .big b] => some (.big (TS.natMod a b))
  | .intDiv, [.big a, .big b] => some (.big (TS.intDiv a b))
  | .intMod, [.big a, .big b] => some (.big (TS.intMod a b))
  | .natLt, [.big a, .big b] | .intLt, [.big a, .big b] => some (.bool (decide (a < b)))
  | .natLe, [.big a, .big b] | .intLe, [.big a, .big b] => some (.bool (decide (a ≤ b)))
  | .natEq, [.big a, .big b] | .intEq, [.big a, .big b] => some (.bool (decide (a = b)))
  | .intOfNat, [.big a] => some (.big a)
  | .intToNat, [.big a] => some (.big (TS.intToNat a))
  -- `BigInt.asUintN(w, a)`, and `Number` of it below 64 bits
  | .uOfNat w, [.big a] => if w = 64 then some (.big (a % 2 ^ 64)) else some (.num (a % 2 ^ w).toNat)
  | .uToNat w, [.num a] => if w = 64 then none else some (.big a)
  | .uToNat w, [.big a] => if w = 64 then some (.big a) else none
  -- 64 bits: `BigInt.asUintN(64, a + b)`; below, `& 0xff`, `& 0xffff` and `>>> 0` keep the low bits
  | .uAdd w, [.num a, .num b] => if w = 64 then none else some (.num ((a + b) % 2 ^ w))
  | .uAdd w, [.big a, .big b] => if w = 64 then some (.big ((a + b) % 2 ^ 64)) else none
  | .uSub w, [.num a, .num b] => if w = 64 then none else some (.num (((a : Int) - b) % 2 ^ w).toNat)
  | .uSub w, [.big a, .big b] => if w = 64 then some (.big ((a - b) % 2 ^ 64)) else none
  | .uMul w, [.num a, .num b] => if w = 64 then none else some (.num (a * b % 2 ^ w))
  | .uMul w, [.big a, .big b] => if w = 64 then some (.big (a * b % 2 ^ 64)) else none
  | .uXor w, [.num a, .num b] => if w = 64 then none else some (.num (a ^^^ b))
  | .uXor w, [.big a, .big b] => if w = 64 ∧ 0 ≤ a ∧ 0 ≤ b then some (.big ((a.toNat ^^^ b.toNat : Nat))) else none
  -- `a >>> (b & (w - 1))`
  | .uShr w, [.num a, .num b] => if w = 64 then none else some (.num (a >>> (b % w)))
  | .uShr w, [.big a, .big b] => if w = 64 ∧ 0 ≤ a ∧ 0 ≤ b then some (.big ((a.toNat >>> (b.toNat % w) : Nat))) else none
  | .strEq, [.str a, .str b] => some (.bool (decide (a = b)))
  | .strLt, [.str a, .str b] => some (.bool (TSString.stringLt (units a) (units b)))
  | .strAppend, [.str a, .str b] => some (.str (a ++ b))
  -- `Array.from(s)` gives the string's code points
  | .strChars, [.str a] => some (jlist ((TSString.decodeCP (units a)).map .num))
  -- `String.fromCodePoint` of each; of a surrogate is outside the model
  | .strOfChars, [l] => do
    let ns ← J.nums? (← l.list?)
    if ns.all fun n => decide n.isValidChar then some (.str (String.ofList (ns.map Char.ofNat))) else none
  | .natRepr, [.big a] => if 0 ≤ a then some (.str (Nat.repr a.toNat)) else none
  | .charToNat, [.num a] => some (.big a)
  | .charOfNat, [.big a] => if 0 ≤ a then some (.num (if a < 0xD800 ∨ (0xDFFF < a ∧ a < 0x110000) then a.toNat else 0)) else none
  | .arrEmpty _, [] => some (.arr [])
  | .arrSize, [.arr xs] => some (.big xs.length)
  | .arrGet, [.arr xs, .big i] => if 0 ≤ i then xs[i.toNat]? else none
  | .arrSet, [.arr xs, .big i, x] => if 0 ≤ i ∧ i.toNat < xs.length then some (.arr (xs.set i.toNat x)) else none
  | .arrPush, [.arr xs, x] => some (.arr (xs ++ [x]))
  | .arrOfList, [l] => l.list?.map .arr
  | .arrToList, [.arr xs] => some (jlist xs)
  | .arrAppend, [.arr xs, .arr ys] => some (.arr (xs ++ ys))
  | .listRevAppend, [l, k] => do some (jlist ((← l.list?).reverse ++ (← k.list?)))
  -- `xs.slice(a, b)`, for `a` and `b` not negative
  | .arrSlice, [.arr xs, .big a, .big b] => if 0 ≤ a ∧ 0 ≤ b then some (.arr ((xs.drop a.toNat).take (b.toNat - a.toNat))) else none
  | _, _ => none

/-- JavaScript: BigInt for Nat, Int and 64 bits, numbers below that. -/
@[reducible] def jsLang : Lang where
  nat n := .big n
  int i := .big i
  u w n := if w = 64 then .big n else .num n
  op := jop

/-! ## The meaning of code -/

/-- `{ ...o, f: v }` for `f`s that `o` has. -/
def override (o new : List (String × J)) : List (String × J) := o.map fun p => (p.1, (new.lookup p.1).getD p.2)

/-- `o` has each of the fields `fs`, once. -/
def Has (o : List (String × J)) (fs : List String) : Prop := (o.map (·.1)).Nodup ∧ fs.Nodup ∧ ∀ f ∈ fs, f ∈ o.map (·.1)

def JEnv.set (ρ : JEnv) (x : String) (w : J) : JEnv :=
  match ρ with
  | [] => []
  | (y, v) :: ρ => if x = y then (y, w) :: ρ else (y, v) :: JEnv.set ρ x w

/-- The variables of a block end with it. -/
def pop (ρ ρ' : JEnv) : JEnv := ρ'.drop (ρ'.length - ρ.length)

/-- How a list of statements ends. -/
inductive Out where
  | ret (w : J) | next (ρ : JEnv) | cont (ρ : JEnv)

mutual
inductive JEv [Lang] [JHost] (P : JProg) : JEnv → JE → J → Prop where
  | var {ρ x w} : ρ.lookup x = some w → JEv P ρ (.var x) w
  | big {ρ i nat} : JEv P ρ (.big i nat) (if nat then Lang.nat i.toNat else Lang.int i)
  | num {ρ n c} : JEv P ρ (.num n c) (.num n)
  | ncmp {ρ o a b m n} : JEv P ρ a (.num m) → JEv P ρ b (.num n) → JEv P ρ (.ncmp o a b) (.bool (o.run m n))
  | str {ρ s} : JEv P ρ (.str s) (.str s)
  | bool {ρ b} : JEv P ρ (.bool b) (.bool b)
  | null {ρ} : JEv P ρ .null .null
  | obj {ρ fs es ws} : JEvs P ρ es ws → JEv P ρ (.obj fs es) (.obj (fs.zip ws))
  | arr {ρ es ws} : JEvs P ρ es ws → JEv P ρ (.arr es) (.arr ws)
  | spread {ρ e o fs es ws} : JEv P ρ e (.obj o) → Has o fs → JEvs P ρ es ws →
      JEv P ρ (.spread e fs es) (.obj (override o (fs.zip ws)))
  | mem {ρ e o f w} : JEv P ρ e (.obj o) → o.lookup f = some w → JEv P ρ (.mem e f) w
  | idx {ρ e xs i w} : JEv P ρ e (.arr xs) → xs[i]? = some w → JEv P ρ (.idx e i) w
  | isNull {ρ e w} : JEv P ρ e w → JEv P ρ (.isNull e) (.bool w.isNull)
  | eqs {ρ e t s} : JEv P ρ e (.str t) → JEv P ρ (.eqs e s) (.bool (decide (t = s)))
  | not {ρ e b} : JEv P ρ e (.bool b) → JEv P ρ (.not e) (.bool !b)
  | andF {ρ a b} : JEv P ρ a (.bool false) → JEv P ρ (.and a b) (.bool false)
  | andT {ρ a b w} : JEv P ρ a (.bool true) → JEv P ρ b w → JEv P ρ (.and a b) w
  | orT {ρ a b} : JEv P ρ a (.bool true) → JEv P ρ (.or a b) (.bool true)
  | orF {ρ a b w} : JEv P ρ a (.bool false) → JEv P ρ b w → JEv P ρ (.or a b) w
  | cond {ρ c a b t w} : JEv P ρ c (.bool t) → JEv P ρ (if t then a else b) w → JEv P ρ (.cond c a b) w
  | call {ρ f es ws fn w} : JEvs P ρ es ws → P.lookup f = some fn → fn.params.length = ws.length → fn.loop = false →
      JSs P (fn.params.zip ws) fn.body (.ret w) → JEv P ρ (.call f es) w
  | callLoop {ρ f es ws fn w} : JEvs P ρ es ws → P.lookup f = some fn → fn.params.length = ws.length → fn.loop = true →
      Loop P (fn.params.zip ws) fn.body w → JEv P ρ (.call f es) w
  | prim {ρ o es ws w} : JEvs P ρ es ws → Lang.op o ws = some w → JEv P ρ (.prim o es) w
  /-- What the host returns is how the language holds some value of its type. -/
  | host {ρ f r es k τ ws w D v} : JEv P ρ f (.fn k τ) → JEvs P ρ es ws → JHost.host k τ ws = some w → Rep D r v w → JEv P ρ (.host f r es) w
inductive JEvs [Lang] [JHost] (P : JProg) : JEnv → List JE → List J → Prop where
  | nil {ρ} : JEvs P ρ [] []
  | cons {ρ e es w ws} : JEv P ρ e w → JEvs P ρ es ws → JEvs P ρ (e :: es) (w :: ws)
/-- Statements, run in order. -/
inductive JSs [Lang] [JHost] (P : JProg) : JEnv → List JS → Out → Prop where
  | nil {ρ} : JSs P ρ [] (.next ρ)
  | const {ρ x t e w ss o} : JEv P ρ e w → JSs P ((x, w) :: ρ) ss o → JSs P ρ (.const x t e :: ss) o
  | decl {ρ x t ss o} : JSs P ((x, .undef) :: ρ) ss o → JSs P ρ (.decl x t :: ss) o
  | set {ρ x e w ss o} : JEv P ρ e w → JSs P (ρ.set x w) ss o → JSs P ρ (.set x e :: ss) o
  | ret {ρ e w ss} : JEv P ρ e w → JSs P ρ (.ret e :: ss) (.ret w)
  | cont {ρ ss} : JSs P ρ (.cont :: ss) (.cont ρ)
  /-- A block, `if` or `switch` runs some statements `b`, which return, … -/
  | subRet {ρ s b w ss} : Sel P ρ s b → JSs P ρ b (.ret w) → JSs P ρ (s :: ss) (.ret w)
  | subCont {ρ s b ρ' ss} : Sel P ρ s b → JSs P ρ b (.cont ρ') → JSs P ρ (s :: ss) (.cont (pop ρ ρ'))
  | subNext {ρ s b ρ' ss o} : Sel P ρ s b → JSs P ρ b (.next ρ') → JSs P (pop ρ ρ') ss o → JSs P ρ (s :: ss) o
/-- The statements a compound statement runs. -/
inductive Sel [Lang] [JHost] (P : JProg) : JEnv → JS → List JS → Prop where
  | block {ρ b} : Sel P ρ (.block b) b
  | ifS {ρ c t a b} : JEv P ρ c (.bool t) → Sel P ρ (.ifS c a b) (if t then a else b)
  | switch {ρ k s cs d} : JEv P ρ k (.str s) → Sel P ρ (.switch k cs d) ((cs.lookup s).getD d)
/-- `while (true) { body }`, until it returns. -/
inductive Loop [Lang] [JHost] (P : JProg) : JEnv → List JS → J → Prop where
  | done {ρ b w} : JSs P ρ b (.ret w) → Loop P ρ b w
  | again {ρ b ρ' w} : JSs P ρ b (.cont ρ') → Loop P (pop ρ ρ') b w → Loop P ρ b w
end

end Leanto.Verification
