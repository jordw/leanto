import Leanto.Backend.TypeScript.TSSyntax
import Leanto.Backend.TypeScript.TSString
/-!
# What TypeScript means: the part of it that leanto writes, and that rt.ts is written in

Trusted: that a JavaScript engine does what `eval` and `run` say. They know nothing of leanto: a call of a function of
rt.ts runs that function's own code. What isn't here has no meaning (`none`), so nothing can be proved of code that uses
it; so has an operation that throws, and arithmetic on numbers whose result a double doesn't hold exactly.

A run can also end as `long`: it read an array or a string longer than `maxLen`. JavaScript has no such arrays, but Lean
has such lists, and no promise is made of them.

Values have no identity: `===` of two objects has no meaning, and an array is changed only by the function that made it,
before anything else can see it (`Func.ok`).

`n`, the fuel, bounds how deep a run goes. A result is one that every larger `n` gives too (`Evals`, `Runs`, `Calls`).
-/
namespace Leanto.Backend.TypeScript
open Correctness.Runtime (TSString.Units)
open Check.Read (X S)
open Correctness.Runtime

inductive Val where
  | big (i : Int) | num (i : Int) | bool (b : Bool) | null | undef
  /-- a number over 2^53 - 1: which one isn't said -/
  | far
  /-- UTF-16 units -/
  | str (u : List Nat)
  | obj (fs : List (String × Val)) | arr (xs : List Val)
  /-- a function that the host passed in -/
  | fn (k : Nat)
  deriving Repr, Inhabited

/-- How a computation ends. -/
inductive Res (α : Type) where
  | none | long | ok (a : α)
  deriving Repr, Inhabited
def Res.bind {α β} : Res α → (α → Res β) → Res β
  | .none, _ => .none | .long, _ => .long | .ok a, f => f a
def Res.of {α} : Option α → Res α | some a => .ok a | Option.none => .none

/-- What JavaScript's arrays can hold (ECMAScript 10.4.2.2); its strings can hold more. -/
def maxLen : Nat := 4294967295
def length (n : Nat) : Res Val := if n ≤ maxLen then .ok (.num n) else .long

/-- ECMAScript `Number.isSafeInteger`: whole numbers up to this one are exact. -/
def safe (i : Int) : Bool := decide (-9007199254740991 ≤ i ∧ i ≤ 9007199254740991)
def number (i : Int) : Res Val := if safe i then .ok (.num i) else .none

/-- `typeof` -/
def Val.type : Val → String
  | .big _ => "bigint" | .num _ | .far => "number" | .bool _ => "boolean" | .undef => "undefined"
  | .str _ => "string" | .fn _ => "function" | .null | .obj _ | .arr _ => "object"
/-- `===`. Of `null` and anything; else of two values of one type that has no identity. -/
def strictEq : Val → Val → Res Bool
  | .null, .null => .ok true
  | .null, _ | _, .null => .ok false
  | .big a, .big b | .num a, .num b => .ok (decide (a = b))
  | .bool a, .bool b => .ok (a == b)
  | .str a, .str b => .ok (decide (a = b))
  | _, _ => .none

/-- ECMAScript `ToUint32` and `ToInt32`, of a whole number. -/
def toU32 (i : Int) : Nat := (i % 4294967296).toNat
def toI32 (i : Int) : Int := if toU32 i < 2147483648 then toU32 i else toU32 i - 4294967296

/-- An operator at its operands' values. BigInt's `/` truncates toward zero and `%` has the sign of the dividend; both
throw at zero. BigInt's operators on bits, and `*` of numbers (which can give `-0`), are here for operands that aren't negative. -/
def binop (o : String) (a b : Val) : Res Val :=
  if o = "===" then (strictEq a b).bind fun r => .ok (.bool r)
  else if o = "!==" then (strictEq a b).bind fun r => .ok (.bool !r)
  else match a, b with
  | .big a, .big b =>
    if o = "+" then .ok (.big (a + b)) else if o = "-" then .ok (.big (a - b)) else if o = "*" then .ok (.big (a * b))
    else if o = "/" then if b = 0 then .none else .ok (.big (a.tdiv b))
    else if o = "%" then if b = 0 then .none else .ok (.big (a.tmod b))
    else if o = "<" then .ok (.bool (decide (a < b))) else if o = "<=" then .ok (.bool (decide (a ≤ b)))
    else if o = ">" then .ok (.bool (decide (b < a))) else if o = ">=" then .ok (.bool (decide (b ≤ a)))
    else if a < 0 ∨ b < 0 then .none
    else if o = "^" then .ok (.big (a.toNat ^^^ b.toNat : Nat)) else if o = "&" then .ok (.big (a.toNat &&& b.toNat : Nat))
    else if o = ">>" then .ok (.big (a.toNat >>> b.toNat : Nat)) else .none
  | .num a, .num b =>
    if o = "+" then number (a + b) else if o = "-" then number (a - b) else if o = "*" then if a < 0 ∨ b < 0 then .none else number (a * b)
    else if o = "<" then .ok (.bool (decide (a < b))) else if o = "<=" then .ok (.bool (decide (a ≤ b)))
    else if o = ">" then .ok (.bool (decide (b < a))) else if o = ">=" then .ok (.bool (decide (b ≤ a)))
    else if o = "^" then .ok (.num (toI32 (toU32 a ^^^ toU32 b : Nat))) else if o = "&" then .ok (.num (toI32 (toU32 a &&& toU32 b : Nat)))
    else if o = ">>>" then .ok (.num (toU32 a >>> (toU32 b % 32) : Nat)) else .none
  | .str a, .str b => if o = "+" then .ok (.str (a ++ b)) else .none
  | _, _ => .none

/-- What stands before a value. -/
def unop (o : String) (v : Val) : Res Val :=
  if o = "typeof" then .ok (.str (v.type.toList.map (·.toNat))) else match v with
  | .big i => if o = "-" then .ok (.big (-i)) else .none
  | .bool b => if o = "!" then .ok (.bool !b) else .none
  | _ => .none
/-- The names that are values. -/
def constant (s : String) : Res Val :=
  if s = "true" then .ok (.bool true) else if s = "false" then .ok (.bool false) else if s = "null" then .ok .null else .none

def digits (n : Nat) : List Nat := (Nat.toDigits 10 n).map (·.toNat)

/-- The language's own functions. -/
def global (f : String) (vs : List Val) : Res Val :=
  match vs with
  | [.num i] => if f = "BigInt" then .ok (.big i) else .none
  | [.big i] => if f = "Number" then if safe i then .ok (.num i) else if 0 < i then .ok .far else .none else .none
  | _ => .none
def static (m f : String) (vs : List Val) : Res Val :=
  match vs with
  | [.num k, .big i] => if m = "BigInt" ∧ f = "asUintN" ∧ 0 ≤ k then .ok (.big (i % 2 ^ k.toNat)) else .none
  | [.num a, .num b] => if m = "Math" ∧ f = "imul" then .ok (.num (toI32 (a * b))) else .none
  -- (`.far` may be infinity)
  | [.far] => .none
  | [v] => if m = "Number" ∧ f = "isInteger" then .ok (.bool (match v with | .num _ => true | _ => false))
    else if m = "Array" ∧ f = "isArray" then .ok (.bool (match v with | .arr _ => true | _ => false)) else match v with
    | .num n => if m = "String" ∧ f = "fromCodePoint" ∧ 0 ≤ n ∧ n ≤ 0x10ffff then .ok (.str (TSString.encCP n.toNat)) else .none
    | .str u => if m = "Array" ∧ f = "from" then .ok (.arr ((TSString.decodeCP u).map fun n => .str (TSString.encCP n))) else .none
    | _ => .none
  | _ => .none
/-- Where `slice` starts or ends, in something of length `n`. -/
def bound (n : Nat) : Val → Option Nat
  | .num i => if 0 ≤ i then some (min i.toNat n) else Option.none
  | .far => some n
  | _ => Option.none
def method (v : Val) (f : String) (vs : List Val) : Res Val :=
  match v, vs with
  | .big i, [] => if f = "toString" ∧ 0 ≤ i then .ok (.str (digits i.toNat)) else .none
  | .arr xs, [] => if f = "slice" then .ok (.arr xs) else .none
  | .arr xs, [a, b] =>
    if f = "slice" then if xs.length ≤ maxLen then
      match bound xs.length a, bound xs.length b with
      | some i, some j => .ok (.arr ((xs.drop i).take (j - i)))
      | _, _ => .none
    else .long else .none
  | .str u, [.num i] =>
    if f = "codePointAt" ∧ 0 ≤ i ∧ i.toNat < u.length then .ok (.num (TSString.codePointAt u i.toNat)) else .none
  | _, _ => .none

/-- `{ …, f: v }`: a field that is there already gets another value. -/
def put (fs : List (String × Val)) (f : String) (v : Val) : List (String × Val) :=
  match fs with
  | [] => [(f, v)]
  | (g, w) :: fs => if g = f then (g, v) :: fs else (g, w) :: put fs f v
def puts (fs new : List (String × Val)) : List (String × Val) := if fs.isEmpty then new else new.foldl (fun fs p => put fs p.1 p.2) fs

/-- The field `f`, or an array's or a string's length. -/
def member (v : Val) (f : String) : Res Val :=
  match v with
  | .obj fs => .of (fs.lookup f)
  | .arr xs => if f = "length" then length xs.length else .none
  | .str u => if f = "length" then length u.length else .none
  | _ => .none
def element (v i : Val) : Res Val :=
  match v, i with
  | .arr xs, .num i => if xs.length ≤ maxLen then if 0 ≤ i then .of xs[i.toNat]? else .none else .long
  | .arr xs, .far => if xs.length ≤ maxLen then .none else .long
  | _, _ => .none

abbrev Env := List (String × Val)
def Env.set (ρ : Env) (x : String) (w : Val) : Env :=
  match ρ with
  | [] => []
  | (y, v) :: ρ => if x = y then (y, w) :: ρ else (y, v) :: Env.set ρ x w
/-- The variables of a block end with it. -/
def Env.pop (ρ ρ' : Env) : Env := ρ'.drop (ρ'.length - ρ.length)

/-- A file that another one imports: its functions, the names of those that it exports, and the files that it imports itself,
by the names that it gives them. -/
inductive File where
  | mk (own : List Func) (exports : List String) (files : List (String × File))
  deriving Inhabited
def File.own : File → List Func | .mk o _ _ => o
def File.exports : File → List String | .mk _ e _ => e
def File.files : File → List (String × File) | .mk _ _ f => f

/-- A module: its functions, those of the module that it imports as `rt`, what the host's functions return, and the other files
that it imports, which have the same `rt`. -/
structure Module where
  own : List Func
  rt : List Func := []
  host : Nat → List Val → Option Val := fun _ _ => Option.none
  files : List (String × File) := []
def find (fs : List Func) (f : String) : Option Func := List.find? (fun g => decide (g.name = f)) fs
def globals : List String := ["BigInt", "Number", "Math", "String", "Array"]

/-! ## Names -/

mutual
/-- That no name is declared where it is already in `seen`, and that only what is in `vars` is assigned. Elsewhere a name
can be in reach before its `const` has run, or be a `const`'s, and to use it so throws. -/
def inScope (seen vars : List String) (ss : List S) : Bool :=
  match ss with
  | [] => true
  | .decl x t _ :: ss => !seen.contains x && inScope (x :: seen) (if t = "let" then x :: vars else vars) ss
  | s :: ss => inScopeS seen vars s && inScope seen vars ss
def inScopeS (seen vars : List String) (s : S) : Bool :=
  match s with
  | .set x _ => vars.contains x
  | .block b | .loop b | .whileS _ b => inScope seen vars b
  | .ifS _ a b => inScope seen vars a && inScope seen vars b
  | .switch _ cs (some d) => inScopeC seen vars cs && inScope seen vars d
  | _ => true
def inScopeC (seen vars : List String) (cs : List (List X × Option String × List S)) : Bool :=
  match cs with
  | [] => true
  | (_, _, b) :: cs => inScope seen vars b && inScopeC seen vars cs
end
def distinct : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

/-- `x.push(e)`: `x` and `e`. No other call is a statement here. -/
def pushed : X → Option (String × X) | .call (.mem (.id x) f) [e] => if f = "push" then some (x, e) else none | _ => none
mutual
/-- The arrays that some statements change. -/
def changes (ss : List S) : List String :=
  match ss with
  | [] => []
  | s :: ss => changesS s ++ changes ss
def changesS (s : S) : List String :=
  match s with
  | .run e => (pushed e).toList.map (·.1)
  | .setAt x _ _ => [x]
  | .block b | .loop b | .whileS _ b => changes b
  | .ifS _ a b => changes a ++ changes b
  | .switch _ cs (some d) => changesC cs ++ changes d
  | _ => []
def changesC (cs : List (List X × Option String × List S)) : List String :=
  match cs with
  | [] => []
  | (_, _, b) :: cs => changes b ++ changesC cs
end
mutual
/-- That `e` uses none of `ms` but for its length and its elements. -/
def X.keeps (ms : List String) (e : X) : Bool :=
  match e with
  | .id x => !ms.contains x
  | .mem (.id x) f => f == "length" || !ms.contains x
  | .idx (.id _) i => X.keeps ms i
  | .mem e _ | .un _ e | .cast _ e | .dots e => X.keeps ms e
  | .idx a b | .bin _ a b => X.keeps ms a && X.keeps ms b
  | .cond c a b => X.keeps ms c && X.keeps ms a && X.keeps ms b
  | .call f es => X.keeps ms f && X.keepsL ms es
  | .arr es => X.keepsL ms es
  | .obj _ fs => X.keepsF ms fs
  -- (literals; and what isn't TypeScript has no meaning, whatever this says)
  | _ => true
def X.keepsL (ms : List String) (es : List X) : Bool := match es with | [] => true | e :: es => X.keeps ms e && X.keepsL ms es
def X.keepsF (ms : List String) (fs : List (String × X)) : Bool :=
  match fs with | [] => true | (_, e) :: fs => X.keeps ms e && X.keepsF ms fs
end
/-- An array that nothing else has: a literal, or what an array's `slice` gives (not the function `slice` of one of `gs`, the files). -/
def X.isNew (gs : List String) : X → Bool
  | .arr _ => true
  | .call (.mem (.id g) f) _ => f == "slice" && !gs.contains g
  | .call (.mem _ f) _ => f == "slice"
  | .cast _ e => X.isNew gs e
  | _ => false
mutual
/-- That what some statements change is theirs until they return it: it starts new, and has no other name. -/
def ownsAll (gs ms : List String) (ss : List S) : Bool :=
  match ss with
  | [] => true
  | s :: ss => owns gs ms s && ownsAll gs ms ss
def owns (gs ms : List String) (s : S) : Bool :=
  match s with
  | .decl x _ (some e) => X.keeps ms e && (!ms.contains x || X.isNew gs e)
  | .decl x _ none => !ms.contains x
  | .set x e => !ms.contains x && X.keeps ms e
  | .ret (.id _) => true
  | .ret e => X.keeps ms e
  | .run e => (pushed e).all fun p => X.keeps ms p.2
  | .setAt _ i e => X.keeps ms i && X.keeps ms e
  | .block b | .loop b => ownsAll gs ms b
  | .whileS c b => X.keeps ms c && ownsAll gs ms b
  | .ifS c a b => X.keeps ms c && ownsAll gs ms a && ownsAll gs ms b
  | .switch k cs (some d) => X.keeps ms k && ownsC gs ms cs && ownsAll gs ms d
  -- (`continue` and `break`; and what isn't TypeScript has no meaning, whatever this says)
  | _ => true
def ownsC (gs ms : List String) (cs : List (List X × Option String × List S)) : Bool :=
  match cs with
  | [] => true
  | (_, _, b) :: cs => ownsAll gs ms b && ownsC gs ms cs
end

mutual
/-- `break` is in a loop or a `switch`, and `continue` in a loop: elsewhere the file doesn't load. -/
def placed (loop sw : Bool) (ss : List S) : Bool :=
  match ss with
  | [] => true
  | s :: ss => placedS loop sw s && placed loop sw ss
def placedS (loop sw : Bool) (s : S) : Bool :=
  match s with
  | .brk => loop || sw
  | .cont => loop
  | .block b => placed loop sw b
  | .ifS _ a b => placed loop sw a && placed loop sw b
  | .loop b | .whileS _ b => placed true sw b
  | .switch _ cs (some d) => placedC loop cs && placed loop true d
  | _ => true
def placedC (loop : Bool) (cs : List (List X × Option String × List S)) : Bool :=
  match cs with
  | [] => true
  | (_, _, b) :: cs => placed loop true b && placedC loop cs
end

/-- `g` declares each name once, and none that is `rt`, a function's, a file's or the language's; it changes no array but its own; and
`break` and `continue` are where they can be. -/
def Func.ok (M : Module) (g : Func) : Bool :=
  let ms := changes g.body
  distinct g.params && inScope (g.params ++ "rt" :: globals ++ M.own.map (·.name) ++ M.files.map (·.1)) g.params g.body &&
    (ms.isEmpty || !ms.any g.params.contains && ownsAll ("rt" :: M.files.map (·.1)) ms g.body) && placed false false g.body

/-! ## Runs -/

/-- How some statements end. -/
inductive End where
  | ret (w : Val) | next (ρ : Env) | cont (ρ : Env) | brk (ρ : Env)
  deriving Repr, Inhabited
/-- `ρ`: the variables before the block that ends so. -/
def End.pop (ρ : Env) : End → End
  | .ret w => .ret w | .next ρ' => .next (ρ.pop ρ') | .cont ρ' => .cont (ρ.pop ρ') | .brk ρ' => .brk (ρ.pop ρ')

def Val.bool? : Val → Res Bool | .bool b => .ok b | _ => .none
def Val.arr? : Val → Res (List Val) | .arr xs => .ok xs | _ => .none
def Val.obj? : Val → Res (List (String × Val)) | .obj fs => .ok fs | _ => .none
def Val.str? : Val → Res (List Nat) | .str u => .ok u | _ => .none
/-- The string that a `case` is for. -/
def label : X → Option (List Nat) | .str n => some (TSString.enc n.toList) | _ => none
def isLabel (u : List Nat) (x : X) : Bool := decide (label x = some u)
/-- The statements that a `switch` runs, and whether they are the default's. -/
def pickCase (u : List Nat) (cs : List (List X × Option String × List S)) (d : List S) : List S × Bool :=
  match cs with
  | [] => (d, true)
  | (ns, _, b) :: cs => if ns.any (isLabel u) then (b, false) else pickCase u cs d

/-- What `f`, called, is: `g.f` of the language, of `rt` or of another file, a method, a function of the module, or one that a variable holds. -/
inductive Callee where
  | rt (f : String) | static (m f : String) | method (e : X) (f : String) | own (f : String) | global (f : String) | host (k : Nat) | other (F : File) (f : String) | bad
def callee (M : Module) (ρ : Env) (f : X) : Callee :=
  match f with
  | .id f => match ρ.lookup f with
    | some (.fn k) => .host k
    | some _ => .bad
    | none => if (find M.own f).isSome then .own f else .global f
  | .mem (.id g) f => match ρ.lookup g with
    | some _ => .method (.id g) f
    | none => if g = "rt" then .rt f else if (find M.own g).isSome then .bad else match M.files.lookup g with
      | some F => .other F f
      | none => .static g f
  | .mem e f => .method e f
  | _ => .bad

/-- What `rt.asked` is given: a type's name, a value, and a function of the module. -/
def asksOf : List X → Option (X × X × String) | [k, e, .id g] => some (k, e, g) | _ => none

mutual
def eval (n : Nat) (M : Module) (ρ : Env) (e : X) : Res Val :=
  match n with
  | 0 => .none
  | n + 1 => match e with
    | .id x => .of (ρ.lookup x)
    | .int k s => if s = "n" then .ok (.big k) else if s = "" then number k else .none
    | .chr k => number k
    | .str s => .ok (.str (TSString.enc s.toList))
    | .sym s => constant s
    | .un o e => (eval n M ρ e).bind (unop o)
    | .bin o a b =>
      (eval n M ρ a).bind fun v =>
      if o = "&&" then v.bool?.bind fun t => if t then eval n M ρ b else .ok (.bool false)
      else if o = "||" then v.bool?.bind fun t => if t then .ok (.bool true) else eval n M ρ b
      else (eval n M ρ b).bind fun w => binop o v w
    | .cond c a b => (eval n M ρ c).bind fun v => v.bool?.bind fun t => eval n M ρ (if t then a else b)
    | .cast _ e => eval n M ρ e
    | .obj _ fs => (evalF n M ρ [] fs).bind fun fs => .ok (.obj fs)
    | .arr es => (evals n M ρ es).bind fun vs => .ok (.arr vs)
    | .mem e f => (eval n M ρ e).bind fun v => member v f
    | .idx e i => (eval n M ρ e).bind fun v => (eval n M ρ i).bind fun w => element v w
    | .call f es => match callee M ρ f with
      | .rt f => if (find M.rt f).isSome then (evals n M ρ es).bind fun vs => call n { M with own := M.rt, rt := [], files := [] } f vs
        -- `rt.made(v, …)` gives `v`
        else if f = "made" then (evals n M ρ es).bind fun vs => .of vs.head?
        -- `rt.asked(k, e, is)`: `is(e)`, or `true` with no question. So it is `true` where `is(e)` is, and what else it gives isn't said
        else if f = "asked" then match asksOf es with
          | some (k, e, g) => if (ρ.lookup g).isSome then .none else
            (eval n M ρ k).bind fun _ => (eval n M ρ e).bind fun v => (call n M g [v]).bind fun | .bool true => .ok (.bool true) | _ => .none
          | none => .none
        else .none
      | .other F f => (evals n M ρ es).bind fun vs => if F.exports.contains f then call n { M with own := F.own, files := F.files } f vs else .none
      | .own f => (evals n M ρ es).bind fun vs => call n M f vs
      | .global f => (evals n M ρ es).bind fun vs => global f vs
      | .static m f => (evals n M ρ es).bind fun vs => static m f vs
      | .method e f => (eval n M ρ e).bind fun v => (evals n M ρ es).bind fun vs => method v f vs
      | .host k => (evals n M ρ es).bind fun vs => .of (M.host k vs)
      | .bad => .none
    -- (`...e` is no value, and the others aren't TypeScript's)
    | _ => .none
/-- Some values, in order: of `...e`, the array's. -/
def evals (n : Nat) (M : Module) (ρ : Env) (es : List X) : Res (List Val) :=
  match n with
  | 0 => .none
  | n + 1 => match es with
    | [] => .ok []
    | .dots e :: es => (eval n M ρ e).bind fun v => v.arr?.bind fun xs => (evals n M ρ es).bind fun vs => .ok (xs ++ vs)
    | e :: es => (eval n M ρ e).bind fun v => (evals n M ρ es).bind fun vs => .ok (v :: vs)
/-- An object that has the fields `acc`, and then these. -/
def evalF (n : Nat) (M : Module) (ρ : Env) (acc : List (String × Val)) (fs : List (String × X)) : Res (List (String × Val)) :=
  match n with
  | 0 => .none
  | n + 1 => match fs with
    | [] => .ok acc
    | (_, .dots e) :: fs => (eval n M ρ e).bind fun v => v.obj?.bind fun new => evalF n M ρ (puts acc new) fs
    | (f, e) :: fs => (eval n M ρ e).bind fun v => evalF n M ρ (put acc f v) fs
/-- The module's function `f` at some arguments. -/
def call (n : Nat) (M : Module) (f : String) (vs : List Val) : Res Val :=
  match n with
  | 0 => .none
  | n + 1 => match find M.own f with
    | some g =>
      if g.params.length = vs.length ∧ g.ok M = true then
        (run n M (g.params.zip vs) g.body).bind fun | .ret w => .ok w | _ => .none
      else .none
    | none => .none
def run (n : Nat) (M : Module) (ρ : Env) (ss : List S) : Res End :=
  match n with
  | 0 => .none
  | n + 1 => match ss with
    | [] => .ok (.next ρ)
    | .decl x _ (some e) :: ss => (eval n M ρ e).bind fun v => run n M ((x, v) :: ρ) ss
    | .decl x _ none :: ss => run n M ((x, .undef) :: ρ) ss
    | .set x e :: ss => (eval n M ρ e).bind fun v => run n M (ρ.set x v) ss
    | .run e :: ss => match pushed e with
      | some (x, e) => (Res.of (ρ.lookup x)).bind fun v => v.arr?.bind fun xs => (eval n M ρ e).bind fun w =>
        run n M (ρ.set x (.arr (xs ++ [w]))) ss
      | none => .none
    | .setAt x i e :: ss => (Res.of (ρ.lookup x)).bind fun v => v.arr?.bind fun xs => (eval n M ρ i).bind fun j =>
      (eval n M ρ e).bind fun w => (element (.arr xs) j).bind fun _ =>
      match j with
      | .num j => run n M (ρ.set x (.arr (xs.set j.toNat w))) ss
      | _ => .none
    | .ret e :: _ => (eval n M ρ e).bind fun v => .ok (.ret v)
    | .cont :: _ => .ok (.cont ρ)
    | .brk :: _ => .ok (.brk ρ)
    | .block b :: ss => (run n M ρ b).bind fun r => andThen n M (r.pop ρ) ss
    | .ifS c a b :: ss => (eval n M ρ c).bind fun v => v.bool?.bind fun t =>
      (run n M ρ (if t then a else b)).bind fun r => andThen n M (r.pop ρ) ss
    | .switch k cs (some d) :: ss => (eval n M ρ k).bind fun v => v.str?.bind fun u =>
      let (b, last) := pickCase u cs d
      (run n M ρ b).bind fun r => match r.pop ρ with
        | .brk ρ' => run n M ρ' ss
        -- (a case that ends without `break` goes on with the next one)
        | .next ρ' => if last then run n M ρ' ss else .none
        | r => .ok r
    | .loop b :: ss => (run n M ρ b).bind fun r => again n M (r.pop ρ) (.loop b) ss
    | .whileS c b :: ss => (eval n M ρ c).bind fun v => v.bool?.bind fun t =>
      if t then (run n M ρ b).bind fun r => again n M (r.pop ρ) (.whileS c b) ss else run n M ρ ss
    -- (they aren't TypeScript's; and a `switch` always says what else there is)
    | .setF .. :: _ | .switch _ _ none :: _ => .none
/-- `ss`, after something that ended so. -/
def andThen (n : Nat) (M : Module) (r : End) (ss : List S) : Res End :=
  match n with
  | 0 => .none
  | n + 1 => match r with
    | .next ρ => run n M ρ ss
    | r => .ok r
/-- The loop `s` after a turn that ended so, and then `ss`. -/
def again (n : Nat) (M : Module) (r : End) (s : S) (ss : List S) : Res End :=
  match n with
  | 0 => .none
  | n + 1 => match r with
    | .next ρ | .cont ρ => run n M ρ (s :: ss)
    | .brk ρ => run n M ρ ss
    | .ret w => .ok (.ret w)
end

/-! ## Results that don't depend on the fuel -/

/-- `p` holds of all but some of the numbers. -/
def Soon (p : Nat → Prop) : Prop := ∃ n, ∀ m, p (m + n)
/-- It gives `a`, unless something is too long. -/
def Res.Gives {α} (r : Res α) (a : α) : Prop := r = .ok a ∨ r = .long

def Evals (M : Module) (ρ : Env) (e : X) (v : Val) : Prop := Soon fun n => (eval n M ρ e).Gives v
def EvalsAll (M : Module) (ρ : Env) (es : List X) (vs : List Val) : Prop := Soon fun n => (evals n M ρ es).Gives vs
def EvalsF (M : Module) (ρ : Env) (acc : List (String × Val)) (fs : List (String × X)) (r : List (String × Val)) : Prop :=
  Soon fun n => (evalF n M ρ acc fs).Gives r
/-- A call of the module's function `f` gives `w`. -/
def Calls (M : Module) (f : String) (vs : List Val) (w : Val) : Prop := Soon fun n => (call n M f vs).Gives w
def Runs (M : Module) (ρ : Env) (ss : List S) (r : End) : Prop := Soon fun n => (run n M ρ ss).Gives r

end Leanto.Backend.TypeScript
