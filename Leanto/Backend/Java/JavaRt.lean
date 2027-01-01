import LeantoFiles.Java
import Leanto.Backend.Dyn.Rt
import Leanto.Backend.Java.JavaRuntime
import Leanto.Backend.Java.JavaRead
/-!
# Rt.java, read, and what it does

`rtText` is the runtime that gen writes beside generated code, and `rt` its static methods, as `functions` reads them from that text
when this file is built. The theorems (JavaRtProof.lean) are about `rt`. What those methods do is Dyn/Rt.lean's to say, with what is
Java's own (`javaLib`). Trusted: that Java does this.

* An `int` is 32 bits, a `long` 64 and a `char` 16. An `Array`, an `Object[]` and a `java.util.List` have a tuple's values; no array and
  no string is of 2 ^ 31 or more: of the length of one nothing is said.
* A string is one that has no half of a surrogate pair, and its indexes are of its UTF-16 units. A `StringBuilder` is the string in it.
* `for (a; q; s) b` is `a` and then `while (q) { b s }`; where `b` has `if (p) continue;`, what follows that is in its `else`.
  `if (p || ++i == n || q) return e;` is an `if` for each of the three, in their order.
* Types aren't read, nor that one is cast to `Array<A>` that is an `Array`. A name with a capital and a point is the class's: `Math.min`.
-/
namespace Leanto.Backend.Java.Rt
open Lean Check.Read
open Leanto.Backend.Dyn (Val Env clsVal)
open Leanto.Backend.Dyn.Rt
open Correctness.Runtime.TSString (enc codePointAt)

/-- The runtime, as gen writes it. -/
def rtText : String := LeantoFiles.Java.rt

/-! ## Reading -/

def lang : Lang := { Read.lang with unused := Read.lang.unused.filter fun s => !["++", "--", "+=", "-=", "[", "]"].contains s }
/-- A type, which nothing asks for. -/
def type : R Unit := do
  if ← isWord "char" then skip1 else discard Read.type
  if ← isSym "[" then skip1; eat "]"
def grammar : Grammar := { Read.grammar with
  prefixes w := if w == .sym "++" then some ("++", 10) else Read.grammar.prefixes w
  more self p a := do
    if p ≤ 5 && ((← isSym "==") || (← isSym "!=")) && (← isWord "null" 1) then
      let is ← isSym "=="
      skip1; skip1
      return some (if is then .isNull a else .un "!" (.isNull a))
    Read.grammar.more self p a
  primary self := do
    if ← isWord "new" then
      skip1
      let (n, _) ← Read.type
      if n == "Object" && (← isSym "[") then
        let [k] ← parts (self 0) "]" | fail "expected a length"
        return .call (.id "new Object[]") [k]
      match n, ← parts (self 0) ")" with
      | "Array", [e] => return e
      | "List", es => return .new "Rt.List" es
      | n, es => return .call (.id s!"new {n}") es
    if (← isWord "Object") && (← isSym "[" 1) then skip1; skip1; eat "]"; eat "."; eatWord "class"; return .cls "Object[]"
    match ← Read.grammar.primary self with
    | .cast t e => if t == "Array<A>" && e matches .id _ then return e else fail "expected no cast"
    | e => return e
  suffix self a := do
    match a with
    | .mem (.id x) f =>
      if x.front.isUpper && f != "class" && !(← isSym "." ) then
        if ← isSym "(" then return some (.call (.id s!"{x}.{f}") (← parts (self 0) ")"))
        return some (.id s!"{x}.{f}")
      -- a check that is passed in
      if f == "test" && (← isSym "(") then return some (.call (.id x) (← parts (self 0) ")"))
    | _ => pure ()
    if ← isSym "[" then
      let [i] ← parts (self 0) "]" | fail "expected one index"
      return some (.idx a i)
    Read.grammar.suffix self a }

def goOn : St := .run (.id "continue")
/-- What is after `if (q) continue;` is done where `q` isn't so. -/
partial def skips : List St → R (List St)
  | [] => return []
  | .ifS q [.run (.id "continue")] [] :: r => return [.ifS q [] (← skips r)]
  | .run (.id "continue") :: _ => fail "expected continue after an if"
  | s :: r => return s :: (← skips r)
def one : X := .int 1
partial def hasStep : X → Bool
  | .un "++" _ => true | .un _ e | .isNull e | .mem e _ | .isA e _ _ | .cast _ e => hasStep e | .bin _ a b | .idx a b => hasStep a || hasStep b
  | .cond a b c => hasStep a || hasStep b || hasStep c | .call f es => hasStep f || es.any hasStep | .new _ es | .tup es => es.any hasStep | _ => false
/-- The parts of `a || b`. -/
def ors : X → List X | .bin "||" a b => ors a ++ [b] | e => [e]
def ifs (q : X) (a b : List St) : R (List St) := do
  if !hasStep q then
    -- `if (e instanceof T y) return y;`
    if let (.isA (.id x) [t] (some y), []) := (q, b) then return [.ifS (.isA (.id x) [t] none) (.set y (.id x) :: a) []]
    return [.ifS q a b]
  let ([.ret _], []) := (a, b) | fail "expected only a return"
  return (← (ors q).mapM fun
    | .bin o (.un "++" (.id i)) e => do
      if hasStep e then fail "expected one ++"
      return [St.set i (.bin "+" (.id i) one), .ifS (.bin o (.id i) e) a []]
    | e => do
      if hasStep e then fail "expected ++ first"
      return [St.ifS e a []]).flatten
/-- `r[n++] = e`, where `e` doesn't have `n` in it. -/
def stepAt : R (Option (List St)) := do
  let s ← get
  try
    let r ← ident grammar
    eat "["; let n ← ident grammar; eat "++"; eat "]"; eat "="
    let e ← expr grammar; eat ";"
    let .mem (.id x) _ := e | fail "expected a field"
    if x == n then fail "expected another"
    return some [.setAt r (.id n) e, .set n (.bin "+" (.id n) one)]
  catch _ => set s; return none
mutual
/-- `{ … }`, or one statement. -/
partial def body : R (List St) := do
  if ← isSym "{" then
    skip1
    let rec go (acc : List St) : R (List St) := do if ← isSym "}" then skip1; return acc else go (acc ++ (← stmt))
    go []
  else stmt
/-- A step, as `i++` or `x = e`, without what ends it. -/
partial def change : R St := do
  let x ← ident grammar
  match ← peek with
  | .sym "++" => skip1; return .set x (.bin "+" (.id x) one)
  | .sym "--" => skip1; return .set x (.bin "-" (.id x) one)
  | .sym "+=" => skip1; return .set x (.bin "+" (.id x) (← expr grammar))
  | .sym "-=" => skip1; return .set x (.bin "-" (.id x) (← expr grammar))
  | _ => eat "="; return .set x (← expr grammar)
/-- `T x = e`, `T x` -/
partial def decl? : R (Option (List St)) := do
  let s ← get
  try
    type
    let x ← ident grammar
    if ← isSym ";" then return some []
    eat "="
    return some [.set x (← expr grammar)]
  catch _ => set s; return none
partial def stmt : R (List St) := do
  match ← peek with
  | .word "return" => skip1; let e ← expr grammar; eat ";"; return [.ret e]
  | .word "throw" => skip1; let e ← expr grammar; eat ";"; return [.raise e]
  | .word "continue" => skip1; eat ";"; return [goOn]
  | .word "while" => skip1; eat "("; let q ← expr grammar; eat ")"; return [.whileS q (← skips (← body))]
  | .word "for" =>
    skip1; eat "("
    let a ← if ← isSym ";" then pure [] else match ← decl? with | some a => pure a | none => fail "expected a variable"
    eat ";"
    let q ← expr grammar
    eat ";"
    let s ← change
    eat ")"
    return a ++ [.whileS q ((← skips (← body)) ++ [s])]
  | .word "if" =>
    skip1; eat "("; let q ← expr grammar; eat ")"
    let a ← body
    let b ← if ← isWord "else" then (do skip1; body) else pure []
    ifs q a b
  | _ =>
    if let some a ← stepAt then return a
    if let some a ← decl? then eat ";"; return a
    let s ← get
    -- `r[i] = e`, `r[n++] = e`, `b.append…(e)`, `System.arraycopy(…)`
    match ← expr grammar with
    | .call (.mem (.id b) "appendCodePoint") [e] => eat ";"; return [.push b e]
    | .call (.id "System.arraycopy") [a, i, .id r, j, n] => eat ";"; return [.set r (.call (.id "System.arraycopy") [a, i, .id r, j, n])]
    | .idx (.id r) i => eat "="; let e ← expr grammar; eat ";"; return [.setAt r i e]
    | _ => set s; let s ← change; eat ";"; return [s]
end
def func : R Func := do
  unless (← isWord "public") || (← isWord "private") do fail "expected public or private"
  skip1; eatWord "static"
  if ← isSym "<" then discard <| parts (ident grammar) ">"
  type
  let name ← ident grammar
  let ps ← parts (do type; ident grammar) ")"
  unless ps.eraseDups.length == ps.length do fail "expected other names"
  let b ← skips (← body)
  unless (← peek) == .eof do fail "expected the end"
  return ⟨name, ps, none, b⟩

/-- The static methods of a class whose inside is `deep` spaces in, each on its own. -/
partial def methods (deep : Nat) : List String → List String
  | [] => []
  | l :: ls =>
    let sp := "".pushn ' ' deep
    if (l.startsWith (sp ++ "public static ") || l.startsWith (sp ++ "private static ")) && l.endsWith "{" && (l.splitOn "(").length > 1 && (l.splitOn " class ").length == 1 then
      let more := ls.takeWhile (· != sp ++ "}")
      "\n".intercalate (l :: more ++ [sp ++ "}"]) :: methods deep (ls.drop (more.length + 1))
    else methods deep ls
/-- The lines of the class that starts with `first`, up to its end. -/
def linesOf (first : String) (text : String) : List String :=
  ((text.splitOn "\n").dropWhile (!·.startsWith first)).drop 1 |>.takeWhile (· != "  }")
/-- The static methods of Rt.java that can be read, `Array`'s by its name, and why others can't. -/
def functions (text : String) : List Func × List String :=
  let read (pre : String) (t : String) : Except String Func := do
    let toks ← words lang #[] true true 0 (← Read.uncomment [] t.toList)
    let f ← func.run' { toks, deep := 1 }
    return { f with name := pre ++ f.name }
  ((methods 2 (text.splitOn "\n")).map (("", ·)) ++ (methods 4 (linesOf "  public static final class Array<A>" text)).map (("Array.", ·))).foldr (fun (pre, t) (fs, no) => match read pre t with
    | .ok f => (f :: fs, no) | .error e => (fs, s!"{pre}{(t.splitOn "\n").headD ""}: {e}" :: no)) ([], [])
/-- A class that keeps what it is made with and gives it, as a record does, by its name in generated code. -/
def recordLike (text name : String) : Except String Dyn.Cls := do
  let ls := linesOf s!"  public static final class {name}<" text
  let new := ls.dropWhile (!·.startsWith s!"    public {name}(")
  let some l := new.head? | throw s!"no class {name}"
  let ps := ((((l.splitOn "(").getD 1 "").splitOn ")").headD "").splitOn ", " |>.filterMap fun p => match p.splitOn " " with | [_, x] => some x | _ => none
  unless (new.drop 1).takeWhile (· != "    }") == ps.map (fun p => s!"      this.{p} = {p};") do throw s!"{name} makes something of what it is given"
  for p in ps do
    unless (ls.zip (ls.drop 1)).any fun (a, b) => a.startsWith "    public " && a.endsWith s!" {p}() \{" && b == s!"      return {p};" do throw s!"{name} doesn't give its {p}"
  return { name := "Rt." ++ name, params := ps, inits := ps.map fun p => (p, .id p) }
/-- A record, by its name in generated code. Where it has something inside, that isn't what makes one. -/
def classIn (text name : String) : Except String Dyn.Cls := do
  let some l := (text.splitOn "\n").find? (·.startsWith s!"  public record {name}<") | throw s!"no record {name}"
  unless l.endsWith "{}" || !(linesOf s!"  public record {name}<" text).any (fun l => l.startsWith s!"    public {name}(" || l.startsWith s!"    public {name} \{" || l.startsWith s!"    public A ") do throw s!"{name} makes something of what it is given"
  -- (a comma inside a type leaves a part of it, without a space)
  let ps := ((((l.splitOn "(").getD 1 "").splitOn ")").headD "").splitOn ", " |>.filterMap fun p => match p.splitOn " " with | [_, x] => some x | _ => none
  return { name := "Rt." ++ name, params := ps, inits := ps.map fun p => (p, .id p) }

/-! ## As a term -/

deriving instance ToExpr for Dyn.Cls

elab "java_rt_classes" : term => do
  match ["List", "Pair", "Some", "Map", "Set"].mapM (fun n => if n == "Map" then recordLike rtText n else classIn rtText n) with | .ok cs => return toExpr cs | .error e => throwError "Rt.java: {e}"
elab "java_rt_functions" : term => do
  -- what is taken for granted of `Array` and `TWO_64`
  for t in ["    private Array(Object[] xs) {\n      this.xs = xs;\n    }\n", "    public A get(int i) {\n      return (A) xs[i];\n    }\n", "    public int size() {\n      return xs.length;\n    }\n",
    "  private static final BigInteger TWO_64 = BigInteger.ONE.shiftLeft(64);\n"] do
    unless (rtText.splitOn t).length == 2 do throwError "Rt.java doesn't have what is taken for granted of it:\n{t}"
  return toExpr (functions rtText).1
/-- `java_rt_function "f"`: the method `f` of Rt.java, written out. -/
elab "java_rt_function " n:str : term => do
  let some f := (functions rtText).1.find? (·.name == n.getString) | throwError "Rt.java has no method {n.getString} that can be read: {(functions rtText).2}"
  return toExpr f

/-- The static methods of Rt.java. -/
def rt : List Func := java_rt_functions
/-- Its records. -/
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
