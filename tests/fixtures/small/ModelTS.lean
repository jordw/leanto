import Leanto.Backend.TypeScript.Runtime
import tests.fixtures.small.Cover
/-!
# The model of TypeScript, against TypeScript

Functions made at random, that call rt.ts, with what the model says that a call of each gives. `lean --run ModelTS.lean [<n> [<seed>]]`
writes them as a module that fails, when it is run beside rt.ts, if one gives anything else.
-/
open Leanto.Backend.TypeScript
open Leanto.Backend.Check.Read (X S Fun mapS)

cover_model "../../../Leanto/Backend/TypeScript/Model.lean" as CoveredTS broken dots X.keeps 1, X.isNew 1, Fun.ok 1, Val.type 0

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

/-- `arr`: of numbers; `obj`: `{ a: bigint, s: string }`; `list`: rt.ts's, of numbers. -/
inductive T where | big | num | bool | str | arr | obj | list deriving BEq, Inhabited
def types : List T := [.big, .num, .bool, .str, .arr, .obj]
def bigs : List Nat := [0, 1, 2, 3, 7, 10, 255, 2 ^ 32 - 1, 2 ^ 53, 2 ^ 64 - 1, 2 ^ 70]
def nums : List Nat := [0, 1, 2, 3, 7, 10, 97, 255, 0xd83d, 0x1f600, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 53 - 1]
def strs : List String := ["", "a", "b", "ab", "é", "😀", "a😀", "\ufffd", "\ue000"]
def units (s : String) : Val := .str (Correctness.Runtime.TSString.enc s.toList)
partial def value : T → G Val
  | .big => return .big (← pick (bigs.map Int.ofNat ++ bigs.map (- Int.ofNat ·)))
  | .num => return .num (← pick (nums.map Int.ofNat ++ nums.map (- Int.ofNat ·)))
  | .bool => return .bool ((← upto 2) == 0)
  | .str => return units (← pick strs)
  | .arr => return .arr (← few 4 (value .num))
  | .obj => return .obj [("a", ← value .big), ("s", ← value .str)]
  | .list => return .null

def rtc (f : String) (es : List X) : X := .call (.mem (.id "rt") f) es
partial def expr (vars : List (String × T)) (d : Nat) (t : T) : G X := do
  let e := expr vars (d - 1)
  let here := (vars.filter (·.2 == t)).map (X.id ·.1)
  let small : G X := return .int (← upto 4)
  -- a name that may be of another type, or of nothing here
  if (← upto 200) == 0 then return .id s!"x{← upto 10}"
  if d == 0 || (← upto 6) == 0 then
    if (← upto 3) != 0 && !here.isEmpty then return ← pick here
    match t with
    | .big => return .int (← pick bigs) "n"
    | .num => let n ← pick nums; return if (← upto 4) == 0 then .chr n else .int n
    | .bool => return X.bool ((← upto 2) == 0)
    | .str => return .str (← pick strs)
    | .arr => return .arr (← few 3 small)
    | .obj => return .obj "" [("a", .int 1 "n"), ("s", .str "s")]
    | .list => return .sym "null"
  if (← upto 6) == 0 then return .cond (← e .bool) (← e t) (← e t)
  match t with
  | .big => match ← upto 14 with
    | 0 => return .un "-" (← e t)
    | 1 => return .bin (← pick ["/", "%"]) (← e t) (← e t)
    | 2 | 3 | 4 => return rtc (← pick ["natSub", "natDiv", "natMod", "intDiv", "intMod", "uAdd64", "uSub64", "uMul64", "uXor64", "uShr64"]) [← e t, ← e t]
    | 5 => return rtc (← pick ["intToNat", "uOfNat64"]) [← e t]
    | 6 => return .bin (← pick ["^", "&"]) (← e t) (← e t)
    | 7 => return .call (.id "BigInt") [← e .num]
    | 8 => return .call (.mem (.id "BigInt") "asUintN") [.int (← pick [0, 8, 32, 64]), ← e t]
    | 9 => return .mem (← e .obj) "a"
    | _ => return .bin (← pick ["+", "-", "*"]) (← e t) (← e t)
  | .num => match ← upto 12 with
    | 0 => return .mem (← e (← pick [T.str, .arr])) "length"
    | 1 => return .idx (← e .arr) (← small)
    | 2 => return .call (.mem (← e .str) "codePointAt") [← small]
    | 3 => return .call (.id "Number") [← e .big]
    | 4 | 5 => return .bin (← pick ["^", "&", ">>>"]) (← e t) (← e t)
    | 6 => return .call (.mem (.id "Math") "imul") [← e t, ← e t]
    | 7 => return rtc s!"{← pick ["uAdd", "uSub", "uMul", "uXor", "uShr"]}{← pick [8, 16, 32]}" [← e t, ← e t]
    | 8 => return rtc (← pick ["charOfNat", "uOfNat8", "uOfNat16", "uOfNat32"]) [← e .big]
    | _ => return .bin (← pick ["+", "-", "*"]) (← e t) (← e t)
  | .bool => match ← upto 8 with
    | 0 => return .un "!" (← e t)
    | 1 | 2 => return .bin (← pick ["&&", "||", "===", "!=="]) (← e t) (← e t)
    | 3 => return rtc "strLt" [← e .str, ← e .str]
    | 4 => return .bin (← pick ["===", "!=="]) (← e (← pick types)) (.sym "null")
    | 5 => return .bin "===" (.un "typeof" (← e (← pick (.list :: types)))) (.str (← pick ["bigint", "number", "string", "object"]))
    | _ => do let s ← pick [T.big, .num, .num, .str]; return .bin (← pick (if s == .str then ["===", "!=="] else ["<", "<=", ">", ">=", "===", "!=="])) (← e s) (← e s)
  | .str => match ← upto 7 with
    | 4 => return .idx (.call (.mem (.id "Array") "from") [← e t]) (← small)
    | 0 => return .call (.mem (← e .big) "toString") []
    | 1 => return .call (.mem (.id "String") "fromCodePoint") [← e .num]
    | 2 => return rtc "strOfChars" [rtc "strChars" [← e t]]
    | 3 => return .mem (← e .obj) "s"
    | _ => return .bin "+" (← e t) (← e t)
  | .arr => match ← upto 6 with
    | 0 => return .call (.mem (← e t) "slice") (← pick [[], [← small, ← small], [.int 1, .call (.id "Number") [← e .big]]])
    | 1 => return rtc "arrSet" [← e t, .int (← upto 4) "n", ← e .num]
    | 2 => return rtc "arrOfList" [← e .list]
    | _ => return .arr (← few 4 do if (← upto 3) == 0 then return .dots (← e t) else e .num)
  | .obj => match ← upto 3 with
    | 0 => return .obj "" [("", .dots (← e t)), ("a", ← e .big)]
    | 1 => return .obj "" [("", .dots (← e t)), ("s", ← e .str), ("", .dots (← e t))]
    | _ => return .obj "" [("a", ← e .big), ("s", ← e .str)]
  | .list => match ← upto 3 with
    | 0 => return rtc "listRevAppend" [← e t, ← e t]
    | 1 => return rtc "arrToList" [← e .arr]
    | _ => return .obj "" [("head", ← e .num), ("tail", ← e t)]

/-- Statements that may return a `t`. Names are declared again, and constants assigned. `inside`: a loop. -/
partial def stmts (vars : List (String × T)) (d : Nat) (t : T) (inside : Bool := false) : G (List S) := do
  let more (vars) (inside := inside) := stmts vars (d - 1) t inside
  if d == 0 then
    match ← upto 4 with
    | 0 => return []
    | 1 => if inside then return [← pick [S.cont, .brk]]
    | _ => pure ()
    return [.ret (← expr vars 2 t)]
  match ← upto 12 with
  | 0 | 1 | 2 => do
    let s ← pick types; let x := s!"x{← upto 10}"
    return .decl x (if (← upto 2) == 0 then "const" else "let") (some (← expr vars 2 s)) :: (← more ((x, s) :: vars.filter (·.1 != x)))
  | 3 | 4 => do
    let vs := if (← upto 10) == 0 then vars else vars.filter (!·.1.startsWith "x")
    let (x, s) ← pick vs
    return .set x (← expr vars 2 s) :: (← more vars)
  | 5 =>
    -- the cases always leave, or end with `break`
    let case (n : String) : G (List X × Option String × List S) := do return ([.str n], none, (← more vars) ++ [.brk])
    return .switch (← expr vars 2 .str) [← case "a", ← case "", ([.str "b", .str "ab"], none, [.ret (← expr vars 2 t)])] (some (← more vars)) :: (← more vars)
  | 6 =>
    if inside then return ← more vars
    let turn := S.set "c" (.bin "+" (.id "c") (.int 1))
    let loop ← if (← upto 2) == 0 then pure (S.whileS (.bin "<" (.id "c") (.int 5)) (turn :: (← more vars true)))
      else pure (S.loop (turn :: .ifS (.bin ">" (.id "c") (.int 5)) [.brk] [] :: (← more vars true)))
    return .set "c" (.int 0) :: loop :: (← more vars)
  | 7 =>
    let x := s!"x{← upto 10}"
    let vs := (x, T.arr) :: vars.filter (·.1 != x)
    let push : G S := return pushS x (← expr vars 2 .num)
    let rest ← if t == .arr then pure [S.ret (.id x)] else more vs
    return .decl x "const" (some (.arr [.int 5])) :: (← push) :: (← push) :: .setAt x (.int (← upto 4)) (← expr vars 2 .num) ::
      rest
  | 8 => return .block (← more vars) :: (← more vars)
  | _ =>
    let other ← if (← upto 2) == 0 then pure [] else more vars
    return .ifS (← expr vars 2 .bool) (← more vars) other :: (← more vars)

def params : List (String × T) := [("a", .big), ("b", .big), ("c", .num), ("d", .bool), ("s", .str), ("xs", .arr), ("o", .obj)]
/-- What JavaScript has for a value; of a number that is too large, nothing is said. -/
partial def js : Val → Option String
  | .big i => some s!"{i}n" | .num i => some s!"{i}" | .bool b => some s!"{b}" | .null => some "null" | .undef => some "undefined"
  | .far | .fn _ => none
  | .str u => some s!"String.fromCharCode({", ".intercalate (u.map toString)})"
  | .arr xs => return s!"[{", ".intercalate (← xs.mapM js)}]"
  | .obj fs => return s!"\{ {", ".intercalate (← fs.mapM fun (f, v) => return s!"{f}: {← js v}")} }"

/-- `made`: a function of its text. One that TypeScript refuses throws when it is called, as one that fails does. -/
def start := r#"import * as rt from "./rt.ts";
let wrong = 0;
const made = (text) => { try { return new Function("rt", `"use strict"; return ${text}`)(rt); } catch (e) { return () => { throw e; }; } };
const same = (v, w) => typeof v !== "object" || v === null || w === null || typeof w !== "object" ? Object.is(v, w)
  : Array.isArray(v) === Array.isArray(w) && Object.keys(v).length === Object.keys(w).length && Object.keys(v).every((k, i) => k === Object.keys(w)[i] && same(v[k], w[k]));
const show = (v) => v instanceof Error ? String(v) : JSON.stringify(v, (_, x) => typeof x === "bigint" ? `${x}n` : x);
const is = (f, args, w) => {
  const given = show(args);
  let v; try { v = f(...args); } catch (e) { v = e; }
  if (!same(v, w)) { if (wrong++ < 5) console.error(`${f}\nof ${given}: ${show(v)}, and the model gives ${show(w)}`); }
  else if (show(args) !== given) { wrong++; console.error(`${f}\nchanged ${given}`); }
};
const isnt = (fault, calls) => {
  const is = ([w, f]) => { try { return same(f(), w); } catch { return false; } };
  if (calls.every(is)) { wrong++; console.error(`the model can have this wrong, and no program shows it: ${fault}`); }
};
const host = (n: bigint) => n * n + 1n;"#

/-- The function of the host: `host` in `start`. -/
def host : Nat → List Val → Option Val | 0, [.big n] => some (.big (n * n + 1)) | _, _ => none
/-! Trees, shortly -/

def v (x : String) : X := .id x
def n (k : Nat) : X := .int k
def big (k : Nat) : X := .int k "n"
def bin (o : String) (a b : X) : X := .bin o a b
/-- A call of `f`, or of `m.f`. -/
def call_ (f : String) (es : List X) : X := .call (match f.splitOn "." with | [m, f] => .mem (.id m) f | _ => .id f) es
def meth (e : X) (f : String) (es : List X) : X := .call (.mem e f) es
def const_ (x : String) (e : X) : S := .decl x "const" (some e)
def let_ (x : String) (e : X) : S := .decl x "let" (some e)
def switch_ (e : X) (cs : List (List String × List S)) (d : List S) : S := .switch e (cs.map fun (ls, b) => (ls.map .str, none, b)) (some d)
def one (f : String) (x : String) (e : X) : Fun := ⟨f, [(x, "")], [.ret e]⟩
/-- A function as JavaScript, without types. -/
def written (f : Fun) : String := s!"function {f.name}({", ".intercalate f.args}) \{\n{"\n".intercalate (f.body.flatMap S.lines)}\n}"

/-- A function that the chosen ones call: as one of this file, and as one of another (`other`). -/
def twice : Fun := one "twice" "a" (bin "+" (v "a") (v "a"))
/-- One that gives back the array that it is given, which another file (`other`) calls `slice`. -/
def same_ : Fun := one "self" "a" (v "a")
def slice_ : Fun := { same_ with name := "slice" }
/-- One that `rt.asked` asks. -/
def fewer : Fun := one "few" "a" (bin "<" (v "a") (n 1000))

section
/-! The parameters of the chosen ones. -/
def a : X := v "a"
def b : X := v "b"
def c : X := v "c"
def d : X := v "d"
def s : X := v "s"
def xs : X := v "xs"
def o : X := v "o"
def h : X := v "h"
/-- The bodies of functions that take the branches of the model that the random ones don't. -/
def chosen : List (List S) := [
  [.ret (call_ "h" [a])],
  [.ret (.un "typeof" h)],
  [.decl "x" "let" none, const_ "t" (.un "typeof" (v "x")), .set "x" a, .ret (v "t")],
  [.ret (bin "!==" (call_ "Number.isInteger" [c]) (call_ "Number.isInteger" [s]))],
  [.ret (bin "!==" (call_ "Array.isArray" [xs]) (call_ "Array.isArray" [a]))],
  [const_ "ys" (.cast "number[]" (.arr [c])), pushS "ys" (n 1), .ret (v "ys")],
  [const_ "ys" (.arr [c]), pushS "ys" (n 2), .decl "x" "let" none, .set "x" (.mem (v "ys") "length"), .setAt "ys" (n 0) (v "x"), .ret (v "ys")],
  [.ret (bin "-" (call_ "twice" [b]) a)],
  [.ret (bin "-" (call_ "other.twice" [b]) a)],
  [.ret (.idx xs (n 0))],
  [.ret (meth xs "slice" [n 1, call_ "Number" [big 1180591620717411303424]])],
  [const_ "ys" (meth (.arr [c, n 1]) "slice" [n 0, n 2]), pushS "ys" (n 2), .ret (v "ys")],
  [.ret (call_ "rt.made" [o, .arr [.str "", .str "O"]])],
  [.ret (call_ "rt.asked" [.str "N", c, v "few"])],
  -- (and some that would show what is wrong with a model: `blind`)
  [.ret (.arr [.cond (bin "<" c c) (n 1) (n 0), .cond (bin "<=" c c) (n 1) (n 0), .cond (bin ">" c c) (n 1) (n 0), .cond (bin ">=" c c) (n 1) (n 0)])],
  [.ret (.arr [.cond (bin "<" a a) (n 1) (n 0), .cond (bin "<=" a a) (n 1) (n 0), .cond (bin ">" a a) (n 1) (n 0), .cond (bin ">=" a a) (n 1) (n 0)])],
  [.ret (call_ "Number" [.un "-" (big 9007199254740991)])],
  [.ret (call_ "BigInt.asIntN" [n 8, big 200])],
  [.ret (call_ "Math.max" [n 2, n 3])],
  [.ret (call_ "Number.isNaN" [n 2])],
  [.ret (call_ "Array.of" [.str "ab"])],
  [.ret (call_ "String.fromCodePoint" [n 1114111])],
  [.ret (call_ "String.fromCodePoint" [n 1114112])],
  [.ret (.obj "" [("z", c), ("", .dots o)])],
  [let_ "x" (n 1), switch_ (.str "a") [(["a"], [.set "x" (n 2)])] [.ret c], .ret (v "x")],
  -- a name that isn't to be assigned
  [const_ "x" c, .block [.set "x" (n 2)], .ret (v "x")],
  [let_ "y" (n 1), const_ "x" c, .set "y" (n 2), .set "x" (n 3), .ret (v "x")],
  [const_ "x" c, .ifS (.sym "true") [.set "x" (n 2)] [], .ret (v "x")],
  [const_ "x" c, .ifS (.sym "false") [.ret c] [.set "x" (n 2)], .ret (v "x")],
  [const_ "x" c, switch_ (.str "a") [(["a"], [.set "x" (n 2), .brk])] [.ret c], .ret (v "x")],
  [const_ "x" c, switch_ (.str "b") [(["a"], [.ret c])] [.set "x" (n 2)], .ret (v "x")],
  [const_ "x" c, switch_ (.str "b") [(["a"], [.ret c]), (["b"], [.set "x" (n 2), .brk])] [.ret c], .ret (v "x")],
  [.set "other" c, .ret c],
  -- an array that is changed, and has another name
  [const_ "ys" (.arr [c]), const_ "zs" (v "ys"), .ifS (.sym "false") [.ret (v "ys")] [pushS "ys" (n 1)], .ret (v "zs")],
  [const_ "ys" (.arr [c]), const_ "zs" (v "ys"), switch_ (.str "b") [(["a"], [.ret (v "ys")])] [pushS "ys" (n 1)], .ret (v "zs")],
  [const_ "ys" (.arr [c]), const_ "zs" (.cond (.sym "true") (v "ys") (.arr [n 2])), pushS "ys" (n 1), .ret (v "zs")],
  [const_ "ys" (.arr [c]), const_ "zs" (call_ "self" [v "ys"]), pushS "ys" (n 1), .ret (v "zs")],
  [const_ "zs" (.arr [c]), const_ "ys" (call_ "other.slice" [v "zs"]), pushS "ys" (n 1), .ret (v "zs")],
  [const_ "zs" (.arr [c]), const_ "ys" (v "zs"), pushS "ys" (n 1), .ret (v "zs")],
  [let_ "zs" (.arr [n 1]), const_ "ys" (.arr [c]), .set "zs" (v "ys"), pushS "ys" (n 2), .ret (v "zs")],
  [const_ "zs" (.arr [n 1]), const_ "ys" (.arr [c]), .setAt "zs" (n 0) (v "ys"), pushS "ys" (n 2), .ret (v "zs")],
  [let_ "zs" (.arr [n 1]), const_ "ys" (.arr [c]), .ifS (.sym "true") [.set "zs" (v "ys")] [], pushS "ys" (n 2), .ret (v "zs")],
  [let_ "zs" (.arr [n 1]), const_ "ys" (.arr [c]), let_ "k" (n 0), .whileS (bin "<" (v "k") (n 1)) [.set "zs" (v "ys"), .set "k" (bin "+" (v "k") (n 1))], pushS "ys" (n 2), .ret (v "zs")],
  [.ret (bin ">" (bin "+" (n 9007199254740991) (n 2)) (bin "+" (n 9007199254740991) (n 1)))],
  [.ret (bin ">" (call_ "Number" [big 9007199254740993]) (call_ "Number" [big 9007199254740992]))],
  [.ret (meth (.arr [c, n 2]) "slice" [n 0, call_ "Number" [.un "-" (big 1180591620717411303424)]])],
  [.ret (meth (.arr [c, n 2, n 3, n 4, n 5]) "slice" [n 1, n 2])],
  [.ret (bin "*" (n 0) c)]]
/-- More of these, which no file could have: `made` says so when one is called. -/
def unloaded : List (List S) := [
  [.ifS (.sym "false") [.brk] [], .ret c],
  [.ifS (.sym "false") [.cont] [], .ret c],
  [switch_ s [(["q"], [.block [.cont]])] [.ret c]],
  [switch_ s [(["q"], [.ret (n 1)])] [.ifS (.sym "false") [.cont] [], .ret c]],
  [switch_ s [(["q"], [.ret (n 1)])] [.brk], .ret c],
  -- an array that is changed, and has another name
  [const_ "ys" (.arr [c]), const_ "zs" (.idx (.arr [v "ys"]) (n 0)), pushS "ys" (n 1), .ret (v "zs")],
  [const_ "ys" (.arr [c]), const_ "held" (.obj "" [("p", v "ys"), ("q", n 1)]), pushS "ys" (n 1), .ret (.mem (v "held") "p")],
  [const_ "ys" (.arr [c]), let_ "zs" (.arr [n 1]), switch_ (.str "r") [(["r"], [.set "zs" (v "ys"), .brk])] [.brk], pushS "ys" (n 1), .ret (v "zs")],
  [const_ "ys" (.arr [c]), let_ "zs" (.arr [n 1]), switch_ (.str "r") [(["q"], [.brk]), (["r"], [.set "zs" (v "ys"), .brk])] [.brk], pushS "ys" (n 1), .ret (v "zs")],
  [const_ "ys" (.arr [c]), let_ "zs" (.arr [n 1]), switch_ (.str "r") [(["q"], [.brk])] [.set "zs" (v "ys"), .brk], pushS "ys" (n 1), .ret (v "zs")],
  [const_ "ys" (.arr [c]), const_ "zs" (v "ys"), switch_ (.str "r") [(["q"], [.brk]), (["r"], [pushS "ys" (n 1), .brk])] [.brk], .ret (v "zs")]]
end
/-- The faults that no program can show, and why. -/
def blind : List (String × String) := [
  ("maxLen: …", "an array of over 2 ^ 32 - 1 elements"),
  ("length: …", "an array of over 2 ^ 32 - 1 elements"),
  ("method: xs.length ≤ maxLen, <", "an array of over 2 ^ 32 - 1 elements"),
  ("element: xs.length ≤ maxLen, <", "an array of over 2 ^ 32 - 1 elements"),
  ("element: xs.length ≤ maxLen, turned around (2)", "nothing is said either way"),
  ("element: xs.length ≤ maxLen, < (2)", "nothing is said either way"),
  ("global: 0 < i, ≤", "a number that isn't exact is far from 0"),
  ("global: 0, 1", "a number that isn't exact is far from 0"),
  ("bound: min i.toNat n, arguments 1 and 2 changed for each other", "it is the same question"),
  ("bound: some (min i.toNat n), its argument alone", "Lean writes the `some` itself"),
  ("label: some (TSString.enc n.toList), its argument alone", "Lean writes the `some` itself"),
  ("isLabel: some u, its argument alone", "Lean writes the `some` itself"),
  ("distinct: !xs.contains x && distinct xs, ||", "no function here has two parameters of one name"),
  ("changes: changesS s ++ changes ss, turned around", "what is asked is whether a name is among them"),
  ("changesS: changes a ++ changes b, turned around", "what is asked is whether a name is among them"),
  ("changesS: changesC cs ++ changes d, turned around", "what is asked is whether a name is among them"),
  ("changesC: changes b ++ changesC cs, turned around", "what is asked is whether a name is among them"),
  ("Fun.ok: placed false false g.body, arguments 1 and 2 changed for each other", "it is the same question"),
  ("safe: 9007199254740991, 9007199254740992", "2 ^ 53 is exact too"),
  ("safe: 9007199254740991, 9007199254740992 (2)", "2 ^ 53 is exact too"),
  ("Soon: m + n, -", "it is of the proofs, and never runs")]
/-- The branches of the model that nothing here can take, and why. -/
def never : List (String × String) :=
  let long := "an array or a string of over 2 ^ 32 - 1 elements"
  let refused := "a function that has this is refused, so that the model says nothing of it"
  [("length: .long", long), ("method: .long", long), ("element: .long", long), ("element: .long (2)", long),
    ("X.isNew: false", refused), ("callee: .bad", refused), ("callee: .bad (2)", refused), ("callee: .bad (3)", refused)]

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD Small.Cover.programs
  let mut g := mkStdGen ((args[1]?.bind String.toNat?).getD 1)
  let mut known := 0
  let mut trials : Array (Small.Cover.Call String) := #[]
  let said (r : Res Val) : Option String := match r with | .ok v => js v | _ => none
  let mut taken : Std.HashSet Nat := {}
  IO.println start
  for i in List.range n do
    let make : G (Fun × List (List Val)) := do
      let t ← pick types
      let b ← stmts params 3 t
      return (⟨s!"f{i}", params.map (·.1, ""), b⟩, ← (List.range 4).mapM fun _ => params.mapM (value ·.2))
    let ((f, argss), g') := make.run g
    g := g'
    IO.println s!"const {f.name} = made({(Lean.Json.str (written f)).compress});"
    for vs in argss do
      if let some us := vs.mapM js then
        trials := trials.push ⟨f.name, s!"{f.name}({", ".intercalate us})", said (call 200 ⟨[f], rt, fun _ _ => none, []⟩ f.name vs),
          fun _ => said (Leanto.Backend.CoveredTS.call 200 ⟨[f], rt, fun _ _ => none, []⟩ f.name vs)⟩
      if let .ok v := call 200 ⟨[f], rt, fun _ _ => none, []⟩ f.name vs then
        if let (some w, some us) := (js v, vs.mapM js) then
          let (again, hits) ← Small.Cover.taking fun _ => Leanto.Backend.CoveredTS.call 200 ⟨[f], rt, fun _ _ => none, []⟩ f.name vs
          unless (match again with | .ok v => js v | _ => none) == some w do IO.eprintln s!"{f.name}: the model with its branches noted gives something else"; return 1
          taken := taken.insertMany hits
          known := known + 1
          IO.println s!"is({f.name}, [{", ".intercalate us}], {w});"
  for f in [twice, fewer, same_] do IO.println (written f)
  IO.println "const other = { twice, slice: self };"
  for (body, i) in (chosen ++ unloaded).zipIdx do
    let f : Fun := ⟨s!"c{i}", ["a", "b", "c", "d", "s", "xs", "o", "h"].map (·, ""), body⟩
    IO.println (if i < chosen.length then written f else s!"const {f.name} = made({(Lean.Json.str (written f)).compress});")
    let (argss, g') := ((List.range 12).mapM fun _ => params.mapM (value ·.2) : G (List (List Val))).run g
    g := g'
    let M : Module := ⟨[f, twice, fewer, same_], rt, host, [("other", .mk [twice, slice_] ["twice", "slice"] [])]⟩
    for vs in argss do
      if let some us := vs.mapM js then
        trials := trials.push ⟨f.name, s!"{f.name}({", ".intercalate us}, host)", said (call 200 M f.name (vs ++ [.fn 0])), fun _ => said (Leanto.Backend.CoveredTS.call 200 M f.name (vs ++ [.fn 0]))⟩
      if let .ok v := call 200 M f.name (vs ++ [.fn 0]) then
        if let (some w, some us) := (js v, vs.mapM js) then
          let (again, hits) ← Small.Cover.taking fun _ => Leanto.Backend.CoveredTS.call 200 M f.name (vs ++ [.fn 0])
          unless (match again with | .ok v => js v | _ => none) == some w do IO.eprintln s!"{f.name}: the model with its branches noted gives something else"; return 1
          taken := taken.insertMany hits
          known := known + 1
          IO.println s!"is({f.name}, [{", ".intercalate us}, host], {w});"
  -- (fewer programs, or others, may miss a branch that is rare)
  let rules := Leanto.Backend.CoveredTS.rules
  let mut told := ""
  if args.isEmpty then
    let wrong := Small.Cover.wrong "Leanto/Backend/TypeScript/Model.lean" rules taken never
    for w in wrong do IO.eprintln w
    unless wrong.isEmpty do return 1
    let some (what, more) ← Small.Cover.judge [("Leanto/Backend/TypeScript/Model.lean", Leanto.Backend.CoveredTS.faults, blind)] trials | return 1
    told := s!"; {what}"
    for (fault, cs) in more do IO.println s!"isnt({(Lean.Json.str fault).compress}, [{", ".intercalate (cs.map fun (v, text) => s!"[{v}, () => {text}]")}]);"
  -- a model that says nothing is not one that agrees
  if known < n then IO.eprintln s!"the model gives only {known} of {4 * n}"; return 1
  IO.println s!"if (wrong) process.exit(1);\nconsole.log(\"the model gives what TypeScript gives: {known} calls of {n + chosen.length} functions, on all but {never.length} of its {rules.length} branches{told}\");"
  return 0
