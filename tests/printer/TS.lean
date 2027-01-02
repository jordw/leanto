import Leanto.Backend.TypeScript.RtTree
import tests.fixtures.small.JsonTS
import tests.printer.Common
import tests.printer.TSFaulty
/-!
# TypeScript's printer against TypeScript's parser

`lean --run TS.lean <part> [<seed> <count>]` writes what ts/check.mts reads: for each tree, what the printer writes (a function's body, or a
whole file) and the tree's JSON. Nothing here reads text: leanto's reader has no part in it.

Parts: `pairs` (every constructor in every operand position of every other), `types` (comparisons that could be types), `files` (types,
declarations and what is around them, and rt.ts), `lexical` and `numbers` (which are also run), `random`, and `faults` (the printer with one
fault at a time, each of which has to be found).

What a line expects: `same`, that the parser finds the tree; `file`, nothing, since `TsFile.odd` refuses the file, for a reason that the tree
may be refused for; `refused`, that it does refuse, of what the printer has no text for; `known`, that the text is still one of the faults in
`knownText`, and fails.
-/
open Lean Leanto.Backend.TypeScript Small.JsonTS PrinterTest
open Leanto.Backend.Check.Read (X S Fun mapS)

namespace PrinterTest.TS

/-! ## What the printer has no text for -/

def b : X := .id "b"
def c : X := .id "c"
def d : X := .id "d"

/-- Constructors of the tree that TypeScript's printer has no text for, each with one of it. It writes `?`. -/
def noText : List (String × X) :=
  [("slice", .slice b c d), ("tup", .tup [b, c]), ("kw", .kw "f" b), ("new", .new "C" [b]), ("isA", .isA b ["C"] (some "y")),
   ("isNull", .isNull b), ("cls", .cls "C")]
/-- Values of a field of the tree that TypeScript hasn't: a number's other suffixes, and unary `*` and `&`. -/
def notTS : List (String × X) := [("suffix u64", .int 5 "u64"), ("suffix L", .int 5 "L"), ("un *", .un "*" b), ("un &", .un "&" b)]
def noTextS : List (String × S) := [("setF", .setF "y" "f" b)]

/-! ## What the printer writes wrongly

Each is a tree whose text is not that tree, and that gen doesn't refuse. When one is put right, its lines pass and the test says so: take it
out. -/

def knownText : List (String × String) :=
  [("shorthand-word", "`{ true }` is no TypeScript: a field named `true`, `false` or `null` with that value is written without it"),
   ("inexact-number", "a number above 2^53 without a suffix is written, and TypeScript holds another one"),
   ("shift-types", "`a < (b < (c >> (d)))` does not parse: a `>>` before a parenthesis closes two lists of types (only rt.ts has `>>`)"),
   ("union-function", "a function type in a union of several lines gets no parentheses, and does not parse"),
   ("alias-as", "`export type as = …` does not parse: a type named `as` is not refused")]

def partsOf : X → List X
  | .un _ a | .mem a _ | .dots a | .kw _ a | .isA a _ _ | .cast _ a | .isNull a => [a]
  | .bin _ a b | .idx a b => [a, b]
  | .cond a b c | .slice a b c => [a, b, c]
  | .call f es => f :: es
  | .tup es | .arr es | .new _ es => es
  | .obj _ fs => fs.map (·.2)
  | _ => []
partial def anyX (p : X → Bool) (e : X) : Bool := p e || (partsOf e).any (anyX p)

/-- Which of `knownText` an expression is written wrongly by, at its top, if by any. -/
def wrongHere : X → Option String
  | .bin "<" _ (.bin "<" _ (.bin ">>" _ r)) => if X.endsTypes r then some "shift-types" else none
  | .bin "<" _ (.bin "<" _ (.bin "<" _ (.bin ">>>" _ r))) => if X.endsTypes r then some "shift-types" else none
  | .int n "" => if 2 ^ 53 < n then some "inexact-number" else none
  | .obj _ fs => if fs.any (fun (f, e) => ["true", "false", "null"].contains f && e == .sym f) then some "shorthand-word" else none
  | _ => none
partial def knownX (e : X) : Option String := wrongHere e <|> (partsOf e).findSome? knownX

partial def exprs : S → List X
  | .decl _ _ e => e.toList
  | .set _ e | .setF _ _ e | .ret e | .run e => [e]
  | .setAt _ i e => [i, e]
  | .block b | .loop b => b.flatMap exprs
  | .ifS q a b => q :: (a ++ b).flatMap exprs
  | .whileS q b => q :: b.flatMap exprs
  | .switch k cs d => k :: (cs.flatMap fun (ls, _, b) => ls ++ b.flatMap exprs) ++ (d.getD []).flatMap exprs
  | .cont | .brk => []
partial def knownS (s : S) : Option String := (exprs s).findSome? knownX

/-! ## What gen refuses -/

/-- The types that the trees' casts name: a file says which its expressions name, and they are written as their texts. -/
def castTypes : List TsTy :=
  let n := TsTy.simple
  let abc := TsTy.name ["A"] [.name ["B"] [n "C"]]
  [n "T", .name ["rt", "Chars"] [], .arr (n "T"), abc, .name ["A"] [.name ["B"] [.name ["C"] [n "D"]]], .arr (.union [n "A", n "null"]),
   .obj [("tag", .lit "x")], .tup [n "A", n "B"], .union [n "A", .name ["B"] [n "C"]]]
def types' : List String := "const" :: castTypes.map TsTy.text

def inFile (body : List S) : TsFile :=
  { items := [.func [] false [] ⟨"f", [("x", "")], body⟩ [.simple "T"] (.simple "T")], casts := castTypes }
/-- Why gen refuses a file with this function. -/
def refusals (body : List S) : List String := (inFile body).odd

def comparison : String := "a comparison that TypeScript takes for types"
/-- What a function's body, made of what the printer has text for, may be refused for. -/
def mayRefuse : List String := [comparison, "a value that nothing keeps", "const", "a case", "__proto__"]

/-! ## Trees and their lines -/

structure Case where
  id : String
  body : List S
  /-- the printer has no text for it: gen has to refuse it -/
  refused : Bool := false
  /-- the value that running it has to give, and the arguments -/
  run : Option (Json × List Json) := none

def written (body : List S) : String := s!"function f(x) \{\n{"\n".intercalate (body.flatMap S.lines)}\n}"
def faulty (F : String) (body : List S) : String := s!"function f(x) \{\n{"\n".intercalate (body.flatMap (TSFaulty.lines F))}\n}"
def tree (body : List S) : Json := .arr (body.map sj).toArray

def line (k : Case) : List (String × Json) :=
  let odd := refusals k.body
  let known := k.body.findSome? knownS
  let (expect, why) :=
    if k.refused then (if odd.isEmpty then "unrefused" else "refused", none)
    else if !odd.isEmpty then (if odd.all mayRefuse.contains then "file" else "unexpected", some (", ".intercalate odd.eraseDups))
    else if known.isSome then ("known", known) else ("same", none)
  [("id", Json.str k.id), ("text", written k.body), ("tree", tree k.body), ("expect", expect)] ++
  (match why with | some w => [("why", Json.str w)] | none => []) ++
  (match k.run with | some (v, args) => [("value", v), ("args", .arr args.toArray)] | none => [])

/-- The line of a tree; and, if only its comparisons make gen refuse it, the line of the tree that gen prints instead (`clear`), which has to
be right. -/
def linesOf (k : Case) : List (List (String × Json)) :=
  let odd := refusals k.body
  if k.refused || odd.isEmpty || !odd.all (· == comparison) then [line k]
  else
    let c := { k with id := k.id ++ ", cleared", body := k.body.map (mapS clear) }
    [line k, if (refusals c.body).isEmpty then line c else [("id", Json.str c.id), ("text", written c.body), ("expect", "unexpected"), ("why", "`clear` leaves what is refused")]]

/-! ## That no constructor is left out -/

/-- A constructor added to the tree stops the build here, until it has a number; and then a guard below, until it is in a list. -/
def ctorX : X → Nat
  | .id _ => 0 | .int .. => 1 | .chr _ => 2 | .str _ => 3 | .sym _ => 4 | .un .. => 5 | .bin .. => 6 | .cond .. => 7 | .call .. => 8
  | .mem .. => 9 | .idx .. => 10 | .slice .. => 11 | .tup _ => 12 | .arr _ => 13 | .dots _ => 14 | .kw .. => 15 | .new .. => 16
  | .obj .. => 17 | .isA .. => 18 | .cast .. => 19 | .isNull _ => 20 | .cls _ => 21
def ctorS : S → Nat
  | .decl .. => 0 | .set .. => 1 | .setF .. => 2 | .ret _ => 3 | .cont => 4 | .block _ => 5 | .ifS .. => 6 | .switch .. => 7 | .loop _ => 8
  | .run _ => 9 | .brk => 10 | .whileS .. => 11 | .setAt .. => 12

/-! ## Every pair -/

/-- One of every constructor, with every operator. -/
def children : List (String × X) :=
  [("id", .id "a"), ("int", .int 5), ("bigint", .int 5 "n"), ("chr", .chr 97), ("chr unprintable", .chr 10), ("str", .str "s"),
   ("true", X.bool true), ("false", X.bool false), ("null", .sym "null"),
   ("!", .un "!" b), ("neg", .un "-" b), ("typeof", .un "typeof" b)] ++
  TSFaulty.ops.map (fun o => (s!"bin {o}", X.bin o b c)) ++
  [("cond", .cond b c d), ("call", .call b [c]), ("call none", .call b []), ("mem", .mem b "g"), ("idx", .idx b c),
   ("arr", .arr [b]), ("arr none", .arr []), ("obj", .obj "" [("g", b)]), ("obj none", .obj "" []), ("obj spread", .obj "" [("", .dots b)]),
   ("obj short", .obj "" [("b", b)]), ("nonnull", .cast "" b), ("cast", .cast "T" b), ("cast const", .cast "const" (.arr [b])),
   ("dots", .dots b)]

/-- Every operand position of every constructor that the printer writes; of `.dots`, what may stand there. -/
def places : List (String × (X → X)) :=
  [("!", (.un "!" ·)), ("neg", (.un "-" ·)), ("typeof", (.un "typeof" ·))] ++
  TSFaulty.ops.flatMap (fun o => [(s!"left of {o}", (X.bin o · d)), (s!"right of {o}", (X.bin o d ·))]) ++
  [("condition", (.cond · c d)), ("then", (.cond b · d)), ("else", (.cond b c ·)),
   ("callee", (.call · [d])), ("argument", (.call d [·])), ("first argument", (.call d [·, c])), ("second argument", (.call d [c, ·])),
   ("member", (.mem · "f")), ("indexed", (.idx · d)), ("index", (.idx d ·)),
   ("element", (.arr [·])), ("first element", (.arr [·, c])), ("second element", (.arr [c, ·])),
   ("spread in array", (.arr [.dots ·])), ("spread in arguments", (.call d [.dots ·])),
   ("field", fun x => .obj "" [("f", x)]), ("second field", fun x => .obj "" [("g", c), ("f", x)]), ("spread in object", fun x => .obj "" [("", .dots x)]),
   ("nonnull of", (.cast "" ·)), ("cast of", (.cast "T" ·))]
/-- Where `...e` is TypeScript. (As a field's value it is a spread, whatever the field's name says.) -/
def takeDots : List String := ["argument", "first argument", "second argument", "element", "first element", "second element", "field", "second field"]
/-- The operand positions of what the printer has no text for. -/
def noPlaces : List (String × (X → X)) :=
  [("sliced", (.slice · c d)), ("slice from", (.slice b · d)), ("slice to", (.slice b c ·)), ("in tup", (.tup [·, c])),
   ("keyword", (.kw "f" ·)), ("in new", (.new "C" [·])), ("isA of", (.isA · ["C"] none)), ("isNull of", (.isNull ·)),
   ("under *", (.un "*" ·)), ("under &", (.un "&" ·))]

/-- Every statement, with the expressions in it simple. -/
def statements : List (String × S) :=
  [("const", .decl "y" "const" (some b)), ("let", .decl "y" "let" (some b)), ("let none", .decl "y" "let" none),
   ("const none", .decl "y" "const" none), ("set", .set "y" b), ("return", .ret b), ("continue", .cont), ("break", .brk),
   ("block", .block [.ret b]), ("block none", .block []), ("if", .ifS b [.ret c] []), ("if else", .ifS b [.ret c] [.ret d]),
   ("switch", .switch b [([.str "m"], none, [.ret c])] (some [.ret d])), ("switch no default", .switch b [([.str "m"], none, [.brk])] none),
   ("switch labels", .switch b [([.str "m", .str "n"], none, [.ret c]), ([.str "o"], none, [])] (some [])),
   ("switch none", .switch b [] (some [])), ("case no labels", .switch b [([], none, [.ret c])] none),
   ("loop", .loop [.brk]), ("while", .whileS b [.ret c]), ("push", pushS "y" b), ("run", .run (.call b [c])), ("setAt", .setAt "y" b c)]

#guard ((children ++ noText).map (ctorX ·.2)).eraseDups.length == 22
#guard ((statements ++ noTextS).map (ctorS ·.2)).eraseDups.length == 13

/-- Every place for a statement in a statement, and in a function's body. -/
def statementPlaces : List (String × (S → List S)) :=
  [("body", fun x => [x]), ("between", fun x => [.ret b, x, .ret c]), ("before", fun x => [x, .ret c]), ("in block", fun x => [.block [x]]),
   ("in block between", fun x => [.block [.ret b, x, .ret c]]), ("then", fun x => [.ifS b [x] []]), ("then of if else", fun x => [.ifS b [x] [.ret c]]),
   ("else", fun x => [.ifS b [.ret c] [x]]), ("case", fun x => [.switch b [([.str "m"], none, [x])] (some [])]),
   ("case before another", fun x => [.switch b [([.str "m"], none, [x]), ([.str "n"], none, [.ret c])] (some [])]),
   ("default", fun x => [.switch b [([.str "m"], none, [.ret c])] (some [x])]), ("in loop", fun x => [.loop [x]]), ("in while", fun x => [.whileS b [x]])]

/-- Every place for an expression in a statement. -/
def expressionPlaces : List (String × (X → S)) :=
  [("const value", fun x => .decl "y" "const" <| some x), ("let value", fun x => .decl "y" "let" <| some x), ("set value", fun x => .set "y" x),
   ("returned", fun x => .ret x), ("if condition", fun x => .ifS x [.ret c] []), ("switch key", fun x => .switch x [([.str "m"], none, [.ret c])] (some [])),
   ("case label", fun x => .switch b [([x], none, [.ret c])] (some [])), ("first label", fun x => .switch b [([x, .str "n"], none, [.ret c])] (some [])),
   ("last label", fun x => .switch b [([.str "n", x], none, [.ret c])] (some [])), ("while condition", fun x => .whileS x [.brk]),
   ("statement", fun x => .run x), ("set index", fun x => .setAt "y" x c), ("set element", fun x => .setAt "y" c x), ("pushed", fun x => pushS "y" x)]

def pairs : List Case :=
  let cs : List (String × X × Bool) := (children.map fun (n, e) => (n, e, false)) ++ (noText ++ notTS).map fun (n, e) => (n, e, true)
  let ps := (places.map fun (n, p) => (n, p, false)) ++ noPlaces.map fun (n, p) => (n, p, true)
  (ps.flatMap fun (pn, p, pr) => cs.map fun (cn, e, cr) =>
    { id := s!"{cn} as {pn}", body := [.ret (p e)], refused := pr || cr || (cn == "dots" && !takeDots.contains pn) }) ++
  (statementPlaces.flatMap fun (pn, p) =>
    (statements.map fun (cn, s) => { id := s!"{cn} as {pn}", body := p s }) ++
    noTextS.map fun (cn, s) => { id := s!"{cn} as {pn}", body := p s, refused := true }) ++
  (expressionPlaces.flatMap fun (pn, p) => cs.map fun (cn, e, cr) =>
    { id := s!"{cn} as {pn}", body := [p e], refused := cr || (cn == "dots" && pn != "pushed") }) ++
  -- (where `setF` has its expression)
  [{ id := "setF value", body := [.setF "y" "f" b], refused := true }] ++
  -- (an object where a statement starts: `{` begins a block there)
  (let o : X := .obj "" [("g", b)]
   [("called", X.call o []), ("with a method", .call (.mem o "g") []), ("indexed", .call (.idx o c) []), ("asserted", .call (.cast "" o) [])].map
     fun (n, e) => { id := s!"statement: an object {n}", body := [.run e] }) ++
  -- (what takes two operands to show)
  ([("cast then negative", X.cond (.cast "T" b) (.un "-" c) d), ("cast then call", .cond (.cast "T" b) (.call c [d]) d),
    ("cast at the end of a left operand", .bin "&" (.bin "===" b (.cast "T" c)) d),
    ("< < then >>", .bin "<" d (.bin "<" d (.bin ">>" d (.cond b c d)))),
    ("< < < then >>>", .bin "<" d (.bin "<" d (.bin "<" d (.bin ">>>" d (.cond b c d))))),
    ("< then > as", .bin ">" (.bin "<" b c) (.id "as")),
    ("< then > as in call", .call b [.bin "<" c d, .bin ">" c (.id "as")])].map fun (n, e) => { id := n, body := [.ret e] }) ++
  -- (two comparisons next to each other, which no one position shows)
  (["<", "<="].flatMap fun o => [">", ">=", ">>", ">>>"].flatMap fun p =>
    let x : X := .bin o c d
    let y : X := .bin p c (.cond b c d)
    [("call", X.call b [x, y]), ("array", .arr [x, y]), ("and", .bin "&&" x y), ("chain", .bin p x (.cond b c d)),
     ("object", .obj "" [("g", x), ("h", y)]), ("dots in a call", .call b [.dots x, y]), ("spreads", .obj "" [("", .dots x), ("h", y)]),
     ("spread in array", .arr [.dots x, y])].map fun (n, e) =>
      { id := s!"{o} then {p} in {n}", body := [.ret e] })

/-! ## Types after `<`

After `<`, TypeScript takes a `>` before a parenthesis for the end of a list of types, even past parentheses that are open. The printer has to
write these trees rightly, or gen has to refuse the file; and what `clear` makes of them has to be right. -/

def typeCases : List Case :=
  let a : X := .id "a"
  let e : X := .id "e"
  [("> parenthesis in <", X.bin "<" a (.cond (.bin ">" b (.cond c d e)) d e)),
   ("> parenthesized && in <", .bin "<" a (.cond (.bin ">" b (.bin "&&" c d)) d e)),
   ("> id in <", .bin "<" a (.cond (.bin ">" b c) d e)),
   ("> as in <", .bin "<" a (.bin ">" b (.id "as"))),
   ("> satisfies in <", .bin "<" a (.bin ">" b (.id "satisfies")))].map fun (n, x) => { id := n, body := [.ret x] }

/-! ## Lexical boundaries, and numbers -/

def strV (s : String) : Json := Json.mkObj [("str", codes s)]
def numV (n : Int) : Json := Json.mkObj [("num", toString n)]
def bigV (n : Int) : Json := Json.mkObj [("big", toString n)]

/-- A function that says which of two cases its argument is. -/
def cased (s : String) : List S := [.switch (.id "x") [([.str s], none, [.ret (.int 1)])] (some [.ret (.int 0)])]

def words : List String :=
  reservedWords ++ ["of", "type", "as", "async", "get", "set", "constructor", "prototype", "toString", "valueOf", "hasOwnProperty", "undefined", "NaN", "Infinity", "__proto__"]

def lexical : List Case :=
  (strings.zipIdx.flatMap fun (s, i) =>
    [{ id := s!"string {i}", body := [.ret (.str s)], run := some (strV s, []) },
     { id := s!"string {i} in a field", body := [.ret (.mem (.obj "" [("v", .str s)]) "v")], run := some (strV s, []) },
     { id := s!"string {i} as a label", body := cased s, run := some (numV 1, [codes s]) },
     { id := s!"string {i} is no other label", body := cased s, run := some (numV 0, [codes (s ++ "_")]) }]) ++
  (chars.map fun n => { id := s!"character {n}", body := [.ret (.chr n)], run := some (numV n, []) }) ++
  (words.zipIdx.flatMap fun (w, i) =>
    let o : X := .obj "" [(w, .int i)]
    [{ id := s!"field {w}", body := [.ret (.mem o w)], run := some (numV i, []) },
     { id := s!"field {w} after a spread", body := [.ret (.mem (.obj "" [("", .dots o), ("v", .int 1)]) w)], run := some (numV i, []) }]) ++
  ["true", "false", "null"].map (fun w => { id := s!"field {w} with that value", body := [.ret (.mem (.obj "" [(w, .sym w)]) w)] })

def numberCases : List Case :=
  numbers.zipIdx.flatMap fun (v, i) =>
    [("n", "n"), ("none", "")].flatMap fun (what, sfx) =>
      let lit (v : Int) : X := if v < 0 then .un "-" (.int v.natAbs sfx) else .int v.natAbs sfx
      let val (v : Int) : Json := if sfx == "n" then bigV v else numV v
      let text : List Case := if sfx != "n" then [] else
        [{ id := s!"number {i} suffix n to a string", body := [.ret (.call (.mem (lit v) "toString") [])], run := some (strV (toString v), []) }]
      -- (of numbers that JavaScript holds, these are exact)
      let sums : List Case := if sfx == "" && 2 ^ 31 < v.natAbs then [] else
        [{ id := s!"number {i} suffix {what} plus and minus", body := [.ret (.bin "-" (.bin "+" (lit v) (lit v)) (lit (-v)))], run := some (val (3 * v), []) }]
      { id := s!"number {i} suffix {what}", body := [.ret (lit v)], run := some (val v, []) } :: text ++ sums

/-! ## Random trees -/

def names := ["a", "b", "x1", "_y", "$z", "head", "of", "type", "as", "rt", "naïve"]
def fields := names ++ ["default", "new", "tag", "toString", "class", "true"]
def someStrings := ["", "a", "\"", "\\", "\n\t\r", "é", "😀", "\u2028", "\x00\x1f\x7f", "*/", "//", "\\u0041", "${x}", "'"]

def leaf : R X := do
  match ← upto 8 with
  | 0 | 1 => return .id (← pick names)
  | 2 => return .int (← pick [0, 7, 2 ^ 53 + 1, 2 ^ 128]) "n"
  | 3 => let n ← pick [0, 10, 42, 47, 97, 2 ^ 31, 2 ^ 53]; return if ← chance 2 then .chr (n % 0x110000) else .int n
  | 4 => let rare ← chance 3; return .str (← pick (if rare then strings else someStrings))
  | 5 => return X.bool (← chance 2)
  | 6 => return .sym "null"
  | _ => return .arr []

/-- A tree with no more than `n` levels. -/
partial def expr (n : Nat) : R X := do
  if n == 0 then return ← leaf
  let e := expr (n - 1)
  match ← upto 16 with
  | 0 => return .obj "" (← few 4 do if ← chance 5 then return ("", .dots (← e)) else return (← pick fields, ← e))
  | 1 => return .arr (← few 4 do if ← chance 4 then return .dots (← e) else e)
  | 2 => return .mem (← e) (← pick fields)
  | 3 => return .idx (← e) (← e)
  | 4 => return .call (← e) (← few 4 do if ← chance 8 then return .dots (← e) else e)
  | 5 => return .un (← pick ["-", "!", "typeof"]) (← e)
  | 6 => return .cond (← e) (← e) (← e)
  | 7 => return .cast "" (← e)
  | 8 => return .cast (← pick types') (← e)
  | 9 => leaf
  | _ => return .bin (← pick TSFaulty.ops) (← e) (← e)

/-- After two `<`, a `>>` before a parenthesis closes both (`knownShift`). Random trees that could be that are left out. -/
def opens : X → Bool | .bin "<" _ _ => true | _ => false
def closes : X → Bool | .bin o _ r => (o == ">>" || o == ">>>") && X.endsTypes r | _ => false

/-- `g`, until it is written as it should be: what is in `knownText` is left out. (A leaf, if that takes too long.) -/
def sound (g : R X) : R X := do
  for _ in [0:40] do
    let e ← g
    if (knownX e).isNone && !(anyX opens e && anyX closes e) then return e
  return .id "a"

/-- A tree `n` levels deep along one way down. (Only the new top is looked at: the rest has been.) -/
def deep (n : Nat) : R X := do
  let mut e ← sound leaf
  let mut lt := anyX opens e
  let mut gt := anyX closes e
  for _ in [0:n] do
    let (pn, p) ← pick places
    let next := p e
    let lt' := lt || opens next
    let gt' := gt || closes next
    if (wrongHere next).isNone && !(lt' && gt') && !(pn.startsWith "spread" && e matches .dots _) then
      e := next; lt := lt'; gt := gt'
  return e

def value (n : Nat) : R X := sound (expr n)

partial def stmt (n : Nat) : R S := do
  let body := few 3 (stmt (n - 1))
  match ← upto (if n == 0 then 7 else 14) with
  | 0 => return .decl (← pick names) "const" (some (← value 3))
  | 1 => return .decl (← pick names) "let" none
  | 2 => return .set (← pick names) (← value 3)
  | 3 => return .ret (← value 4)
  | 4 => return if ← chance 2 then .cont else .brk
  | 5 => return pushS (← pick names) (← value 3)
  | 6 => return .setAt (← pick names) (← value 2) (← value 3)
  | 7 => return .block (← body)
  | 8 => return .ifS (← value 3) (← body) (← body)
  | 9 =>
    let cs ← few 3 do return ((← pick someStrings) :: (← few 3 (pick strings))).map X.str
    let cases ← cs.mapM fun l => do return (l, none, ← body)
    let default ← body
    return .switch (← value 2) cases (if ← chance 4 then none else some default)
  | 10 => return .loop (← body)
  | 11 => return .whileS (← value 3) (← body)
  | 12 => return .decl (← pick names) "let" (some (← value 4))
  | _ => return .run (← sound (return .call (.id (← pick names)) (← few 3 (value 2))))

/-- A statement under `n` others. -/
def deepS (n : Nat) : R S := do
  let mut s ← stmt 0
  for _ in [0:n] do
    let (pn, p) ← pick statementPlaces
    if pn != "body" && pn != "between" && pn != "before" then
      match p s with
      | [next] => s := next
      | _ => pure ()
  return s

/-- The `i`th function of a run. -/
def function (i : Nat) : R Case := do
  let body ← match i % 10 with
    | 0 => pure [S.ret (← deep (20 + (← upto 200)))]
    | 1 => pure [← deepS (10 + (← upto 60))]
    | _ => few 5 (stmt 3)
  return { id := s!"random {i}", body }

/-- The functions of the run with this seed, one at a time. -/
def random (seed count : Nat) (each : Case → IO Unit) : IO Unit := do
  let mut g := mkStdGen seed
  for i in [0:count] do
    let (k, g') := (function i).run g
    g := g'
    each k

/-! ## Whole files -/

partial def tj : TsTy → Json
  | .name ps as => .arr #["name", .arr (ps.map .str).toArray, .arr (as.map tj).toArray]
  | .lit s => .arr #["lit", s]
  | .arr t => .arr #["arr", tj t]
  | .tup ts => .arr #["tup", .arr (ts.map tj).toArray]
  -- (a union of one is that one)
  | .union [t] => tj t
  | .union ts => .arr #["union", .arr (ts.map tj).toArray]
  | .obj fs => .arr #["tobj", .arr (fs.map fun (f, t) => Json.arr #[f, tj t]).toArray]
  | .fn ps r => .arr #["fn", .arr (ps.map tj).toArray, tj r]

def strs (l : List String) : Json := .arr (l.map .str).toArray
def docJ (d : List String) : List Json := if d.isEmpty then [] else [.arr #["doc", "\n".intercalate d]]
def itemJ : Item → List Json
  | .comment ls => ls.map fun (l : String) => Json.arr #[Json.str "//", Json.str l]
  -- (a union of several lines has its unions' members as its own, which is the same type)
  | .alias d n ps t => docJ d ++ [.arr #["alias", n, strs ps, tj (match t with
      | .union ts@(.obj _ :: _) => .union (ts.flatMap fun | .union us => us | t => [t])
      | t => t)]]
  | .record d n ps fs => docJ d ++ [.arr #["record", n, strs ps, .arr (fs.map fun (f, t) => Json.arr #[f, tj t]).toArray]]
  | .func d exported gs f ts r =>
    docJ d ++ [.arr #["func", exported, f.name, strs gs, .arr ((f.args.zip ts).map fun (x, t) => Json.arr #[x, tj t]).toArray, tj r, tree f.body]]
/-- The imports' types that expressions name are no part of the text. -/
def fileTree (f : TsFile) : Json :=
  .arr (Json.arr #["//", "Generated by leanto. Do not edit."] :: (f.imports.map fun (g, p) => Json.arr #["import", g, p]) ++ f.items.flatMap itemJ).toArray

structure FileCase where
  id : String
  file : TsFile
  /-- whether gen may refuse it -/
  mayRefuse : Bool := false
  known : Option String := none

def fileLine (k : FileCase) : List (String × Json) :=
  let odd := k.file.odd
  let expect := if !odd.isEmpty then (if k.mayRefuse then "file" else "unexpected") else if k.known.isSome then "known" else "same"
  [("id", Json.str k.id), ("kind", "file"), ("text", k.file.text), ("tree", fileTree k.file), ("expect", expect)] ++
  (match odd, k.known with
   | _ :: _, _ => [("why", Json.str (", ".intercalate odd.eraseDups))]
   | [], some w => [("why", Json.str w)]
   | _, _ => [])

def nm (x : String) : TsTy := .simple x
/-- One of every form of a type. -/
def tyChildren : List (String × TsTy) :=
  [("word", nm "bigint"), ("null", nm "null"), ("qualified", .name ["rt", "List"] [nm "A"]), ("of two", .name ["M"] [nm "A", nm "B"]),
   ("literal", .lit "x"), ("array", .arr (nm "A")), ("tuple none", .tup []), ("tuple", .tup [nm "A", nm "B"]), ("union", .union [nm "A", nm "B"]),
   ("union of one", .union [nm "A"]), ("object none", .obj []), ("object", .obj [("f", nm "A"), ("g", nm "B")]),
   ("function none", .fn [] (nm "R")), ("function", .fn [nm "A", nm "B"] (nm "R"))]
/-- Every place for a type in a type. -/
def tyPlaces : List (String × (TsTy → TsTy)) :=
  [("by itself", id), ("array of", (.arr ·)), ("first of a union", fun t => .union [t, nm "Z"]), ("second of a union", fun t => .union [nm "Z", t]),
   ("in a tuple", fun t => .tup [t, nm "Z"]), ("second in a tuple", fun t => .tup [nm "Z", t]), ("type argument", fun t => .name ["N"] [t]),
   ("second type argument", fun t => .name ["N"] [nm "Z", t]), ("field of an object", fun t => .obj [("h", t), ("i", nm "Z")]),
   ("parameter of a function", fun t => .fn [t, nm "Z"] (nm "R")), ("result of a function", fun t => .fn [nm "Z"] t)]

def fn (name : String) (params : List String) (body : List S) : Fun := ⟨name, params.map (·, ""), body⟩
/-- Every place for a type in a file. -/
def tyItems : List (String × (TsTy → Item)) :=
  [("alias", fun t => .alias [] "T" [] t), ("field of a record", fun t => .record [] "T" [] [("f", t), ("g", nm "Z")]),
   ("parameter", fun t => .func [] true [] (fn "g" ["a", "b"] [.ret (.id "a")]) [t, nm "Z"] (nm "Z")),
   ("result", fun t => .func [] true [] (fn "g" [] [.ret (.sym "null")]) [] t),
   ("line of a union", fun t => .alias [] "T" [] (.union [.obj [("tag", .lit "m")], t, .obj []]))]

def knownItem (place : String) : TsTy → Option String
  | .fn .. => if place == "line of a union" then some "union-function" else none
  | _ => none

def someItems : List (String × Item) :=
  [("comment", .comment ["one", "two"]), ("alias", .alias [] "P" ["A", "B"] (.tup [nm "A", nm "B"])),
   ("lines", .alias ["a", "", "b"] "U" [] (.union [.obj [("tag", .lit "m")], .obj [("tag", .lit "n"), ("x", nm "bigint")]])),
   ("one line", .alias ["c"] "V" [] (.union [.obj [("tag", .lit "m")]])), ("object", .alias [] "O" [] (.obj [("f", nm "string")])),
   ("record", .record ["d"] "R" ["A", "B"] [("f", nm "A"), ("g", nm "B")]), ("record none", .record [] "E" [] []),
   ("function", .func ["e"] true ["A", "B"] (fn "h" ["a", "b"] [.ret (.id "a")]) [nm "A", nm "B"] (nm "A")),
   ("function of its own", .func [] false [] (fn "i" [] [.ret (.int 1 "n")]) [] (nm "bigint"))]

/-- Names that are words, of the language or of its types. -/
def typeWords : List String := words ++ ["keyof", "readonly", "unique", "infer", "asserts", "is", "any", "unknown", "never", "object", "string", "number", "symbol", "bigint", "boolean", "abstract", "declare", "namespace", "module"]

def oneItem (id : String) (i : Item) (mayRefuse : Bool := false) : FileCase := { id, file := { items := [i] }, mayRefuse }

def fileCases : List FileCase :=
  -- every type in every place in a type, and in every place in a file
  (tyChildren.flatMap fun (cn, t) => tyPlaces.map fun (pn, p) => oneItem s!"{cn} as {pn}" (.alias [] "T" [] (p t))) ++
  (tyChildren.flatMap fun (cn, t) => tyItems.map fun (pn, p) => { oneItem s!"{cn} as {pn}" (p t) with known := knownItem pn t }) ++
  -- every item after every other, and with imports
  (someItems.flatMap fun (an, a) => someItems.map fun (bn, b) =>
    -- (the same twice is two of one name)
    ({ id := s!"{an}, then {bn}", file := { imports := [("g", "./g"), ("k", "../k.ts")], items := [a, b] }, mayRefuse := an == bn } : FileCase)) ++
  [{ id := "nothing", file := {} }, { id := "imports alone", file := { imports := [("g", "./g")] } },
   oneItem "a union of nothing" (.alias [] "T" [] (.union [])) true, oneItem "a type without a name" (.alias [] "T" [] (.name [] [])) true,
   oneItem "parameters without types" (.func [] true [] (fn "g" ["a"] [.ret (.id "a")]) [] (nm "T")) true] ++
  -- (rt.ts)
  [{ id := "rt.ts", file := rtFile }] ++
  -- the boundaries: comments, strings of types and of imports
  (strings.zipIdx.flatMap fun (t, i) =>
    let lines := t.any (['\n', '\r', '\u2028', '\u2029'].contains ·)
    [oneItem s!"doc {i}" (.alias [t] "T" [] (nm "A")), oneItem s!"doc {i} of lines" (.record [t, "x", "", t] "T" [] []),
     oneItem s!"comment {i}" (.comment [t, "x"]) lines, oneItem s!"literal type {i}" (.alias [] "T" [] (.lit t)),
     { id := s!"import path {i}", file := { imports := [("g", t)] } }]) ++
  -- words as names
  (typeWords.flatMap fun w =>
    let bad := !isName w
    [oneItem s!"field {w} of a record" (.record [] "T" [] [(w, nm "A")]) (!isField w),
     oneItem s!"field {w} of an object type" (.alias [] "T" [] (.obj [(w, nm "A")])) (!isField w),
     oneItem s!"type rt.{w}" (.alias [] "T" [] (.name ["rt", w] [])) (!isField w),
     { oneItem s!"alias named {w}" (.alias [] w [] (nm "A")) bad with known := if w == "as" then some "alias-as" else none }, oneItem s!"record named {w}" (.record [] w [] []) bad,
     oneItem s!"function named {w}" (.func [] true [] (fn w [] [.ret (.sym "null")]) [] (nm "null")) bad,
     oneItem s!"parameter named {w}" (.func [] true [] (fn "g" [w] [.ret (.sym "null")]) [nm "A"] (nm "null")) bad,
     oneItem s!"type parameter {w}" (.record [] "T" [w] []) bad,
     { id := s!"import named {w}", file := { imports := [(w, "./g")] }, mayRefuse := bad }])

/-! ## Faults -/

/-- The faults that no test can find, since what they write is the same program. -/
def harmless : List (String × String) :=
  [("no parentheses: spread", "`...` takes any expression but a comma's, which the tree has none of"),
   ("no parentheses: field", "`{ f: a < b }` can't be read as types, since `:` stands in no list of them"),
   ("no parentheses: then", "`q ? a : b` takes another `?:` as its branch, and no list of types goes on past `:`"),
   ("no parentheses: else", "the same of the other branch"),
   ("no escape: other controls", "a control character other than a line's end may stand in a string as it is")]

def faults (seed : Nat) : IO Unit := do
  let mut cases := pairs ++ lexical ++ numberCases
  let rand ← IO.mkRef ([] : List Case)
  random seed 300 fun k => rand.modify (k :: ·)
  cases := cases ++ (← rand.get)
  emit [("faults", .arr (TSFaulty.faults.map Json.str).toArray), ("harmless", Json.mkObj (harmless.map fun (f, w) => (f, Json.str w)))]
  let mut n := 1
  for k in cases do
    if k.refused || !(refusals k.body).isEmpty || (k.body.findSome? knownS).isSome then continue
    let real := written k.body
    unless faulty "" k.body == real do throw <| IO.userError s!"TSFaulty.lean writes {k.id} otherwise than TSSyntax.lean does:\n{faulty "" k.body}\n{real}"
    for f in TSFaulty.faults do
      let text := faulty f k.body
      if text != real then
        emit [("fault", f), ("id", k.id), ("text", text), ("tree", tree k.body)]
        n := n + 1
  for k in fileCases do
    if !k.file.odd.isEmpty || k.known.isSome then continue
    let real := k.file.text
    unless TSFaulty.file "" k.file == real do throw <| IO.userError s!"TSFaulty.lean writes {k.id} otherwise than TSFile.lean does:\n{TSFaulty.file "" k.file}\n{real}"
    for f in TSFaulty.faults do
      let text := TSFaulty.file f k.file
      if text != real then
        emit [("fault", f), ("id", k.id), ("kind", "file"), ("text", text), ("tree", fileTree k.file)]
        n := n + 1
  done n

end PrinterTest.TS

open PrinterTest.TS in
def main (args : List String) : IO UInt32 := do
  let all (cs : List Case) : IO Unit := do
    let mut n := 0
    for k in cs do
      for l in linesOf k do
        emit l
        n := n + 1
    done n
  match args with
  | ["pairs"] => all pairs
  | ["types"] => all typeCases
  | ["files"] =>
    for k in fileCases do emit (fileLine k)
    done fileCases.length
  | ["lexical"] => all lexical
  | ["numbers"] => all numberCases
  | ["random", seed, count] =>
    let n ← IO.mkRef 0
    random seed.toNat! count.toNat! fun k => do
      for l in linesOf k do
        emit l
        n.modify (· + 1)
    done (← n.get)
  | ["faults", seed] => faults seed.toNat!
  | _ => IO.eprintln "pairs, types, files, lexical, numbers, random <seed> <count>, or faults <seed>"; return 1
  return 0
