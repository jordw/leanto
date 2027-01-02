import Leanto.Backend.Java.JavaRtTree
import tests.printer.Common
import tests.printer.JavaFaulty
/-!
# Java's printer against javac's parser

`lean --run Java.lean <part> [<seed> <count>]` writes what java/Check.java reads: for each tree, what the printer writes (a method's body, or
a whole file) and the tree's JSON. Nothing here reads text: leanto's reader has no part in it.

Parts: `pairs` (every form in every place of every other), `types`, `files` (declarations, comments, and the runtime), `lexical` and `numbers`
(which are also run), `random`, `refused` (what `File.odd` has to refuse, which nothing else sees), and `faults` (the printer with one fault
at a time, each of which has to be found).

Every tree but those of `refused` is one that Java has a text for: javac has to find it.
-/
open Lean Leanto.Backend.Java Leanto.Backend.Java.Ast PrinterTest

namespace PrinterTest.Java

/-! ## The JSON of a tree, as java/Check.java says it -/

def ja (l : List Json) : Json := .arr l.toArray
def strs (l : List String) : Json := ja (l.map .str)
def node (tag : String) (rest : List Json) : Json := ja (.str tag :: rest)
def opt {α} (f : α → Json) : Option α → Json | none => .null | some a => f a
def num (n : Int) : Json := .str (toString n)

partial def tstr : Ty → String
  | .app c as => c ++ (if as.isEmpty then "" else s!"<{",".intercalate (as.map tstr)}>")
  | .arr t => tstr t ++ "[]"
  | .dots t => tstr t ++ "..."
  | .any => "?"
  | .sub t => "? extends " ++ tstr t
def tj (t : Ty) : Json := .str (tstr t)

/-- A name, which may be of several parts. -/
def idj (x : String) : Json :=
  match x.splitOn "." with
  | [] => .null
  | first :: rest =>
    let first := if first == "true" || first == "false" then node "bool" [.str first] else if first == "null" then node "null" [] else node "id" [.str first]
    rest.foldl (fun e f => node "mem" [e, .str f]) first

partial def ej (e : E) : Json :=
  let all (es : List E) : Json := ja (es.map ej)
  match e with
  | .id x => idj x
  -- (a `long` whose first bit is set is written as its bits)
  | .int n long => if long then node "long" [num (if n < 2 ^ 63 then n else Int.ofNat n - 2 ^ 64)] else node "int" [num n]
  | .chr c => node "chr" [num c.toNat]
  | .str s => node "str" [.str s]
  | .un o e => node "un" [.str o, ej e]
  | .bin o a b => node "bin" [.str o, ej a, ej b]
  | .cond q a b => node "cond" [ej q, ej a, ej b]
  | .call f es => node "call" [ej f, all es]
  | .mem e f => node "mem" [ej e, .str f]
  | .idx e i => node "idx" [ej e, ej i]
  | .new c diamond es => node "new" [.str c, .bool diamond, all es]
  | .array t n => node "newarray" [tj t, ej n]
  | .type t => node "class" [tj t]
  | .is e t y => node "is" [ej e, tj t, opt .str y]
  | .cast t e => node "cast" [tj t, ej e]
  | .lambda x e => node "lambda" [.str x, ej e]

def casej : Case → Json
  | .consts cs => node "consts" [strs cs]
  | .type t y => node "type" [tj t, .str y]

partial def sj (s : S) : Json :=
  let body (b : List S) : Json := ja (b.map sj)
  match s with
  | .decl x t e => node "decl" [tj t, .str x, opt ej e]
  | .set l e => node "set" [ej l, ej e]
  | .ret e => node "ret" [ej e]
  | .throw e => node "throw" [ej e]
  | .run e => node "run" [ej e]
  | .cont => node "continue" []
  | .block b => node "block" [body b]
  | .ifS q a b => node "if" [ej q, body a, body b]
  | .whileS q b => node "while" [ej q, body b]
  | .forS t x e b => node "for" [tj t, .str x, ej e, body b]
  | .switch e cs d => node "switch" [ej e, ja (cs.map fun (c, b) => ja [casej c, body b]), opt body d]
def bj (b : List S) : Json := ja (b.map sj)

/-- The words of a comment, without the `*` before a line. -/
def words (ls : List String) : Json :=
  strs (ls.flatMap fun l =>
    ((String.ofList (l.toList.dropWhile fun c => c == '*' || c == ' ')).splitOn " ").filter (!·.isEmpty))
def modsj (mods : String) (kind : String) : Json :=
  strs (((mods.splitOn " ").filter fun w => !w.isEmpty && w != kind).toArray.qsort (· < ·)).toList
def paramj (p : String × Ty) : Json := ja [tj p.2, .str p.1]

partial def itemj : Item → Json
  | .field doc mods t x e => node "field" [words doc, modsj mods "", tj t, .str x, opt ej e]
  | .ctor notes mods _ ps b => node "ctor" [strs notes, modsj mods "", opt (fun ps => ja (ps.map paramj)) ps, bj b]
  | .method m => node "method" [words m.doc, strs m.notes, modsj m.mods "", strs m.generics, tj m.gives, .str m.name, ja (m.params.map paramj), bj m.body]
  | .enum doc n cs => node "enum" [words doc, strs ["public"], .str n, strs cs]
  | .record doc mods n gs fs of is => node "record" [words doc, modsj mods "record", .str n, strs gs, ja (fs.map paramj), ja (of.map tj), ja (is.map itemj)]
  | .union doc n gs is => node "union" [words doc, strs ["public", "sealed"], .str n, strs gs, ja (is.map itemj)]
  | .cls doc mods n gs ext of is => node "cls" [words doc, modsj mods "class", .str n, strs gs, opt tj ext, ja (of.map tj), ja (is.map itemj)]
def filej (f : File) : Json :=
  node "file" [strs f.note, .str f.package, strs f.imports, itemj (.cls f.doc "public final class" f.name [] none [] f.has)]

/-! ## Trees and their lines -/

inductive Of where
  | body (b : List S)
  | file (f : File)
  deriving Inhabited

structure Trial where
  id : String
  of : Of
  /-- what running it has to return -/
  run : Option Json := none
  deriving Inhabited

/-- A tree as a file, to ask `File.odd` of it. -/
def asFile : Of → File
  | .body b => { package := "p", imports := [], name := "P", has := [.method { mods := "static", gives := .name "T", name := "f", body := b }] }
  | .file f => f
def text : Of → String
  | .body b => "\n".intercalate (b.flatMap S.lines)
  | .file f => f.text
def tree : Of → Json | .body b => bj b | .file f => filej f
def kind : Of → List (String × Json) | .body _ => [] | .file _ => [("kind", "file")]

def line (k : Trial) : List (String × Json) :=
  [("id", Json.str k.id)] ++ kind k.of ++ [("text", .str (text k.of)), ("tree", tree k.of)] ++
  (match k.run with | some v => [("value", v)] | none => [])

/-! ## Every pair -/

def a : E := .id "a"
def b : E := .id "b"
def c : E := .id "c"
def d : E := .id "d"
def T : Ty := .name "T"
def long : Ty := .name "long"
def int : Ty := .name "int"
def gen : Ty := .app "a.B" [T, .name "U"]

def binOps : List String := ["||", "&&", "|", "^", "&", "==", "!=", "<", "<=", ">", ">=", "<<", ">>", ">>>", "+", "-", "*", "/", "%"]
/-- Those of them that `File.odd` takes. -/
def usedOps : List String := binOps.filter fun o => !["|", "<<", ">>"].contains o
def unOps : List String := ["!", "-", "~"]

/-- One of every form, with every operator. -/
def children : List (String × E) :=
  [("name", a), ("long name", .id "a.b.C"), ("true", .id "true"), ("false", .id "false"), ("null", .id "null"), ("this", .id "this"),
   ("int", .int 5), ("zero", .int 0), ("greatest int", .int (2 ^ 31 - 1)), ("long", .int 5 true), ("greatest long", .int (2 ^ 63 - 1) true),
   ("long of all bits", .int (2 ^ 64 - 1) true), ("chr", .chr 'a'), ("str", .str "s"),
   ("negated int", .un "-" (.int 5)), ("negated zero", .un "-" (.int 0)), ("negated long", .un "-" (.int 5 true)),
   ("sum with an int", .bin "+" b (.int 5)), ("element of a number", .idx (.int 5) b), ("negated element of a number", .un "-" (.idx (.int 5) b)),
   ("negated member of a long", .un "-" (.mem (.int 5 true) "f"))] ++
  unOps.map (fun o => (s!"un {o}", E.un o b)) ++
  usedOps.map (fun o => (s!"bin {o}", E.bin o b c)) ++
  [("cond", .cond b c d), ("call", .call (.id "m") [b]), ("call none", .call (.id "a.b.m") []), ("method", .call (.mem b "m") [c, d]),
   ("member", .mem b "f"), ("index", .idx b c), ("new", .new "C" false [b]), ("new none", .new "a.C" false []), ("diamond", .new "C" true [b, c]),
   ("new array", .array T b), ("new array of ints", .array int (.int 3)), ("new array of arrays", .array (.arr int) b),
   ("new array of arrays of arrays", .array (.arr (.arr T)) (.int 2)),
   ("class of a name", .type T), ("class of a long name", .type (.name "a.b.C")), ("class of int", .type int), ("class of an array", .type (.arr int)),
   ("instance", .is b T none), ("instance with a name", .is b gen (some "y")), ("instance of an array", .is b (.arr int) none),
   ("cast", .cast T b), ("cast to int", .cast int b), ("cast to Long", .cast (.name "Long") b), ("cast to generic", .cast gen b),
   ("cast to an array", .cast (.arr T) b), ("lambda", .lambda "y" b), ("lambda of a lambda", .lambda "y" (.lambda "z" b))]

def isInt : E → Bool | .int .. => true | _ => false
/-- What can be called: a method's name, or a method of anything. -/
def callable : E → Bool | .id x => !["true", "false", "null", "this"].contains x | .mem .. => true | _ => false

/-- Every operand position of every form. -/
def places : List (String × (E → E)) :=
  unOps.map (fun o => (s!"un {o}", fun x => E.un o x)) ++
  usedOps.flatMap (fun o => [(s!"left of {o}", (E.bin o · d)), (s!"right of {o}", (E.bin o d ·))]) ++
  [("condition", (.cond · c d)), ("then", (.cond b · d)), ("else", (.cond b c ·)),
   ("argument", (fun x => .call (.id "m") [x])), ("first argument", (fun x => .call (.id "m") [x, c])), ("second argument", (fun x => .call (.id "m") [c, x])),
   ("called on", (fun x => .call (.mem x "m") [])), ("called on with arguments", (fun x => .call (.mem x "m") [d])), ("member", (.mem · "f")),
   ("indexed", (.idx · d)), ("index", (.idx d ·)), ("argument of new", (fun x => .new "C" false [x])), ("argument of a diamond", (fun x => .new "C" true [x])),
   ("size of an array", (.array T ·)), ("size of an array of arrays", (.array (.arr T) ·)),
   ("asked", (.is · T none)), ("asked with a name", (.is · T (some "y"))), ("cast", (.cast T ·)), ("cast to int", (.cast int ·)),
   ("cast to long", (.cast long ·)), ("body of a lambda", (.lambda "y" ·))]

/-- Every position of an expression in a statement. -/
def statementPlaces : List (String × (E → List S)) :=
  let call (x : E) : E := .call (.id "m") [x]
  [("declared", fun x => [.decl "y" T (some x)]), ("set", fun x => [.set a x]), ("set element", fun x => [.set (.idx a b) x]),
   ("set field", fun x => [.set (.mem a "f") x]), ("index that is set", fun x => [.set (.idx a x) b]), ("array that is set", fun x => [.set (.idx x a) b]),
   ("field of what is set", fun x => [.set (.mem x "f") b]), ("returned", fun x => [.ret x]), ("thrown", fun x => [.throw x]),
   ("run argument", fun x => [.run (call x)]), ("run on", fun x => [.run (.call (.mem x "m") [])]),
   ("if", fun x => [.ifS x [.cont] []]), ("if with else", fun x => [.ifS x [.cont] [.ret a]]),
   ("else if", fun x => [.ifS a [.cont] [.ifS x [.ret a] []]]), ("while", fun x => [.whileS x [.cont]]),
   ("for", fun x => [.forS T "y" x [.cont]]), ("switch", fun x => [.switch x [(.consts ["A"], [.cont])] (some [])]),
   ("in a block", fun x => [.block [.block [], .ret x]])]

/-- Statements of every form, each of which has to be what it is wherever it stands. -/
def statements : List (String × S) :=
  let run (f : E) : S := .run (.call f [])
  [("declare", .decl "y" T none), ("declare an int", .decl "y" int (some (.int 1))), ("set", .set a b), ("return", .ret a), ("throw", .throw a),
   ("call", run (.id "m")), ("call of a long name", run (.id "a.b.m")), ("method of a cast", run (.mem (.cast T a) "m")),
   ("method of a string", run (.mem (.str "s") "m")), ("method of a number", run (.mem (.int 5) "m")), ("method of a new", run (.mem (.new "C" false []) "m")),
   ("method of a new array", run (.mem (.array int (.int 1)) "clone")), ("method of a class of int", run (.mem (.type int) "m")),
   ("method of a sum", run (.mem (.bin "+" a b) "m")), ("method of true", run (.mem (.id "true") "m")), ("method of this", run (.mem (.id "this") "m")),
   ("set the field of a cast", .set (.mem (.cast T a) "f") b), ("set the element of a cast", .set (.idx (.cast (.arr T) a) b) c),
   ("set the field of a condition", .set (.mem (.cond a b c) "f") d), ("continue", .cont), ("block", .block [.ret a]), ("empty block", .block []),
   ("if", .ifS a [.ret a] []), ("if empty", .ifS a [] []), ("if else", .ifS a [] [.cont]), ("else if", .ifS a [] [.ifS b [] [.cont]]),
   ("else with an if and more", .ifS a [] [.ifS b [] [], .cont]), ("if in an if", .ifS a [.ifS b [.cont] []] [.cont]),
   ("while", .whileS a [.cont]), ("for", .forS T "y" a []),
   ("switch of constants", .switch a [(.consts ["A"], [.ret a]), (.consts ["B", "C"], [])] (some [.cont])),
   ("switch of types", .switch a [(.type T "y", [.ret a]), (.type gen "z", []), (.type (.arr int) "w", [])] none),
   ("switch of nothing", .switch a [] none), ("switch of default only", .switch a [] (some []))]

def followers : List (String × List S) :=
  [("nothing", []), ("a method of parentheses", [.run (.call (.mem (.cast T a) "m") [])]), ("a block", [.block []]), ("a declaration", [.decl "z" T none])]

def pairs : List Trial :=
  (places.flatMap fun (pn, p) => children.map fun (cn, x) => { id := s!"{cn} as {pn}", of := .body [.ret (p x)] }) ++
  -- (a callee is a name or a method of something)
  (((children.filter (callable ·.2)).map fun (cn, x) => { id := s!"{cn} called", of := .body [.ret (.call x [d])] })) ++
  (statementPlaces.flatMap fun (pn, p) => children.map fun (cn, x) => { id := s!"{cn} in {pn}", of := .body (p x) }) ++
  (statements.flatMap fun (sn, s) => followers.map fun (fn, f) => { id := s!"{sn} before {fn}", of := .body (s :: f) }) ++
  (statements.map fun (sn, s) => { id := s!"{sn} inside", of := .body [.ifS a [s] [.whileS a [s]]] })

/-! ## Types -/

def arrayOfGeneric (t : Ty) : Bool := t matches .arr _ && generic t

/-- Types of every form that can be where a type is. -/
def types : List (String × Ty) :=
  [("name", T), ("int", int), ("long", long), ("boolean", .name "boolean"), ("char", .name "char"), ("long name", .name "a.b.C"),
   ("generic", .app "C" [T]), ("generic of two", gen), ("generic of a generic", .app "C" [.app "D" [.app "E" [T]]]),
   ("generic of any", .app "C" [.any]), ("generic of two of any", .app "C" [.any, .any]), ("generic of a subtype", .app "C" [.sub (.app "D" [T])]),
   ("generic of an array", .app "C" [.arr int]), ("array", .arr T), ("array of arrays", .arr (.arr int)), ("array of a generic", .arr (.app "C" [T]))]

def typeCases : List Trial :=
  let wraps : List (String × (Ty → Ty)) :=
    [("alone", id), ("array of", .arr), ("argument of", fun t => .app "G" [t]), ("second argument of", fun t => .app "a.G" [T, t]),
     ("subtype argument of", fun t => .app "G" [.sub t])]
  -- (a primitive is no argument of a generic type)
  let primitive (t : Ty) : Bool := match t with | .app c [] => ["int", "long", "boolean", "char"].contains c | _ => false
  wraps.flatMap fun (wn, w) => (types.filter fun (_, t) => !(wn.endsWith "argument of" && primitive t)).flatMap fun (tn, t) =>
    let t := w t
    let as (n : String) (b : List S) : Trial := { id := s!"{wn} {tn}: {n}", of := .body b }
    [as "declaration" [.decl "y" t none], as "declaration with a value" [.decl "y" t (some a)], as "cast" [.ret (.cast t a)],
     as "cast of a negation" [.ret (.cast t (.un "-" a))], as "element of a loop" [.forS t "y" a []], as "condition of casts" [.ifS (.bin "<" (.cast t a) b) [] []],
     as "new array" [.ret (.array t a)]] ++
    (if primitive t then [] else [as "instance" [.ret (.is a t none)], as "instance with a name" [.ret (.is a t (some "y"))],
      -- (an array of a generic is no pattern's type)
      as "case" [.switch a [(.type t "y", [.cont])] none]].filter fun k => !(arrayOfGeneric t && k.id.endsWith "case"))

/-! ## Lexical boundaries, and numbers -/

def strV (s : String) : Json := node "str" [ja (s.toList.map fun c => num c.toNat)]
def numV (n : Int) : Json := node "num" [num n]

/-- Words that Java has a use for in places, which are names everywhere that `File.odd` takes them. -/
def usable : List String :=
  ["a", "x1", "_y", "A", "__", "when", "sealed", "permits", "module", "open", "requires", "exports", "to", "uses", "provides", "with", "transitive", "opens",
   "non", "String", "List"]

def lexical : List Trial :=
  (strings.map fun s => { id := s!"the string {reprStr s}", of := .body [.ret (.str s)], run := some (strV s) }) ++
  -- (an escape that is made of what stands before a `u`, and of the `u` after it)
  (["\\\u0001", "\\\\\u0001", "\u0001\\u0041", "\\\\u0041", "\\uuuu0041", "a\\\u2028"].map fun s => { id := s!"the string {reprStr s}", of := .body [.ret (.str s)], run := some (strV s) }) ++
  ((chars.filter (· < 0x10000)).map fun n => { id := s!"the character {n}", of := .body [.ret (.chr (Char.ofNat n))], run := some (numV n) }) ++
  (usable.map fun x =>
    { id := s!"the name {x}", of := .body [.decl x T (some a), .set (.id x) (.mem a x), .run (.call (.mem (.id x) x) [.id x]), .ret (.lambda x (.id x))] }) ++
  (letters.map fun xs => { id := s!"the letters from {xs.headD ""}", of := .body [.run (.call (.id "f") (xs.map .id))] }) ++
  -- (and as a type's name)
  ((usable.filter (isClass ·)).map fun x =>
    { id := s!"the type {x}", of := .body [.decl "y" (.name x) (some (.cast (.name x) a)), .run (.call (.mem (.type (.name x)) "m") []), .ret (.is a (.app x [.name x]) (some x))] })

def numberCases : List Trial :=
  (numbers.filter fun n => -(2 ^ 31 : Int) < n && n < 2 ^ 31).map (fun n =>
    let e : E := if n < 0 then .un "-" (.int n.natAbs) else .int n.toNat
    { id := s!"the int {n}", of := .body [.ret e], run := some (numV n) }) ++
  (numbers.filter fun n => -(2 ^ 63 : Int) < n && n < 2 ^ 64).map fun n =>
    let e : E := if n < 0 then .un "-" (.int n.natAbs true) else .int n.toNat true
    -- (from 2^63 on it is the bits that are written)
    { id := s!"the long {n}", of := .body [.ret e], run := some (numV (if n < 2 ^ 63 then n else n - 2 ^ 64)) }

/-! ## Whole files -/

def docLines : List (List String) :=
  [[], ["One line."], ["Two", "lines."], [""], ["a", "", "b"], ["  indented"], ["* item", "- other"], ["ends */ here"], ["*/"], ["**//"], ["/* opens"], ["/"], ["/ b"],
   ["a \\ b"], ["\\u000a int x;"], ["\\"], ["*\\/"], ["é 😀 \u2028 x"], ["// a"], ["@deprecated no more"], ["<p>html</p> {@code x}"], ["&amp;"], ["a\uFEFFb"]]

def method (doc : List String := []) : Item := .method { doc, mods := "public static", gives := T, name := "f", params := [("x", T)], body := [.ret (.id "x")] }

def someItems : List (String × Item) :=
  [("field", .field [] "private static final" (.name "BigInteger") "X" (some (.call (.id "BigInteger.valueOf") [.int 5 true]))),
   ("field with no value", .field [] "private final" (.arr T) "xs" none),
   ("constructor", .ctor [] "private" "P" (some []) []), ("constructor with parameters", .ctor [] "public" "P" (some [("x", T), ("y", int)]) [.set (.mem (.id "this") "x") (.id "x")]),
   ("method", method), ("generic method", .method { mods := "private static", generics := ["A", "B"], gives := .name "A", name := "f", params := [("x", .name "A"), ("ys", .dots (.name "B"))], body := [.ret (.id "x")] }),
   ("method with notes", .method { notes := ["@SafeVarargs", "@SuppressWarnings(\"varargs\")", "@Override", "@SuppressWarnings(\"unchecked\")"], mods := "public", gives := T, name := "f", body := [] }),
   ("enum", .enum [] "E" ["A", "B", "C"]), ("enum of nothing", .enum [] "E" []),
   ("record", .record [] "public record" "R" [] [("x", T), ("y", .arr int)] [] []), ("empty record", .record [] "public record" "R" [] [] [] []),
   ("generic record", .record [] "record" "R" ["A", "B"] [("x", .name "A"), ("ys", .dots (.name "B"))] [.app "U" [.name "A", .name "B"]] []),
   ("record that checks", .record [] "public record" "R" [] [("x", T)] [] [.ctor ["@SuppressWarnings(\"unchecked\")"] "public" "R" none [.ifS (.id "x") [.throw (.id "x")] []]]),
   ("record with a check of nothing", .record [] "public record" "R" [] [] [] [.ctor [] "public" "R" none []]),
   ("record that has methods", .record [] "public record" "R" ["A"] [("x", .name "A")] [.app "Iterable" [.name "A"], .name "V"] [method ["M."], method]),
   ("interface", .union [] "U" [] [.record [] "record" "A" [] [] [.name "U"] [], .record [] "record" "B" [] [("x", T)] [.name "U"] []]),
   ("generic interface", .union [] "U" ["A"] []),
   ("class", .cls [] "public static final class" "K" ["A"] (some (.app "B" [.name "A"])) [.name "I", .name "J"] [.ctor [] "private" "K" (some []) [], method]),
   ("empty class", .cls [] "public static final class" "K" [] none [] [])] ++
  (List.range docLines.length).flatMap fun i =>
    let doc := docLines[i]!
    [(s!"doc {i} of a field", .field doc "private" T "x" none), (s!"doc {i} of a method", method doc), (s!"doc {i} of an enum", .enum doc "E" ["A"]),
     (s!"doc {i} of a record", .record doc "public record" "R" [] [] [] []), (s!"doc {i} of an interface", .union doc "U" [] []),
     (s!"doc {i} of a class", .cls doc "public static final class" "K" [] none [] [])]

/-- A file of these members; a constructor among them is the file's class's. -/
def fileOf (has : List Item) (note doc : List String := []) : File := { note, doc, package := "a.b", imports := [], name := "P", has }

def fileCases : List Trial :=
  (someItems.map fun (n, i) => { id := n, of := .file (fileOf [i]) }) ++
  (someItems.flatMap fun (n, i) => [("a field", .field ["F."] "private" T "z" none), ("a method", method)].map fun (m, j) =>
    { id := s!"{n} before {m}", of := .file (fileOf [i, j]) }) ++
  (docLines.zipIdx.map fun (doc, i) => { id := s!"doc {i} of a file", of := .file (fileOf [] ["Generated.", "a */ b"] doc) }) ++
  -- (words that Java has a use for in places, as classes)
  ((usable.filter (isClass ·)).map fun x =>
    { id := s!"the class {x}", of := .file (fileOf [.record [] "public record" x [x] [(x, .name x)] [.name x] [.ctor [] "public" x none []], .enum [] x [x]]) }) ++
  [{ id := "nothing in it", of := .file (fileOf []) },
   { id := "imports", of := .file { package := "p", imports := ["java.math.BigInteger", "java.util.List"], name := "P", has := [method] } },
   { id := "the runtime", of := .file Rt.file }] ++
  -- (each member of the runtime by itself; its constructors are of the classes that they are in)
  (Rt.file.has.filter fun i => !(i matches .ctor ..)).zipIdx.map fun (i, n) => { id := s!"member {n} of the runtime", of := .file (fileOf [i]) }

/-! ## Random trees -/

def names := ["a", "b", "x1", "_y", "when", "sealed", "open", "to", "é", "Maß", "名"]
def someStrings := ["", "a", "\"", "\\", "\n\t\r", "é", "😀", "\u2028", "\x00\x1f\x7f", "*/", "//", "\\u0041", "'"]

def leafTy : R Ty := pick [T, .name "a.b.C", .name "U"]
partial def ty (n : Nat) : R Ty := do
  if n == 0 then leafTy else
  match ← upto 6 with
  | 0 => return .arr (← ty (n - 1))
  | 1 => return .app "G" ((← arg (n - 1)) :: (← few 2 (arg (n - 1))))
  | 2 => return .arr (← pick [int, long])
  | _ => leafTy
where arg (n : Nat) : R Ty := do
  match ← upto 6 with
  | 0 => return .any
  | 1 => return .sub (← ty n)
  | _ => ty n
def anyTy (n : Nat) : R Ty := do if ← chance 4 then pick [int, long, .name "boolean"] else ty n

def leaf : R E := do
  match ← upto 6 with
  | 0 => return .int (← upto 100)
  | 1 => return .str (← pick someStrings)
  | 2 => return .chr (Char.ofNat (← pick (chars.filter (· < 0x10000))))
  | 3 => return .int (← upto 100) true
  | _ => return .id (← pick ("true" :: "null" :: names))

partial def expr (n : Nat) : R E := do
  if n == 0 then leaf else
  let e : R E := expr (n - 1)
  match ← upto 14 with
  | 0 => return .un (← pick unOps) (← e)
  | 1 | 2 => return .bin (← pick usedOps) (← e) (← e)
  | 3 => return .cond (← e) (← e) (← e)
  | 4 => return .call (← if ← chance 2 then pure (.id (← pick names)) else pure (E.mem (← e) (← pick names))) (← few 3 e)
  | 5 => return .mem (← e) (← pick names)
  | 6 => return .idx (← e) (← e)
  | 7 => return .new (← pick ["C", "a.C"]) (← chance 2) (← few 3 e)
  | 8 => return .array (← if ← chance 2 then anyTy 0 else pure (Ty.arr (← anyTy 0))) (← e)
  | 9 => return .is (← e) (← ty 2) (← if ← chance 2 then pure none else some <$> pick names)
  | 10 => return .cast (← anyTy 2) (← e)
  | 11 => return .lambda (← pick names) (← e)
  | 12 => return .type (← pick [T, .name "a.b.C", int, .arr T])
  | _ => leaf

partial def stmt (n : Nat) : R S := do
  let e : R E := expr 3
  let body : R (List S) := if n == 0 then pure [] else few 3 (stmt (n - 1))
  match ← upto 13 with
  | 0 => return .decl (← pick names) (← anyTy 3) (← if ← chance 2 then pure none else some <$> e)
  | 1 => return .set (← pick [.id "y", .idx (← e) (← e), .mem (← e) "f"]) (← e)
  | 2 => return .ret (← e)
  | 3 => return .throw (← e)
  | 4 => return .run (.call (← if ← chance 2 then pure (.id (← pick names)) else pure (E.mem (← e) (← pick names))) (← few 3 e))
  | 5 => return .cont
  | 6 => return .block (← body)
  | 7 | 8 =>
    let q ← e
    let a ← body
    let b ← if ← chance 3 then (if n == 0 then pure [] else return [.ifS (← e) (← body) (← body)]) else body
    return .ifS q a b
  | 9 => return .whileS (← e) (← body)
  | 10 => return .forS (← anyTy 2) (← pick names) (← e) (← body)
  | _ =>
    let cs ← few 3 (do
      let t ← ty 2
      let c : Ast.Case ← if ← chance 2 then pure (.consts (["A"] ++ (← few 2 (pick ["B", "C"])))) else pure (.type (if arrayOfGeneric t then T else t) (← pick names))
      return (c, ← body))
    return .switch (← e) cs (← if ← chance 2 then some <$> body else pure none)

def random (seed count : Nat) (each : Trial → IO Unit) : IO Unit := do
  let mut g := mkStdGen seed
  for i in List.range count do
    let (b, g') := (do return (← stmt 2) :: (← few 2 (stmt 1)) : R (List S)).run g
    g := g'
    each { id := s!"random {i}", of := .body b }

/-! ## What has to be refused

Each would be read as another tree, or not at all, or means nothing. -/

def refused : List (String × Of) :=
  let st (s : S) : Of := .body [s]
  let val (e : E) : Of := .body [.ret e]
  let item (i : Item) : Of := .file (fileOf [i])
  let typed (t : Ty) : Of := st (.decl "y" t none)
  let m (f : Method → Method) : Of := item (.method (f { mods := "public static", gives := T, name := "f", body := [.ret a] }))
  let notPlaces : List (String × E) := [("true", .id "true"), ("false", .id "false"), ("null", .id "null"), ("this", .id "this"),
    ("a call", .call (.id "m") []), ("a sum", .bin "+" a b), ("a number", .int 1), ("a cast", .cast T a), ("a name that ends in true", .id "true.x")]
  let doc (l : String) : List (String × Of) :=
    [("a field's", item (.field [l] "private" T "x" none)), ("a method's", item (method [l])), ("an enum's", item (.enum [l] "E" ["A"])),
     ("a record's", item (.record [l] "public record" "R" [] [] [] [])), ("the file's", .file (fileOf [] [] [l])),
     ("the note above the file's", .file (fileOf [] [l]))].map fun (n, o) => (s!"{n} comment with {reprStr l}", o)
  (notPlaces.map fun (n, l) => (s!"{n} set", st (.set l a))) ++
  -- names
  ([("a name with a space", "a b"), ("a name that is empty", ""), ("a name with a prime beyond ASCII", "a′"), ("a symbol as a name", "😀"), ("a letter that isn't composed", "e\u0301"), ("a name that starts with a digit", "1a"),
    ("a name with a dollar", "a$")].flatMap fun (n, x) =>
    [(s!"{n}: a variable", val (.id x)), (s!"{n}: a field", val (.mem a x)), (s!"{n}: a type", typed (.name x)), (s!"{n}: declared", st (.decl x T none)),
     (s!"{n}: a method", m ({ · with name := x })), (s!"{n}: a parameter", m ({ · with params := [(x, T)] })), (s!"{n}: a package", .file { fileOf [] with package := x }),
     (s!"{n}: an import", .file { fileOf [] with imports := [x] }), (s!"{n}: a class", item (.enum [] x [])), (s!"{n}: a pattern's name", val (.is a T (some x))),
     (s!"{n}: a lambda's", val (.lambda x a))]) ++
  (keywords.flatMap fun w => [(s!"the word {w} declared", st (.decl w T none))] ++
    (if ["true", "false", "null", "this"].contains w then [] else [(s!"the word {w} as a value", val (.id w))]) ++
    (if ["int", "long", "boolean", "char"].contains w then [] else [(s!"the word {w} as a type", typed (.name w))])) ++
  [("a class called permits", item (.enum [] "permits" [])),
   ("a type called sealed", typed (.name "sealed")), ("a type of a path called permits", typed (.name "a.permits")), ("a new sealed", val (.new "sealed" false [])), ("a class called sealed", item (.record [] "public record" "sealed" [] [] [] [])),
   ("a class of a name's field", val (.id "a.class")),
   -- types where none can be
   ("any as a type", typed .any), ("a subtype as a type", typed (.sub T)), ("dots as a type", typed (.dots T)),
   ("an array of any", typed (.arr .any)), ("an array of a subtype", typed (.arr (.sub T))), ("any cast to", val (.cast .any a)),
   ("any asked", val (.is a .any none)), ("any as a case", st (.switch a [(.type .any "y", [])] none)), ("a subtype of any", typed (.app "C" [.sub .any])),
   ("a subtype of a subtype", typed (.app "C" [.sub (.sub T)])), ("dots as an argument", typed (.app "C" [.dots T])),
   ("an array of dots", typed (.arr (.dots T))), ("any as an element of an array that is made", val (.array .any a)),
   ("an array of a generic's class", val (.type (.app "C" [T]))), ("any's class", val (.type .any)),
   ("dots that a method gives", m ({ · with gives := .dots T })), ("dots before the last parameter", m ({ · with params := [("x", .dots T), ("y", T)] })),
   ("dots before the last field", item (.record [] "record" "R" [] [("x", .dots T), ("y", T)] [] [])),
   ("a cast to dots", val (.cast (.dots T) a)), ("a primitive as an argument", typed (.app "C" [int])), ("a primitive that is implemented", item (.record [] "record" "R" [] [] [int] [])),
   ("a primitive extended", item (.cls [] "public static final class" "K" [] (some int) [] [])),
   ("an array implemented", item (.record [] "record" "R" [] [] [.arr T] [])),
   ("generics of a primitive", typed (.app "int" [T])), ("any implemented", item (.record [] "record" "R" [] [] [.any] [])),
   ("a primitive asked", val (.is a int none)), ("a primitive as a case", st (.switch a [(.type int "y", [])] none)),
   ("an array of a generic as a case", st (.switch a [(.type (.arr gen) "y", [])] none)),
   ("a new primitive", val (.new "int" false [])),
   -- statements and expressions
   ("a call of a sum", val (.call (.bin "+" a b) [])), ("a call of a call", val (.call (.call (.id "m") []) [])), ("a call of true", val (.call (.id "true") [])),
   ("a call of this", val (.call (.id "this") [])), ("a call of null", val (.call (.id "null") [])),
   ("a name that is run", st (.run a)), ("a new object that is run", st (.run (.new "C" false []))), ("a case of no constant", st (.switch a [(.consts [], [])] none)),
   ("a number too great for an int", val (.int (2 ^ 31))), ("a number too great for a long", val (.int (2 ^ 64) true)),
   ("a character of two units", val (.chr '😀')), ("a unary operator that is none", val (.un "+" a)), ("an operator that is none", val (.bin "=>" a b)),
   ("the shift left", val (.bin "<<" a b)),
   -- members
   ("a constructor of another class", item (.ctor [] "public" "Q" (some []) [])),
   ("a record's constructor of another name", item (.record [] "record" "R" [] [] [] [.ctor [] "public" "Q" none []])),
   ("a short constructor of a class that is no record", item (.ctor [] "public" "P" none [])),
   ("modifiers that are none", m ({ · with mods := "public int" })), ("modifiers of two lines", m ({ · with mods := "public\nstatic" })),
   ("a modifier twice", m ({ · with mods := "public public" })),
   ("two accesses", m ({ · with mods := "public private" })),
   ("a field that says it is a class", item (.field [] "private class" T "x" none)),
   ("a record that says nothing of it", item (.record [] "public" "R" [] [] [] [])),
   ("a class that says it is a record", item (.cls [] "public record" "K" [] none [] [])),
   ("a note that is code", m ({ · with notes := ["int x;"] })), ("a note of another kind", m ({ · with notes := ["@Deprecated"] })),
   ("a note of two lines", m ({ · with notes := ["@Override\nint x;"] }))] ++
  doc "a\nb" ++ doc "a\rb" ++ doc "a\x00b" ++ [("a note above the file with a backslash", .file (fileOf [] ["\\u000a int x;"]))]

/-! ## Faults -/

/-- Faults that no text shows. -/
def harmless : List (String × String) :=
  [("escape: delete", "javac reads the character in the literal as itself"),
   ("escape: beyond ASCII", "javac reads the character in the literal as itself"),
   ("dropped: a comment's stars", "a line of a comment reads the same without its star")]

def faultyText (F : String) (o : Of) : String :=
  have : JavaFaulty.Fault := ⟨F⟩
  match o with
  | .body b => "\n".intercalate (b.flatMap JavaFaulty.sLines)
  | .file f => JavaFaulty.fileText f

def faults (seed : Nat) : IO Nat := do
  let rand ← IO.mkRef ([] : List Trial)
  random seed 400 fun k => rand.modify (k :: ·)
  let groups := [pairs, typeCases, lexical, numberCases, fileCases, ← rand.get]
  emit [("faults", strs JavaFaulty.faults), ("harmless", Json.mkObj (harmless.map fun (f, w) => (f, Json.str w)))]
  let mut n := 0
  for cases in groups do
    -- (of each part's trees, a fault is done with once it has some texts that differ)
    let mut seen : Std.HashMap String Nat := {}
    for k in cases do
      let real := text k.of
      unless faultyText "" k.of == real do throw <| IO.userError s!"JavaFaulty.lean writes {k.id} otherwise than JavaAst.lean does:\n{faultyText "" k.of}\n{real}"
      for f in JavaFaulty.faults do
        if seen.getD f 0 ≥ 20 then continue
        let t := faultyText f k.of
        if t != real then
          emit ([("fault", Json.str f), ("id", .str k.id)] ++ kind k.of ++ [("text", .str t), ("tree", tree k.of)])
          seen := seen.insert f (seen.getD f 0 + 1)
          n := n + 1
  return n

end PrinterTest.Java

open PrinterTest.Java in
def main (args : List String) : IO UInt32 := do
  let num (s : String) : IO Nat := match s.toNat? with | some n => pure n | none => throw <| IO.userError s!"not a number: {s}"
  let send (cases : List Trial) : IO Unit := do
    cases.forM fun k => emit (line k)
    done cases.length
  match args with
  | ["pairs"] => send pairs
  | ["types"] => send typeCases
  | ["files"] => send fileCases
  | ["lexical"] => send lexical
  | ["numbers"] => send numberCases
  | ["random", seed, count] =>
    random (← num seed) (← num count) fun k => emit (line k)
    done (← num count)
  -- (says by itself what it found: there is nothing for javac to read)
  | ["refused"] =>
    let taken := refused.filter fun (_, o) => (asFile o).odd.isEmpty
    for (n, o) in taken do IO.eprintln s!"{n}: not refused\n{text o}"
    -- (and what is written is not refused: the runtime, and every file of `files`)
    let wrongly := fileCases.filter fun k => !(asFile k.of).odd.isEmpty
    for k in wrongly do IO.eprintln s!"{k.id}: refused, {(asFile k.of).odd}"
    IO.eprintln s!"printer java refused: {refused.length} trees; {taken.length + wrongly.length} failures"
    return if taken.isEmpty && wrongly.isEmpty then 0 else 1
  | ["faults", seed] => done (← faults (← num seed))
  | _ => throw <| IO.userError "Java.lean pairs|types|files|lexical|numbers|random <seed> <count>|refused|faults <seed>"
  return 0
