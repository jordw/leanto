import Leanto.Backend.Go.GoRtTree
import Leanto.Backend.Go.GoSyntax
import tests.printer.Common
import tests.printer.GoFaulty
/-!
# Go's printer against Go's parser

`lean --run Go.lean <part> [<seed> <count>]` writes what go/check.go reads: for each tree, what the printer writes (a function's body, or a
whole file) and the tree's JSON. Nothing here reads text: leanto's reader has no part in it.

Parts: `pairs` (every constructor in every operand position of every other, and of every statement), `types`, `files` (declarations, and the
runtime), `lexical` and `numbers` (which are also run), `random`, `refused` (what `GoFile.odd` has to refuse, which nothing else sees), and
`faults` (the printer with one fault at a time, each of which has to be found).

Every tree here is one that Go has a text for, and the parser has to find it, whether `GoFile.odd` takes it or not: the runtime is printed from
trees that it wouldn't take.
-/
open Lean Leanto.Backend.Go Leanto.Backend.Go.Ast PrinterTest

namespace PrinterTest.Go

/-! ## The JSON of a tree, as go/check.go says it -/

def ja (l : List Json) : Json := .arr l.toArray
def strs (l : List String) : Json := ja (l.map .str)
def node (tag : String) (rest : List Json) : Json := ja (.str tag :: rest)
def opt {α} (f : α → Json) : Option α → Json | none => .null | some a => f a

/-- A type's text as go/types writes it. -/
partial def tstr : Ty → String
  | .app p as => ".".intercalate p ++ (if as.isEmpty then "" else s!"[{", ".intercalate (as.map tstr)}]")
  | .ptr t => "*" ++ tstr t
  | .slice t => "[]" ++ tstr t
  | .array n t => s!"[{n}]{tstr t}"
  | .dots t => "..." ++ tstr t
  | .func ps rs => s!"func({", ".intercalate (ps.map tstr)})" ++
    (match rs with | [] => "" | [t] => " " ++ tstr t | ts => s!" ({", ".intercalate (ts.map tstr)})")

def idj (x : String) : Json :=
  if x == "true" || x == "false" then node "bool" [.bool (x == "true")] else if x == "nil" then node "null" [] else node "id" [.str x]
def pathj : List String → Json
  | x :: xs => xs.foldl (fun e f => node "mem" [e, .str f]) (idj x)
  | [] => .null
def indexed (e : Json) : List Json → Json
  | [] => e | [i] => node "idx" [e, i] | is => node "idxs" [e, ja is]
/-- A type where an expression stands. -/
partial def tx : Ty → Json
  | .app p as => indexed (pathj p) (as.map tx)
  | .ptr t => node "*" [tx t]
  | t => node "type" [.str (tstr t)]

partial def ej : E → Json
  | .name p ts => indexed (pathj p) (ts.map tx)
  | .int n => node "num" [.str (toString n)]
  | .chr n => node "chr" [.str (toString n)]
  | .str s => node "str" [.str s]
  | .un o e => if o == "-" then node "neg" [ej e] else if o == "!" then node "not" [ej e] else node o [ej e]
  | .bin o a b => node "bin" [.str o, ej a, ej b]
  | .call f es dots =>
    let as := es.map ej
    let as := match dots, as.getLast? with | true, some a => as.dropLast ++ [node "dots" [a]] | _, _ => as
    node "call" [ej f, ja as]
  | .conv t e => node "call" [tx t, ja [ej e]]
  | .type t => tx t
  | .mem e f => node "mem" [ej e, .str f]
  | .idx e i => node "idx" [ej e, ej i]
  | .slice e i j none => node "slice" [ej e, opt ej i, opt ej j]
  | .slice e i j k => node "slice3" [ej e, opt ej i, opt ej j, opt ej k]
  | .lit t fs => node "obj" [.str (tstr t), ja (fs.map fun (f, e) => ja [if f.isEmpty then .null else .str f, ej e])]
  | .is e t => node "cast" [.str (tstr t), ej e]
def es' (es : List E) : Json := ja (es.map ej)

/-- What `=` gives to: a variable, an element or a field of one, and any other is `assign`. -/
def setj (ls es : List E) : Json :=
  let other := node "assign" [.str "=", es' ls, es' es]
  match ls, es with
  | [l], [e] =>
    match l with
    | .name [x] [] => node "set" [.str x, ej e]
    | .name [x, f] [] => node "setF" [.str x, .str f, ej e]
    | .name [x] [t] => node "setAt" [.str x, tx t, ej e]
    | .idx (.name [x] []) i => node "setAt" [.str x, ej i, ej e]
    | .mem (.name [x] []) f => node "setF" [.str x, .str f, ej e]
    | _ => other
  | _, _ => other

partial def sj (s : S) : Json :=
  let body (b : List S) : Json := ja (b.map sj)
  match s with
  | .decl xs es => node "define" [strs xs, es' es]
  | .var [x] t e => node "var" [.str x, .str (tstr t), opt ej e]
  | .var xs t e => node "vars" [strs xs, .str (tstr t), es' e.toList]
  | .set ls es => setj ls es
  | .setOp o l e => node "assign" [.str (o ++ "="), ja [ej l], ja [ej e]]
  | .inc o l => node "inc" [.str (o ++ o), ej l]
  | .ret es => node "return" (es.map ej)
  | .run e => node "expr" [ej e]
  | .brk => node "break" []
  | .cont => node "continue" []
  | .block b => node "block" [body b]
  | .ifS i q a b =>
    let no : Json := match b with | [] => .null | [s@(.ifS ..)] => ja [sj s] | b => body b
    match i with
    | some i => node "ifInit" [sj i, ej q, body a, no]
    | none => node "if" [ej q, body a, no]
  | .forS none none none b => node "while" [body b]
  | .forS none (some q) none b => node "while" [ej q, body b]
  | .forS i q p b => node "for" [opt sj i, opt ej q, opt sj p, body b]
  | .range i x e b => node "range" [idj i, if x.isEmpty then .null else idj x, ej e, body b]
  | .switch e cs d => node "switch" [opt ej e, ja (cs.map fun (ls, b) => ja [es' ls, body b]), opt body d]
  | .typeSwitch y e cs d =>
    node "typeswitch" [opt .str y, ej e, ja (cs.map fun (ts, b) => ja [strs (ts.map tstr), body b]), opt body d]
def bj (b : List S) : Json := ja (b.map sj)

/-- The words of a comment: without the spaces before a line, and without the mark of a list. -/
def words (ls : List String) : Json :=
  let bare (l : String) : List Char := l.toList.dropWhile fun c => c == ' ' || c == '\t'
  strs (ls.filterMap fun l =>
    let l := match bare l with
      | c :: ' ' :: rest => if ['*', '-', '+'].contains c then rest.dropWhile (· == ' ') else bare l
      | _ => bare l
    if l.isEmpty then none else some (String.ofList l))

def paramj (p : String × Ty) : Json := ja [if p.1.isEmpty then .null else .str p.1, .str (tstr p.2)]
def declj : Item → List Json
  | .struct d n gs fs => [node "struct" [words d, .str n, strs gs, ja (fs.map fun f => ja [words f.doc, .str f.name, .str (tstr f.type)])]]
  | .enum d n cs =>
    let const (c : String) (first : Bool) : Json := ja [.str c, if first then .str n else .null, if first then idj "iota" else .null]
    [node "type" [words d, .str n, .str (Ast.enumType cs)],
     node "consts" [ja [], ja (match cs with | c :: cs => const c true :: cs.map (const · false) | [] => [])]]
  | .iface d n gs m => [node "iface" [words d, .str n, strs gs, ja [ja [.str m, strs gs]]]]
  | .const d n e => [node "const" [words d, .str n, ej e]]
  | .var d n t => [node "var" [words d, .str n, .str (tstr t)]]
  | .fn f => [node "func" [words f.doc, opt paramj f.recv, .str f.name, strs f.generics, ja (f.params.map paramj),
      strs (f.rets.map tstr), bj f.body]]
def filej (package : String) (imports : List (String × String)) (items : List Item) : Json :=
  node "file" [.str package, ja (imports.map fun (a, p) => strs [a, p]), ja (items.flatMap declj)]

/-! ## Trees and their lines -/

inductive Of where
  | body (b : List S)
  | file (f : GoFile)
  /-- one of the runtime's files, which has more in it than a generated one -/
  | runtime (imports : List String) (items : List Item)
  deriving Inhabited

structure Case where
  id : String
  of : Of
  /-- the value that running it has to give -/
  run : Option Json := none
  deriving Inhabited

/-- A tree as a file, to ask `GoFile.odd` of it. -/
def asFile : Of → GoFile
  | .body b => { items := [.fn { name := "f", params := [("x", .name "T")], rets := [.name "T"], body := b }] }
  | .file f => f
  | .runtime imports items => { package := "rt", imports := imports.map ("", ·), items }

def written : List S → String := fun b => "\n".intercalate (b.flatMap S.lines)
def header : List String := ["// Code generated by leanto. DO NOT EDIT.", "", "// Package rt is the runtime."]
def text : Of → String
  | .body b => written b
  | .file f => f.text
  | .runtime imports items => Ast.file header "rt" (imports.map ("", ·)) items
def tree : Of → Json
  | .body b => bj b
  | .file f =>
    let rt := if (namesOf f.items).paths.any (·.head? == some "rt") then [("", f.rt)] else []
    filej f.package (f.imports ++ rt) f.items
  | .runtime imports items => filej "rt" (imports.map ("", ·)) items
def kind : Of → List (String × Json) | .body _ => [] | _ => [("kind", "file")]

def line (k : Case) : List (String × Json) :=
  [("id", Json.str k.id)] ++ kind k.of ++ [("text", .str (text k.of)), ("tree", tree k.of)] ++
  (match k.run with | some v => [("value", v)] | none => [])

/-! ## Every pair -/

def a : E := .id "a"
def b : E := .id "b"
def c : E := .id "c"
def d : E := .id "d"
def T : Ty := .name "T"
def rtList (t : Ty) : Ty := .app ["rt", "List"] [t]

/-- Types of every constructor that can be where a type is. (`dots` is of a last parameter only.) -/
def types : List (String × Ty) :=
  [("name", T), ("qualified", .app ["p", "T"] []), ("generic", .app ["T"] [.name "A"]), ("generic of two", .app ["p", "T"] [.name "A", .name "B"]),
   ("pointer", .ptr T), ("pointer to a pointer", .ptr (.ptr T)), ("slice", .slice T), ("slice of pointers", .slice (.ptr T)),
   ("array", .array 3 T), ("func", .func [] []), ("func of one", .func [T] []), ("func with a result", .func [] [T]),
   ("func with two results", .func [T, T] [T, T]), ("func that gives a func", .func [] [.func [] []]),
   ("func that gives a func with a result", .func [] [.func [] [T]]), ("func of dots", .func [.dots T] []),
   ("slice of funcs", .slice (.func [] [])), ("slice of funcs with a result", .slice (.func [] [T])), ("pointer to a func", .ptr (.func [] [])),
   ("array of funcs", .array 2 (.func [T] [])), ("slice of funcs that give funcs", .slice (.func [] [.func [] []])),
   ("slice of funcs that give two", .slice (.func [] [T, T])), ("slice of funcs that give a slice of funcs", .slice (.func [] [.slice (.func [] [])])),
   ("pointer to a generic", .ptr (.app ["T"] [.slice (.func [] [])]))]

/-- One of every constructor that can stand anywhere, with every operator. -/
def binOps : List String := ["||", "&&", "==", "!=", "<", "<=", ">", ">=", "+", "-", "|", "^", "*", "/", "%", "<<", ">>", "&", "&^"]
def unOps : List String := ["!", "-", "*", "&", "^"]
def children : List (String × E) :=
  [("name", a), ("true", .id "true"), ("false", .id "false"), ("nil", .id "nil"), ("qualified", .name ["p", "a"] []),
   ("with a type", .name ["rt", "F"] [T]), ("with types", .name ["rt", "F"] [.ptr T, .slice T, .func [] []]),
   ("int", .int 5), ("chr", .chr 97), ("str", .str "s"), ("negated int", .un "-" (.int 5)), ("sum with an int", .bin "+" b (.int 5)),
   ("pointer to a literal", .un "&" (.lit T []))] ++
  unOps.map (fun o => (s!"un {o}", E.un o b)) ++
  binOps.map (fun o => (s!"bin {o}", E.bin o b c)) ++
  [("call", .call b [c] false), ("call none", .call b [] false), ("call of two", .call b [c, d] false), ("call dots", .call b [c] true),
   ("conv", .conv T b), ("conv generic", .conv (.app ["T"] [T]) b), ("conv pointer", .conv (.ptr T) b), ("conv slice", .conv (.slice T) b),
   ("conv func", .conv (.func [] []) b), ("conv array", .conv (.array 2 T) b),
   ("conv slice of funcs", .conv (.slice (.func [] [])) b), ("conv slice of funcs that give funcs", .conv (.slice (.func [] [.func [] []])) b),
   ("conv slice of pointers to funcs", .conv (.slice (.ptr (.func [] []))) b),
   ("mem", .mem b "g"), ("idx", .idx b c), ("slice", .slice b (some c) (some d) none), ("slice from", .slice b (some c) none none),
   ("slice to", .slice b none (some d) none), ("slice all", .slice b none none none), ("slice of three", .slice b (some c) (some d) (some a)),
   ("slice of two of three", .slice b none (some c) (some d)),
   ("lit", .lit T [("f", b)]), ("lit empty", .lit T []), ("lit positional", .lit T [("", b)]), ("lit of two", .lit (.app ["p", "T"] []) [("f", b), ("g", c)]),
   ("lit generic", .lit (.app ["T"] [T]) []), ("lit slice", .lit (.slice T) [("", b)]), ("lit array", .lit (.array 2 T) []),
   ("lit of funcs", .lit (.slice (.func [] [])) []),
   ("is", .is b T), ("is pointer", .is b (.ptr T)), ("is func", .is b (.func [] []))]

/-- Every operand position of every constructor. -/
def places : List (String × (E → E)) :=
  unOps.map (fun o => (s!"un {o}", fun x => E.un o x)) ++
  binOps.flatMap (fun o => [(s!"left of {o}", (E.bin o · d)), (s!"right of {o}", (E.bin o d ·))]) ++
  [("callee", (.call · [d] false)), ("argument", (.call d [·] false)), ("first argument", (.call d [·, c] false)),
   ("second argument", (.call d [c, ·] false)), ("dots", (.call d [·] true)), ("converted", (.conv T ·)), ("converted to a pointer", (.conv (.ptr T) ·)),
   ("member", (.mem · "f")), ("indexed", (.idx · d)), ("index", (.idx d ·)),
   ("sliced", (.slice · (some c) none none)), ("low", (fun x => .slice d (some x) (some c) none)), ("high", (fun x => .slice d (some c) (some x) none)),
   ("max", (fun x => .slice d none (some c) (some x))), ("field", fun x => .lit T [("f", x)]), ("element", fun x => .lit (.slice T) [("", x)]),
   ("second field", fun x => .lit T [("g", c), ("f", x)]), ("asserted", (.is · T))]

/-- What a statement can be before a `;`. -/
def simple (x : E) : List (String × S) :=
  [("define", .decl ["y"] [x]), ("define two", .decl ["y", "z"] [x, x]), ("set", .set [.id "y"] [x]), ("set two", .set [.id "y", .id "z"] [x, x]),
   ("add to", .setOp "+" (.id "y") x), ("inc", .inc "+" (.idx (.id "y") x)), ("run", .run (.call b [x] false))]

/-- Every position of an expression in a statement. -/
def statementPlaces : List (String × (E → List S)) :=
  (List.range (simple a).length).map (fun i => ((simple a)[i]!.1, fun x => [((simple x)[i]!).2])) ++
  [("var", fun x => [.var ["y"] T (some x)]), ("var two", fun x => [.var ["y", "z"] T (some x)]),
   ("return", fun x => [.ret [x]]), ("return two", fun x => [.ret [x, x]]), ("expression", fun x => [.run x]),
   ("if", fun x => [.ifS none x [.cont] []]), ("if with else", fun x => [.ifS none x [.cont] [.brk]]),
   ("else if", fun x => [.ifS none a [.cont] [.ifS none x [.brk] []]]),
   ("if after init", fun x => [.ifS (some (.decl ["y"] [a])) x [.cont] []]),
   ("if after init of", fun x => [.ifS (some (.decl ["y"] [x])) a [.cont] []]),
   ("if after set", fun x => [.ifS (some (.set [.id "y"] [x])) a [] []]),
   ("if after run", fun x => [.ifS (some (.run x)) a [] []]),
   ("while", fun x => [.forS none (some x) none [.cont]]),
   ("for init", fun x => [.forS (some (.decl ["i"] [x])) (some a) (some (.inc "+" (.id "i"))) []]),
   ("for condition", fun x => [.forS (some (.decl ["i"] [a])) (some x) (some (.inc "+" (.id "i"))) []]),
   ("for condition alone", fun x => [.forS none (some x) (some (.inc "+" (.id "i"))) []]),
   ("for post", fun x => [.forS none (some a) (some (.set [.id "i"] [x])) [.cont]]),
   ("for post added", fun x => [.forS none none (some (.setOp "+" (.id "i") x)) []]),
   ("range", fun x => [.range "i" "" x [.cont]]), ("range of two", fun x => [.range "_" "y" x []]),
   ("switch tag", fun x => [.switch (some x) [([a], [.cont])] (some [.brk])]),
   ("case", fun x => [.switch (some a) [([x], [.cont])] none]), ("second label", fun x => [.switch none [([a, x], [])] (some [])]),
   ("typeswitch", fun x => [.typeSwitch (some "y") x [([T], [.cont])] (some [.brk])]),
   ("typeswitch with no name", fun x => [.typeSwitch none x [([T, .ptr T], [])] none]),
   ("in a block", fun x => [.block [.block [], .run x]]),
   ("set element", fun x => [.set [.idx (.id "y") a] [x]]), ("set at", fun x => [.set [.idx (.id "y") x] [a]]),
   ("set field", fun x => [.set [.mem (.id "y") "f"] [x]]), ("set field of", fun x => [.set [.mem x "f"] [a]]),
   ("set pointed", fun x => [.set [.un "*" x] [a]])]

/-- Statements of every constructor, each of which has to be what it is wherever it stands. -/
def statements : List (String × S) :=
  simple (.lit T []) ++
  [("define pointer to a literal", .decl ["y"] [.un "&" (.lit T [])]), ("var", .var ["y"] (.func [] []) none),
   ("var of a func", .var ["y"] (.func [] []) (some a)), ("set blank", .set [.id "_"] [a]), ("subtract", .setOp "-" (.un "*" a) b),
   ("and-not to", .setOp "&^" a b), ("shift", .setOp "<<" a b), ("dec", .inc "-" (.un "*" a)), ("return nothing", .ret []),
   ("return two", .ret [a, b]), ("panic", .run (.call (.id "panic") [.str "s"] false)), ("break", .brk), ("continue", .cont),
   ("block", .block [.ret [a]]), ("empty block", .block []), ("if", .ifS none a [.ret [a]] []), ("if empty", .ifS none a [] []),
   ("if else", .ifS none a [] [.cont]), ("else if", .ifS none a [] [.ifS none b [] [.cont]]),
   ("else if after init", .ifS none a [] [.ifS (some (.decl ["y", "ok"] [.is a T])) (.id "ok") [] []]),
   ("else with an if and more", .ifS none a [] [.ifS none b [] [], .cont]), ("if ok", .ifS (some (.decl ["y", "ok"] [.is a T])) (.id "ok") [] []),
   ("loop", .forS none none none [.brk]), ("while", .forS none (some a) none []), ("for", .forS (some (.decl ["i"] [.int 0])) (some (.bin "<" (.id "i") b)) (some (.inc "+" (.id "i"))) []),
   ("for with init only", .forS (some (.decl ["i"] [a])) none none []), ("for with post only", .forS none none (some (.inc "+" a)) []),
   ("range", .range "i" "" a []), ("switch", .switch (some a) [([b], [.ret [a]]), ([c, d], [])] (some [.brk])),
   ("switch of nothing", .switch none [] none), ("switch of default only", .switch (some a) [] (some [])),
   ("typeswitch", .typeSwitch (some "y") a (types.map fun (_, t) => ([t], [])) (some []))]

def followers : List (String × List S) :=
  [("nothing", []), ("a deref", [.set [.un "*" a] [b]]), ("a call in parentheses", [.run (.call (.conv (.ptr T) a) [] false)]),
   ("a literal", [.run (.call (.mem (.lit (.slice T) []) "f") [] false)]), ("a block", [.block []]), ("a negation", [.run (.un "-" a)])]

def pairs : List Case :=
  (places.flatMap fun (pn, p) => children.map fun (cn, x) => { id := s!"{cn} as {pn}", of := .body [.ret [p x]] }) ++
  (statementPlaces.flatMap fun (pn, p) => children.map fun (cn, x) => { id := s!"{cn} in {pn}", of := .body (p x) }) ++
  (statements.flatMap fun (sn, s) => followers.map fun (fn, f) => { id := s!"{sn} before {fn}", of := .body (s :: f) }) ++
  (statements.map fun (sn, s) => { id := s!"{sn} inside", of := .body [.ifS none a [s] [.forS none none none [s]]] }) ++
  -- (a type as an argument, as `make` and `new` take it)
  (types.map fun (tn, t) => { id := s!"{tn} as an argument", of := .body [.run (.call (.id "make") [.type t, a] false)] })

/-- Every type where a type is, and in every type that has one. -/
def typeCases : List Case :=
  let wraps : List (String × (Ty → Ty)) :=
    [("alone", id), ("pointer to", .ptr), ("slice of", .slice), ("array of", .array 2), ("argument of", fun t => .app ["T"] [t]),
     ("second argument of", fun t => .app ["p", "T"] [T, t]), ("parameter of", fun t => .func [t, T] []), ("result of", fun t => .func [] [t]),
     ("second result of", fun t => .func [] [T, t]), ("first result of", fun t => .func [] [t, T])]
  wraps.flatMap fun (wn, w) => types.flatMap fun (tn, t) =>
    let t := w t
    let as (n : String) (b : List S) : Case := { id := s!"{wn} {tn}: {n}", of := .body b }
    [as "var" [.var ["y"] t none], as "var with a value" [.var ["y"] t (some a)], as "conversion" [.ret [.conv t a]],
     as "assertion" [.ret [.is a t]], as "case" [.typeSwitch none a [([t, T], [.cont])] none], as "literal" [.ret [.lit (.slice t) []]],
     as "type argument" [.ret [.call (.name ["rt", "F"] [t]) [] false]], as "in a condition" [.ifS none (.bin "==" (.conv t a) b) [] []]]

/-! ## Lexical boundaries, and numbers -/

def strV (s : String) : Json := Json.mkObj [("str", codes s)]
def numV (n : Int) : Json := Json.mkObj [("num", toString n)]

/-- Words that Go has a use for, which aren't keywords: names like others. -/
def usable : List String := ["a", "x1", "_y", "Z", "any", "len", "make", "new", "int", "iota", "string", "error", "rt", "init", "main", "min"]

def lexical : List Case :=
  (strings.map fun s => { id := s!"the string {reprStr s}", of := .body [.ret [.str s]], run := some (strV s) }) ++
  (chars.map fun n => { id := s!"the character {n}", of := .body [.ret [.chr n]], run := some (numV n) }) ++
  (usable.map fun x => { id := s!"the name {x}", of := .body [.decl [x] [a], .ret [.name [x] [], .mem a x, .lit T [(x, a)]]] }) ++
  (letters.map fun xs => { id := s!"the letters from {xs.headD ""}", of := .body [.ret (xs.map fun x => .name [x] [])] })

def numberCases : List Case :=
  numbers.map fun n =>
    let e : E := if n < 0 then .un "-" (.int n.natAbs) else .int n.toNat
    { id := s!"the number {n}", of := .body [.ret [e]], run := if -(2 ^ 63 : Int) ≤ n && n < 2 ^ 63 then some (numV n) else none }

/-! ## Whole files -/

def docLines : List (List String) :=
  [[], ["One line."], ["Two", "lines."], [""], ["a", "", "b"], ["  indented", "more"], ["text", "    code := 1", "    more", "text"],
   ["* item", "  more of it", "- other", "+ third"], ["list:", "- a", "", "after"], ["\ttab"], ["go:build ignore"], ["+build ignore"],
   ["line f.go:1"], ["/* not closed"], ["*/"], ["é 😀 \u2028"], ["a // b"], ["export x"], ["  * nested"]]

def fn (name : String) (body : List S) : Ast.Fn := { name, params := [("x", T)], rets := [T], body }

def someItems : List (String × Item) :=
  let x : Field := { name := "X", type := T }
  [("struct", .struct [] "S" [] [x]), ("empty struct", .struct [] "S" [] []), ("generic struct", .struct [] "S" ["A", "B"] [x, { name := "Longer", type := .name "A" }]),
   ("struct with documented fields", .struct ["S."] "S" [] [x, { doc := ["Y."], name := "Y", type := .slice T }, { name := "Z", type := .func [] [] }]),
   ("enum", .enum [] "E" ["A", "B", "C"]), ("enum of one", .enum ["E."] "E" ["A"]),
   ("iface", .iface [] "I" [] "is"), ("generic iface", .iface [] "I" ["A", "B"] "is"),
   ("const", .const [] "k" (.lit (.slice T) [("", a)])), ("var", .var [] "v" (.func [] [])),
   ("function", .fn (fn "f" [.ret [.id "x"]])), ("function of nothing", .fn { name := "f", params := [], rets := [], body := [] }),
   ("generic function", .fn { name := "f", generics := ["A", "B"], params := [("x", .name "A"), ("y", .dots (.name "B"))], rets := [.name "A", .name "B"], body := [.ret [.id "x", .id "y"]] }),
   ("function with a func result", .fn { name := "f", params := [], rets := [.func [] []], body := [] }),
   ("method", .fn { recv := some ("", .app ["S"] [.name "A"]), name := "is", params := [("", .name "A"), ("", .name "B")], rets := [], body := [] }),
   ("method of a pointer", .fn { recv := some ("s", .ptr (.name "S")), name := "m", params := [("x", T)], rets := [T], body := [.ret [.id "s"]] }),
   ("method of no parameters", .fn { recv := some ("", .name "S"), name := "is", params := [], rets := [], body := [] })] ++
  (List.range docLines.length).flatMap fun i =>
    let doc := docLines[i]!
    [(s!"doc {i} of a struct", .struct doc "S" [] [{ x with doc }]), (s!"doc {i} of an enum", .enum doc "E" ["A"]),
     (s!"doc {i} of an iface", .iface doc "I" [] "is"), (s!"doc {i} of a function", .fn { fn "f" [.ret [.id "x"]] with doc })]

/-- A file that names other packages: the runtime's, and two models'. -/
def imported : GoFile :=
  let call : E := .call (.name ["rt", "F"] []) [.name ["num", "G"] [], .name ["o", "H"] []] false
  { package := "cart", rt := "example.com/a\"b/rt", imports := [("num", "leanto/num"), ("o", "leanto/other")], items := [.fn (fn "f" [.ret [call]])] }

def fileCases : List Case :=
  (someItems.map fun (n, i) => { id := n, of := .file { items := [i] } }) ++
  (someItems.flatMap fun (n, i) => [("a struct", .struct ["S."] "S" [] []), ("a function", .fn (fn "g" [.ret [.id "x"]]))].map fun (m, j) =>
    { id := s!"{n} before {m}", of := .file { items := [i, j] } }) ++
  [{ id := "no items", of := .file {} },
   { id := "imports", of := .file imported },
   { id := "runtime: rt.go", of := .runtime ["reflect", "sync/atomic", "unicode/utf8", "unsafe", "weak"] rtItems },
   { id := "runtime: num.go", of := .runtime ["fmt", "math", "math/big", "math/bits", "slices", "strconv", "unsafe"] numItems },
   { id := "runtime: chars.go", of := .runtime ["errors", "unicode/utf8"] charsItems }] ++
  (numItems ++ rtItems ++ charsItems).zipIdx.map fun (i, n) => { id := s!"runtime item {n}", of := .runtime [] [i] }

/-! ## Random trees -/

def names := ["a", "b", "x1", "_y", "head", "len", "int", "rt", "ok", "é", "Maß", "名"]
def someStrings := ["", "a", "\"", "\\", "\n\t\r", "é", "😀", "\u2028", "\x01\x1f\x7f", "*/", "//", "\\u0041", "`", "'"]

def leafTy : R Ty := pick [T, .name "A", .app ["p", "T"] []]
partial def ty (n : Nat) : R Ty := do
  if n == 0 then leafTy else
  match ← upto 8 with
  | 0 => return .ptr (← ty (n - 1))
  | 1 => return .slice (← ty (n - 1))
  | 2 => return .array (← upto 4) (← ty (n - 1))
  | 3 => return .func (← few 3 (ty (n - 1))) (← few 3 (ty (n - 1)))
  | 4 => return .app ["T"] ((← ty (n - 1)) :: (← few 2 (ty (n - 1))))
  | _ => leafTy

def leaf : R E := do
  match ← upto 5 with
  | 0 => return .int (← upto 100)
  | 1 => return .str (← pick someStrings)
  | 2 => return .chr (← pick chars)
  | 3 => return .name [← pick names] []
  | _ => return .id (← pick ("true" :: "nil" :: names))

partial def expr (n : Nat) : R E := do
  if n == 0 then leaf else
  let e : R E := expr (n - 1)
  let maybe : R (Option E) := do if ← chance 2 then return none else return some (← e)
  match ← upto 14 with
  | 0 => return .un (← pick unOps) (← e)
  | 1 => return .bin (← pick binOps) (← e) (← e)
  | 2 => return .bin (← pick binOps) (← e) (← e)
  | 3 =>
    let es ← few 3 e
    return .call (← e) es (!es.isEmpty && (← chance 4))
  | 4 => return .conv (← ty 2) (← e)
  | 5 => return .mem (← e) (← pick names)
  | 6 => return .idx (← e) (← e)
  | 7 =>
    let i ← maybe
    let j ← maybe
    let k ← if j.isSome && (← chance 3) then some <$> e else pure none
    return .slice (← e) i j k
  | 8 => return .lit (.app [← pick ["T", "A"]] []) (← few 3 (do return (← pick ("" :: names), ← e)))
  | 9 => return .lit (.slice (← ty 2)) (← few 3 (do return ("", ← e)))
  | 10 => return .is (← e) (← ty 2)
  | 11 => return .name ["rt", "F"] ((← ty 2) :: (← few 2 (ty 1)))
  | _ => leaf

partial def stmt (n : Nat) : R S := do
  let e : R E := expr 3
  let body : R (List S) := if n == 0 then pure [] else few 3 (stmt (n - 1))
  let simpleS : R S := do pick ((simple (← e)).map (·.2))
  match ← upto 16 with
  | 0 => simpleS
  | 1 => return .var [← pick names] (← ty 3) (← if ← chance 2 then pure none else some <$> e)
  | 2 => return .set [← pick [.id "y", .idx (.id "y") (← e), .mem (← e) "f", .un "*" (← e)]] [← e]
  | 3 => return .setOp (← pick ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "&^"]) (.id "y") (← e)
  | 4 => return .ret (← few 3 e)
  | 5 => pick [.brk, .cont]
  | 6 => return .block (← body)
  | 7 | 8 =>
    let i ← if ← chance 3 then some <$> simpleS else pure none
    let q ← e
    let a ← body
    let b ← if ← chance 3 then (if n == 0 then pure [] else do
        let i ← if ← chance 2 then some <$> simpleS else pure none
        return [.ifS i (← e) (← body) (← body)])
      else body
    return .ifS i q a b
  | 9 =>
    let i ← if ← chance 2 then some <$> simpleS else pure none
    let q ← if ← chance 3 then pure none else some <$> e
    let p ← if ← chance 2 then some <$> pick ((simple (← e)).filterMap fun (k, s) => if k.startsWith "define" then none else some s) else pure none
    return .forS i q p (← body)
  | 10 => return .range (← pick ["i", "_"]) (← pick ["", "y"]) (← e) (← body)
  | 11 | 12 =>
    let tag ← if ← chance 4 then pure none else some <$> e
    let cs ← few 3 (do return ((← e) :: (← few 2 e), ← body))
    return .switch tag cs (← if ← chance 2 then some <$> body else pure none)
  | 13 =>
    let y ← if ← chance 2 then pure none else some <$> pick names
    let cs ← few 3 (do return ((← ty 2) :: (← few 2 (ty 2)), ← body))
    return .typeSwitch y (← e) cs (← if ← chance 2 then some <$> body else pure none)
  | _ => return .run (← e)

def random (seed count : Nat) (each : Case → IO Unit) : IO Unit := do
  let mut g := mkStdGen seed
  for i in List.range count do
    let (b, g') := (do return (← stmt 2) :: (← few 2 (stmt 1)) : R (List S)).run g
    g := g'
    each { id := s!"random {i}", of := .body b }

/-! ## What has to be refused

Each would be read as another tree, or not at all, or means nothing. -/

def refused : List (String × Of) :=
  let st (s : S) : Of := .body [s]
  let val (e : E) : Of := .body [.ret [e]]
  let item (i : Item) : Of := .file { items := [i] }
  let method (recv : Ty) (params : List (String × Ty)) : Of := item (.fn { recv := some ("", recv), name := "is", params, rets := [], body := [] })
  let S' := Ty.name "S"
  let doc (l : String) : List (String × Of) :=
    [("a struct's", item (.struct [l] "S" [] [])), ("a field's", item (.struct [] "S" [] [{ doc := [l], name := "X", type := T }])),
     ("an enum's", item (.enum [l] "E" ["A"])), ("an iface's", item (.iface [l] "I" [] "is")),
     ("a function's", item (.fn { fn "f" [.ret [.id "x"]] with doc := [l] }))].map fun (n, o) => (s!"{n} comment with {reprStr l}", o)
  [("a literal of a pointer", val (.lit (.ptr T) [])), ("a literal of a func", val (.lit (.func [] []) [])),
   ("a literal before a block of if", st (.ifS none (.lit T []) [] [])), ("a pointer to one before a block of if", st (.ifS none (.un "&" (.lit T [])) [] [])),
   ("a literal before a block of switch", st (.switch (some (.lit T [])) [([a], [])] (some []))),
   ("a case of no label", st (.switch (some a) [([], [])] (some []))), ("a case of no type", st (.typeSwitch none a [([], [])] (some []))),
   ("dots of no argument", val (.call a [] true)), ("a panic of dots of nothing", st (.run (.call (.id "panic") [] true))),
   ("a blank declared", st (.decl ["_"] [a])),
   ("a method's parameter that is a word", method S' [("func", T)]), ("a method's parameter that is no name", method S' [("a b", T)]),
   ("a method with some parameters named", method S' [("a", T), ("", T)]),
   ("a method of a slice", method (.slice S') []), ("a method of a func", method (.func [] []) []),
   ("a method of a pointer to a pointer", method (.ptr (.ptr S')) []),
   ("a comment with a byte order mark", item (.struct ["a\uFEFFb"] "S" [] []))] ++
  doc "a\nb" ++ doc "a\rb" ++ doc "a\x00b" ++ doc "a\uFEFF" ++
  -- what only the runtime has
  [("an assigning operator", st (.setOp "+" a b)), ("an increment", st (.inc "+" a)), ("a break", st .brk),
   ("a while", st (.forS none (some a) none [])), ("a range", st (.range "i" "" a [])), ("a slice", val (.slice a none none none)),
   ("a type where a value is", val (.type (.slice T))), ("an array", st (.var ["y"] (.array 2 T) none)), ("dots as a type", st (.var ["y"] (.dots T) none)),
   ("a constant", item (.const [] "k" (.int 1))), ("a variable", item (.var [] "v" T)), ("an enum of nothing", item (.enum [] "E" [])),
   ("a method that does something", item (.fn { recv := some ("s", S'), name := "m", params := [], rets := [], body := [.ret []] })),
   ("a function of type parameters", item (.fn { fn "f" [.ret [.id "x"]] with generics := ["A"] })),
   ("a return of nothing", st (.ret [])), ("a conversion to a pointer", val (.conv (.ptr T) a))] ++
  -- names
  ([("a name that is a word", "func"), ("a name with a space", "a b"), ("a name that is empty", ""), ("a name with a prime beyond ASCII", "a′"), ("a symbol as a name", "😀"), ("a letter that isn't composed", "e\u0301"),
    ("a name that starts with a digit", "1a"), ("the blank as a value", "_")].flatMap fun (n, x) =>
    [(s!"{n}: a variable", val (.id x)), (s!"{n}: a field", val (.mem a x)), (s!"{n}: a type", st (.var ["y"] (.name x) none)),
     (s!"{n}: a parameter", item (.fn { name := "f", params := [(x, T)], rets := [T], body := [.ret [a]] })),
     (s!"{n}: a function", item (.fn (fn x [.ret [a]]))), (s!"{n}: a package", .file { package := x })]) ++
  (keywords.map fun w => (s!"the word {w} declared", st (.decl [w] [a]))) ++
  [("a package that isn't imported", val (.name ["p", "a"] [])), ("a name of three parts", val (.name ["rt", "a", "b"] [])),
   ("types of what isn't the runtime's", val (.name ["f"] [T])), ("a character that is none", val (.chr 0xD800)),
   ("a unary operator that is none", val (.un "+" a)), ("an operator that is none", val (.bin "=>" a b))]

/-! ## Faults -/

/-- Faults that no text shows. -/
def harmless : List (String × String) :=
  [("escape: delete", "Go reads the character in the literal as itself")]

def faultyText (F : String) (o : Of) : String :=
  have : GoFaulty.Fault := ⟨F⟩
  match o with
  | .body b => "\n".intercalate (b.flatMap GoFaulty.sLines)
  | .file f =>
    let rt := if (namesOf f.items).paths.any (·.head? == some "rt") then [("", f.rt)] else []
    GoFaulty.file ["// Code generated by leanto. DO NOT EDIT.", "", s!"// Package {f.package} is generated by leanto from Lean."] f.package (f.imports ++ rt) f.items
  | .runtime imports items => GoFaulty.file header "rt" (imports.map ("", ·)) items

def faults (seed : Nat) : IO Nat := do
  let rand ← IO.mkRef ([] : List Case)
  random seed 400 fun k => rand.modify (k :: ·)
  let groups := [pairs, typeCases, lexical, numberCases, fileCases, ← rand.get]
  emit [("faults", strs GoFaulty.faults), ("harmless", Json.mkObj (harmless.map fun (f, w) => (f, Json.str w)))]
  let mut n := 0
  for cases in groups do
    -- (of each part's trees, a fault is done with once it has some texts that differ)
    let mut seen : Std.HashMap String Nat := {}
    for k in cases do
      let real := text k.of
      unless faultyText "" k.of == real do throw <| IO.userError s!"GoFaulty.lean writes {k.id} otherwise than GoAst.lean does:\n{faultyText "" k.of}\n{real}"
      for f in GoFaulty.faults do
        if seen.getD f 0 ≥ 30 then continue
        let t := faultyText f k.of
        if t != real then
          emit ([("fault", Json.str f), ("id", .str k.id)] ++ kind k.of ++ [("text", .str t), ("tree", tree k.of)])
          seen := seen.insert f (seen.getD f 0 + 1)
          n := n + 1
  return n

end PrinterTest.Go

open PrinterTest.Go in
def main (args : List String) : IO UInt32 := do
  let num (s : String) : IO Nat := match s.toNat? with | some n => pure n | none => throw <| IO.userError s!"not a number: {s}"
  let send (cases : List Case) : IO Unit := do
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
  -- (says by itself what it found: there is nothing for Go to read)
  | ["refused"] =>
    let taken := refused.filter fun (_, o) => (asFile o).odd.isEmpty
    for (n, o) in taken do IO.eprintln s!"{n}: not refused\n{text o}"
    IO.eprintln s!"printer go refused: {refused.length} trees; {taken.length} failures"
    return if taken.isEmpty then 0 else 1
  | ["faults", seed] => done (← faults (← num seed))
  | _ => throw <| IO.userError "Go.lean pairs|types|files|lexical|numbers|random <seed> <count>|refused|faults <seed>"
  return 0
