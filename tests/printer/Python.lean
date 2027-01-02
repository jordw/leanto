import Leanto.Backend.Python.PyRtTree
import tests.printer.Common
import tests.printer.PythonFaulty
/-!
# Python's printer against Python's parser

`lean --run Python.lean <part> [<seed> <count>]` writes what python/check.py reads: for each tree, what the printer writes (a function's
body, a whole file, or rt.py) and the tree as `ast` is to find it. Nothing here reads text: leanto's reader has no part in it.

Parts: `pairs` (every form in every operand position of every other, and of every statement, the runtime's statements too), `types`, `files`
(items, whole files, and rt.py's tree), `lexical` and `numbers` (which are also run), `random`, `refused` (what `PyFile.odd` has to refuse,
which nothing else sees), and `faults` (the printer with one fault at a time, each of which has to be found).

A tree that `PyFile.odd` takes has to be a text that Python also compiles, which `ast.parse` alone doesn't say.
-/
open Lean Leanto.Backend.Python PrinterTest
open Leanto.Backend.Check.Read (X S Fun)
open Leanto.Backend (Dyn.Rt.Stm)

namespace PrinterTest.Python

/-! ## The JSON of a tree, as python/check.py says it

What each form of the tree means, in the words of Python's `ast`. -/

def ja (l : List Json) : Json := .arr l.toArray
def node (tag : String) (rest : List Json) : Json := ja (.str tag :: rest)
def opt {α} (f : α → Json) : Option α → Json | none => .null | some a => f a

def idj (x : String) : Json := if x == "True" || x == "False" || x == "None" then node "const" [.str x] else node "id" [.str x]
def pathj (p : String) : Json := match p.splitOn "." with
  | x :: xs => xs.foldl (fun e f => node "attr" [e, .str f]) (idj x)
  | [] => .null
def intj (n : Nat) : Json := node "int" [.str (String.ofList (Nat.toDigits 16 n))]
def tupj (es : List Json) : Json := node "tup" [ja es]
def subj (e i : Json) : Json := node "sub" [e, i]
def cmpj (o : String) (a b : Json) : Json := node "cmp" [.str o, a, b]
def callj (f : Json) (es : List Json) (kws : List Json := []) : Json := node "call" [f, ja es, ja kws]
def nonej : Json := node "const" [.str "None"]

/-- The types of which Python is asked by `type`, as the tree's `isA` means them: `isinstance(True, int)` is true, and a Lean number is no
truth value. -/
def own : List String := ["int", "bool", "str", "tuple"]

partial def ej (e : X) : Json :=
  let es (l : List X) : List Json := l.map ej
  let call (f : Json) (as : List X) : Json :=
    callj f (as.filterMap fun | .kw .. => none | a => some (ej a)) (as.filterMap fun | .kw n v => some (ja [.str n, ej v]) | _ => none)
  let isA (e : X) (ts : List String) : Json := callj (idj "isinstance") [ej e, match ts with | [t] => pathj t | _ => tupj (ts.map pathj)]
  match e with
  | .id x => pathj x
  | .int n _ => intj n
  | .str s => node "str" [.str s]
  | .isNull e => cmpj "is" (ej e) nonej
  | .un "!" (.isNull e) => cmpj "is not" (ej e) nonej
  | .un "!" (.call (.id "in") (x :: l)) => cmpj "not in" (ej x) (tupj (es l))
  | .call (.id "in") (x :: l) => cmpj "in" (ej x) (tupj (es l))
  | .un "!" (.isA e [t] y) => if own.contains t then cmpj "is not" (callj (idj "type") [ej e]) (pathj t) else node "un" ["not", ej (.isA e [t] y)]
  | .isA e [t] _ => if own.contains t then cmpj "is" (callj (idj "type") [ej e]) (pathj t) else isA e [t]
  | .isA e ts _ => isA e ts
  | .un o e => node "un" [.str (if o == "!" then "not" else o), ej e]
  | .bin o a b =>
    if o == "&&" || o == "||" then
      -- (a chain of one of them is one node, as `ast` has it)
      let rec left : X → List X
        | e@(.bin p a b) => if p == o then left a ++ [b] else [e]
        | e => [e]
      node "bool" [.str (if o == "&&" then "and" else "or"), ja (es (left a ++ [b]))]
    else if ["==", "!=", "<", "<=", ">", ">="].contains o then cmpj o (ej a) (ej b)
    else node "bin" [.str o, ej a, ej b]
  | .cond q a b => node "if" [ej q, ej a, ej b]
  | .mem e f => node "attr" [ej e, .str f]
  | .idx e i => subj (ej e) (ej i)
  | .slice e i j => subj (ej e) (node "slice" [ej i, ej j, .null])
  | .tup l => tupj (es l)
  | .arr l => node "list" [ja (es l)]
  | .obj "lambda" [(y, q)] => node "lambda" [ja [.str y], ej q]
  | .new c l => call (pathj c) l
  | .call f l => call (ej f) l
  | _ => node "no text" []

def flatten : List PyTy → List PyTy := fun ts =>
  let rec one (fuel : Nat) (t : PyTy) : List PyTy := match fuel, t with
    | n + 1, .union ts => ts.flatMap (one n)
    | _, t => [t]
  ts.flatMap (one 1000)
partial def tyj : PyTy → Json
  | .name n [] => pathj n
  | .name n [a] => subj (pathj n) (tyj a)
  | .name n as => subj (pathj n) (tupj (as.map tyj))
  | .lits [l] => subj (idj "Literal") (node "str" [.str l])
  | .lits ls => subj (idj "Literal") (tupj (ls.map fun l => node "str" [.str l]))
  | .many t => subj (idj "tuple") (tupj [tyj t, node "const" ["..."]])
  | .union ts => match flatten ts with
    | t :: ts => ts.foldl (fun e t => node "bin" ["|", e, tyj t]) (tyj t)
    | [] => node "no text" []
  | .fn ps r => subj (pathj "collections.abc.Callable") (tupj [node "list" [ja (ps.map tyj)], tyj r])

/-- The type that a variable is declared with, which the tree has as its text. -/
def noted (notes : List PyTy) (t : String) : Json := match notes.find? (·.text == t) with | some t => tyj t | none => node "no type" [.str t]

partial def sj (notes : List PyTy) (s : S) : List Json :=
  let body (b : List S) : Json := ja (b.flatMap (sj notes))
  match s with
  | .decl x t e => [node "ann" [idj x, noted notes t, opt ej e]]
  | .set x e => [node "set" [idj x, ej e]]
  | .ret e => [node "ret" [ej e]]
  | .run (.call (.id "raise") [e]) => [node "raise" [ej e, .null]]
  | .cont => [node "cont" []]
  -- (Python has no blocks: what is in one is where it is)
  | .block b => b.flatMap (sj notes)
  | .loop b => [node "while" [node "const" ["True"], body b]]
  | .ifS q a b => [node "if" [ej q, body a, body b]]
  | _ => [node "no text" []]
def bj (notes : List PyTy) (b : List S) : Json := ja (b.flatMap (sj notes))

/-- A function's docstring. (One line that ends in `"` is written with a space after it, which `"""` needs.) -/
def docj : List String → Json
  | [] => .null
  | [l] => ja [.str (if l.endsWith "\"" then l ++ " " else l)]
  | ls => ja (ls.map .str)

def defj (name : String) (generics : List String) (params : List (String × Option PyTy)) (rest : Option (String × PyTy)) (decorators : List X)
    (result : PyTy) (doc : List String) (body : List Json) : Json :=
  node "def" [.str name, ja (generics.map .str), ja (params.map fun (x, t) => ja [.str x, opt tyj t]), opt (fun (x, t) => ja [.str x, tyj t]) rest,
    ja (decorators.map ej), tyj result, docj doc, ja body]
def annj (x : String) (t : PyTy) : Json := node "ann" [idj x, tyj t, .null]

def itemj (notes : List PyTy) : PyItem → Json
  | .alias _ n ps t => node "type" [.str n, ja (ps.map .str), tyj t]
  | .record _ n ps fs cs =>
    let checks := if cs.isEmpty then [] else [defj "__post_init__" [] [("self", none)] none [] (.simple "None") [] (cs.flatMap (sj notes))]
    node "class" [.str n, ja (ps.map .str), ja [], ja [pathj "rt.record"], .null, ja (fs.map (fun (f, t) => annj f t) ++ checks)]
  | .func d f ts r => defj f.name [] ((f.args.zip ts).map fun (x, t) => (x, some t)) none [] r d (f.body.flatMap (sj notes))

def itemComments : PyItem → List String
  | .alias d .. | .record d .. => d
  | .func .. => []

/-- `from a.b import c as d`: how many points, the module and the names. -/
def fromj (path : String) (names : List (String × Option String)) : Json :=
  let dots := (path.toList.takeWhile (· == '.')).length
  let m := String.ofList (path.toList.drop dots)
  node "from" [(dots : Json), if m.isEmpty then .null else .str m, ja (names.map fun (n, a) => ja [.str n, opt .str a])]

def filej (f : PyFile) : Json :=
  let uses (p : PyTy → Bool) : Bool := f.types.any (PyTy.has p)
  node "module" [ja <|
    [fromj "__future__" [("annotations", none)]] ++
    (if uses (· matches .fn ..) then [node "import" [.str "collections.abc"]] else []) ++
    (if uses (· matches .lits _) then [fromj "typing" [("Literal", none)]] else []) ++
    [fromj f.rt [("rt", none)]] ++ f.imports.map (fun (g, p, m) => fromj p [(m, some g)]) ++
    [node "set" [idj "__all__", node "list" [ja (f.all.map fun n => node "str" [.str n])]]] ++
    f.items.map (itemj f.notes)]

/-! ### The runtime's tree -/

partial def rj : RtS → List Json
  | .set x (some t) e => [node "ann" [idj x, tyj t, ej e]]
  | .set x none e => [node "set" [idj x, ej e]]
  | .unpack xs e => [node "set" [tupj (xs.map idj), ej e]]
  | .push x e => [node "expr" [callj (node "attr" [idj x, "append"]) [ej e]]]
  | .run e => [node "expr" [ej e]]
  | .setAt x i e => [node "set" [subj (idj x) (ej i), ej e]]
  | .setF x f e => [node "set" [node "attr" [idj x, .str f], ej e]]
  | .ret e => [node "ret" [ej e]]
  | .raise e bare => [node "raise" [ej e, if bare then nonej else .null]]
  | .cont => [node "cont" []]
  | .ifS q a b => [node "if" [ej q, ja (a.flatMap rj), ja (b.flatMap rj)]]
  | .whileS q b => [node "while" [ej q, ja (b.flatMap rj)]]
  | .forS x e b => [node "for" [idj x, ej e, ja (b.flatMap rj)]]
  | .tryS b cs h => [node "try" [ja (b.flatMap rj), ja (cs.map idj), ja (h.flatMap rj)]]
def rbj (b : List RtS) : Json := ja (b.flatMap rj)

def fnj (f : RtFn) (self : Bool) : Json :=
  defj f.name f.generics ((if self then [("self", none)] else []) ++ f.params.map fun (x, t) => (x, some t)) f.rest f.with_ f.ret f.doc (f.body.flatMap rj)
def docStmt (d : List String) : List Json := if d.isEmpty then [] else [node "doc" [docj d]]
def rtItemj : RtItem → List Json
  | .comment _ => []
  | .alias _ n ps t => [node "type" [.str n, ja (ps.map .str), tyj t]]
  | .record d n ps base fs =>
    [node "class" [.str n, ja (ps.map .str), ja (base.toList.map idj), ja [idj "record"], docj d, ja (fs.map fun (f, t) => annj f t)]]
  | .cls d n ss fs =>
    [node "class" [.str n, ja [], ja [], ja [], docj d,
      ja (node "set" [idj "__slots__", tupj (ss.map fun s => node "str" [.str s])] :: fs.map (fnj · true))]]
  | .fn f => [fnj f false]
def rtComments : RtItem → List String
  | .comment ls => ls
  | .alias d .. => d
  | _ => []

/-! ## Trees and their lines -/

inductive Of where
  | body (b : List S) (notes : List PyTy := [])
  | file (f : PyFile)
  /-- statements that only the runtime has, in a function -/
  | rt (b : List RtS)
  /-- rt.py, or some of its items -/
  | runtime (items : List RtItem)
  deriving Inhabited

structure Case where
  id : String
  of : Of
  /-- the value that running it has to give -/
  run : Option Json := none
  deriving Inhabited

/-- A tree as a file, to ask `PyFile.odd` of it. (The runtime is not asked.) -/
def asFile : Of → Option PyFile
  | .body b notes => some { items := [.func [] ⟨"f", [("x", "T")], b⟩ [.simple "T"] (.simple "T")], notes := notes }
  | .file f => some f
  | _ => none
def odd : Of → List String := fun o => match asFile o with | some f => f.odd | none => []

def written (b : List S) : String := "\n".intercalate (b.flatMap S.lines)
def runtimeText (items : List RtItem) : String := "\n".intercalate (items.flatMap (fun i => ["", ""] ++ i.lines) ++ [""])
def text : Of → String
  | .body b _ => written b
  | .file f => f.text
  | .rt b => "\n".intercalate (b.flatMap rtLines)
  | .runtime items => runtimeText items
def kind : Of → String | .body .. | .rt _ => "body" | .file _ => "file" | .runtime _ => "runtime"
def tree : Of → Json
  | .body b notes => bj notes b
  | .file f => filej f
  | .rt b => rbj b
  | .runtime items => node "module" [ja (items.flatMap rtItemj)]
def comments : Of → Option (List String)
  | .file f => some (f.items.flatMap itemComments)
  | .runtime items => some (items.flatMap rtComments)
  | _ => none

def fields (k : Case) (t : String) : List (String × Json) :=
  [("id", Json.str k.id), ("kind", .str (kind k.of)), ("text", .str t), ("tree", tree k.of)] ++
  (match comments k.of with | some c => [("comments", ja (c.map .str))] | none => [])
def line (k : Case) : List (String × Json) :=
  fields k (text k.of) ++
  -- (what is taken has to compile; so has what the runtime's trees are)
  (if (odd k.of).isEmpty && !(k.of matches .rt _) then [("load", Json.bool true)] else []) ++
  (match k.run with | some v => [("value", v)] | none => [])

/-! ## Every pair -/

def a : X := .id "a"
def b : X := .id "b"
def c : X := .id "c"
def d : X := .id "d"

def binOps : List String := ["||", "&&", "==", "!=", "<", "<=", ">", ">=", "^", "&", ">>", "+", "-", "*", "//", "%"]
def unOps : List String := ["!", "-"]
def lambda (y : String) (q : X) : X := .obj "lambda" [(y, q)]

/-- One of every form that can stand anywhere, with every operator. -/
def children : List (String × X) :=
  [("name", a), ("True", .id "True"), ("False", .id "False"), ("None", .id "None"), ("qualified", .id "rt.a"),
   ("int", .int 5), ("zero", .int 0), ("str", .str "s"), ("negated int", .un "-" (.int 5)), ("and of an int", .bin "&" b (.int 255)),
   ("sum with an int", .bin "+" b (.int 5)),
   ("is None", .isNull b), ("is not None", .un "!" (.isNull b)), ("in", .call (.id "in") [b, c]), ("in two", .call (.id "in") [b, c, d]),
   ("not in", .un "!" (.call (.id "in") [b, c, d])),
   ("isA an int", .isA b ["int"] none), ("isA a class", .isA b ["C"] none), ("isA a qualified class", .isA b ["rt.C"] none),
   ("isA two classes", .isA b ["C", "D"] none), ("not isA an int", .un "!" (.isA b ["str"] none)),
   ("not isA a class", .un "!" (.isA b ["C"] none)), ("not isA two", .un "!" (.isA b ["C", "D"] none))] ++
  unOps.map (fun o => (s!"un {o}", X.un o b)) ++
  binOps.map (fun o => (s!"bin {o}", X.bin o b c)) ++
  [("cond", .cond b c d), ("call", .call b [c]), ("call none", .call b []), ("call two", .call b [c, d]),
   ("call with a keyword", .call b [c, .kw "k" d]), ("new", .new "C" [b]), ("new none", .new "rt.C" []),
   ("mem", .mem b "g"), ("idx", .idx b c), ("slice", .slice b c d),
   ("tup none", .tup []), ("tup one", .tup [b]), ("tup two", .tup [b, c]), ("arr none", .arr []), ("arr one", .arr [b]), ("arr two", .arr [b, c]),
   ("lambda", lambda "y" b)]

/-- Every operand position of every form. -/
def places : List (String × (X → X)) :=
  unOps.map (fun o => (s!"un {o}", fun x => X.un o x)) ++
  binOps.flatMap (fun o => [(s!"left of {o}", (X.bin o · d)), (s!"right of {o}", (X.bin o d ·))]) ++
  binOps.flatMap (fun o => [(s!"middle of {o}", (fun x => X.bin o (.bin o d x) c)), (s!"right of the right of {o}", (fun x => X.bin o d (.bin o c x)))]) ++
  [("masked", (.bin "&" · (.int 15))), ("asked if None", .isNull), ("asked if not None", fun x => .un "!" (.isNull x)),
   ("asked if in", fun x => .call (.id "in") [x, c]), ("among", fun x => .call (.id "in") [d, x]), ("among, second", fun x => .call (.id "in") [d, c, x]),
   ("asked if not in", fun x => .un "!" (.call (.id "in") [x, c])),
   ("asked if an int", (.isA · ["int"] none)), ("asked if a class", (.isA · ["C"] none)), ("asked if of two", (.isA · ["C", "D"] none)),
   ("asked if no int", fun x => .un "!" (.isA x ["int"] none)), ("asked if no class", fun x => .un "!" (.isA x ["C"] none)),
   ("condition", (.cond · c d)), ("then", (.cond c · d)), ("else", (.cond c d ·)),
   ("callee", (.call · [d])), ("argument", (.call d [·])), ("first argument", (.call d [·, c])), ("second argument", (.call d [c, ·])),
   ("keyword", fun x => .call d [.kw "k" x]), ("new argument", fun x => .new "C" [x]),
   ("member", (.mem · "f")), ("indexed", (.idx · d)), ("index", (.idx d ·)),
   ("sliced", (.slice · c d)), ("low", (.slice d · c)), ("high", (.slice d c ·)),
   ("only of a tuple", fun x => .tup [x]), ("first of a tuple", fun x => .tup [x, c]), ("second of a tuple", fun x => .tup [c, x]),
   ("element", fun x => .arr [x]), ("second element", fun x => .arr [c, x]), ("lambda's body", lambda "y")]

def intT : PyTy := .simple "int"
/-- Types of every constructor. -/
def types : List (String × PyTy) :=
  let T : PyTy := .simple "T"
  [("name", T), ("qualified", .simple "rt.T"), ("None", .simple "None"), ("generic", .name "T" [intT]), ("generic of two", .name "rt.T" [intT, T]),
   ("generic of a generic", .name "T" [.name "U" [T, T]]), ("one literal", .lits ["a"]), ("literals", .lits ["a", "b \"c\"", "é\n"]),
   ("many", .many T), ("union", .union [T, intT]), ("union of one", .union [T]), ("union of unions", .union [.union [T, intT], .union [.simple "str", T]]),
   ("or None", T.orNone), ("fn of none", .fn [] T), ("fn", .fn [T] intT), ("fn of two", .fn [T, intT] (.simple "None")),
   ("fn that gives a fn", .fn [] (.fn [T] T)), ("fn of a fn", .fn [.fn [] T] T)]

def typeWraps : List (String × (PyTy → PyTy)) :=
  [("alone", id), ("argument of", fun t => .name "T" [t]), ("second argument of", fun t => .name "rt.T" [intT, t]), ("many of", .many),
   ("first of a union with", fun t => .union [t, intT]), ("second of a union with", fun t => .union [intT, t]),
   ("parameter of", fun t => .fn [t, intT] intT), ("result of", fun t => .fn [] t)]

def typeCases : List Case :=
  typeWraps.flatMap fun (wn, w) => types.flatMap fun (tn, t) =>
    let t := w t
    let item (n : String) (i : PyItem) : Case := { id := s!"{wn} {tn}: {n}", of := .file { items := [i], all := [] } }
    [{ id := s!"{wn} {tn}: a variable", of := .body [.decl "y" t.text (some a)] [t] },
     { id := s!"{wn} {tn}: a variable without a value", of := .body [.decl "y" t.text none, .set "y" a] [t] },
     item "alias" (.alias [] "N" [] t), item "field" (.record [] "N" [] [("f", t)] []),
     item "parameter" (.func [] ⟨"f", [("x", "")], [.ret a]⟩ [t] intT), item "result" (.func [] ⟨"f", [], [.ret a]⟩ [] t)]

/-- Every position of an expression in a statement. -/
def statementPlaces : List (String × (X → List S)) :=
  [("declared", fun x => [.decl "y" "int" (some x)]), ("set", fun x => [.set "y" x]), ("return", fun x => [.ret x]),
   ("raise", fun x => [.run (.call (.id "raise") [x])]), ("if", fun x => [.ifS x [.ret a] []]),
   ("if with else", fun x => [.ifS x [.ret a] [.ret b]]), ("elif", fun x => [.ifS a [.ret a] [.ifS x [.ret b] []]]),
   ("in a loop", fun x => [.loop [.set "y" x, .cont]]), ("in a branch", fun x => [.ifS a [.ret x] []]),
   ("in a block", fun x => [.block [.block [], .set "y" x]])]

/-- Statements of every form, each of which has to be what it is wherever it stands. -/
def statements : List (String × S) :=
  [("declare", .decl "y" "int" none), ("declare with a value", .decl "y" "int" (some a)), ("set", .set "y" a), ("return", .ret a),
   ("raise", .run (.call (.id "raise") [a])), ("block", .block [.ret a]), ("empty block", .block []),
   ("block of two", .block [.set "y" a, .set "z" b]), ("loop", .loop [.cont]), ("empty loop", .loop []),
   ("loop in a loop", .loop [.loop [.cont], .cont]), ("if", .ifS a [.ret a] []), ("if of nothing", .ifS a [] []),
   ("if else", .ifS a [.ret a] [.ret b]), ("else only", .ifS a [] [.ret b]), ("else of an empty block", .ifS a [] [.block []]),
   ("elif", .ifS a [] [.ifS b [.ret b] []]), ("elif else", .ifS a [.ret a] [.ifS b [] [.ret b]]),
   ("else with an if and more", .ifS a [] [.ifS b [] [], .ret c]), ("else with more and an if", .ifS a [] [.set "y" c, .ifS b [] []]),
   ("else of a block with an if", .ifS a [] [.block [.ifS b [.ret c] [.ret d]]]), ("if in a then", .ifS a [.ifS b [.ret b] []] [.ret c])]

def pairs : List Case :=
  let notes : List PyTy := [intT]
  (places.flatMap fun (pn, p) => children.map fun (cn, x) => { id := s!"{cn} as {pn}", of := .body [.ret (p x)] }) ++
  (statementPlaces.flatMap fun (pn, p) => children.map fun (cn, x) => { id := s!"{cn} in {pn}", of := .body (p x) notes }) ++
  (statements.flatMap fun (sn, s) => statements.map fun (fn, f) => { id := s!"{sn} before {fn}", of := .body [s, f] notes }) ++
  (statements.flatMap fun (sn, s) =>
    [("a branch", [S.ifS a [s] []]), ("an else", [S.ifS a [] [s]]), ("an elif", [S.ifS a [] [.ifS b [s] []]]), ("a loop", [S.loop [s]]),
     ("an else before more", [S.ifS a [] [s, .ret d], .ret c])].map fun (wn, w) => { id := s!"{sn} in {wn}", of := .body w notes }) ++
  rtPairs
where
  /-- The runtime's statements. -/
  rtPairs : List Case :=
    let t : PyTy := .name "rt.List" [intT]
    let places : List (String × (X → List RtS)) :=
      [("set", fun x => [.set "y" none x]), ("declared", fun x => [.set "y" (some t) x]), ("unpacked", fun x => [.unpack ["y", "z"] x]),
       ("unpacked to one", fun x => [.unpack ["y"] x]), ("pushed", fun x => [.push "y" x]), ("run", fun x => [.run x]),
       ("set at", fun x => [.setAt "y" x a]), ("set at's value", fun x => [.setAt "y" a x]), ("field", fun x => [.setF "y" "f" x]),
       ("return", fun x => [.ret x]), ("raise", fun x => [.raise x]), ("bare raise", fun x => [.raise x true]),
       ("if", fun x => [.ifS x [.cont] []]), ("while", fun x => [.whileS x [.cont]]), ("for", fun x => [.forS "y" x [.cont]])]
    let statements : List (String × RtS) :=
      [("set", .set "y" none a), ("declared", .set "y" (some t) a), ("unpack", .unpack ["y", "z"] a), ("unpack none", .unpack [] a),
       ("push", .push "y" a), ("run", .run a), ("set at", .setAt "y" a b), ("set field", .setF "y" "f" a), ("return", .ret a),
       ("raise", .raise a), ("bare raise", .raise a true), ("continue", .cont), ("if", .ifS a [.cont] []), ("if of nothing", .ifS a [] []),
       ("if else", .ifS a [] [.cont]), ("else if", .ifS a [] [.ifS b [.cont] []]), ("while", .whileS a []), ("for", .forS "y" a []),
       ("try", .tryS [.ret a] ["E"] [.ret b]), ("try of two", .tryS [] ["E", "F"] []), ("try of none", .tryS [.ret a] [] [.ret b])]
    (places.flatMap fun (pn, p) => children.map fun (cn, x) => { id := s!"{cn} in the runtime's {pn}", of := .rt (p x) }) ++
    (statements.flatMap fun (sn, s) => statements.map fun (fn, f) => { id := s!"the runtime's {sn} before {fn}", of := .rt [s, f] }) ++
    (statements.flatMap fun (sn, s) =>
      [("a branch", [Dyn.Rt.Stm.ifS a [s] []]), ("an else", [.ifS a [] [s]]), ("a while", [.whileS a [s]]), ("a for", [.forS "y" a [s]]),
       ("a try", [.tryS [s] ["E"] []]), ("a handler", [.tryS [] ["E"] [s]])].map fun (wn, w) => { id := s!"the runtime's {sn} in {wn}", of := .rt w })

/-! ## Lexical boundaries, and numbers -/

def strV (s : String) : Json := Json.mkObj [("str", codes s)]
def numV (n : Int) : Json := Json.mkObj [("num", toString n)]

/-- Words that Python has a use for, which aren't keywords: names like others. -/
def usable : List String :=
  ["a", "x1", "_y", "Z", "_", "__", "__a", "a__", "__init__", "__debug", "debug__", "match", "case", "type", "print", "len", "int", "self", "true",
   "none", "nonlocal_", "if_", "exec", "self_", "__peg_parser__"]
/-- Every character that a name may have. -/
def nameChars : List Char := (List.range 0x110000).filterMap fun n =>
  if n.isValidChar && inWord (Char.ofNat n) then some (Char.ofNat n) else none
partial def chunks {α} (n : Nat) (l : List α) : List (List α) := if l.isEmpty then [] else l.take n :: chunks n (l.drop n)
def uses (x : String) : List S :=
  [.decl x "T" none, .set x a, .set "y" (.id x), .set "y" (.mem a x), .set "y" (.call (.id x) [.kw x a]), .set "y" (lambda x (.id x))]

def lexical : List Case :=
  (strings.map fun s => { id := s!"the string {reprStr s}", of := .body [.ret (.str s)], run := some (strV s) }) ++
  (strings.map fun s => { id := s!"the string {reprStr s} in literals", of := .body [.decl "y" (PyTy.lits [s, "z"]).text (some a)] [.lits [s, "z"]] }) ++
  -- (as the start of a name, and within one; many in one tree)
  ((chunks 400 nameChars).zipIdx.map fun (cs, i) =>
    { id := s!"names with the characters, {i}", of := .body (cs.flatMap fun ch =>
        let s := String.singleton ch
        (if isName s then [S.set s a] else []) ++ (if isName ("a" ++ s) then [S.set ("a" ++ s) a] else []) ++ [.set "y" (.mem a ("a" ++ s ++ "a"))]) }) ++
  (usable.map fun x => { id := s!"the name {x}", of := .body (uses x) [.simple "T"] })

/-- Beside `numbers`: the digits that Python takes of a number in decimal are 4300, and can be set to as few as 640. -/
def large : List Nat := [10 ^ 639, 10 ^ 640 - 1, 10 ^ 640, 10 ^ 4300 - 1, 10 ^ 4300, 10 ^ 5000, 2 ^ 20000 - 1]

def numberCases : List Case :=
  (numbers ++ large.map Int.ofNat ++ large.map fun n => -Int.ofNat n).flatMap fun n =>
    let e : X := if n < 0 then .un "-" (.int n.natAbs) else .int n.toNat
    let shown := if n.natAbs < 10 ^ 40 then toString n else s!"of {n.natAbs.log2 + 1} bits" ++ (if n < 0 then ", negative" else "")
    let v : Json := Json.mkObj [("hex", Json.str ((if n < 0 then "-" else "") ++ String.ofList (Nat.toDigits 16 n.natAbs)))]
    [{ id := s!"the number {shown}", of := .body [.ret e], run := some v },
     { id := s!"a member of {shown}", of := .body [.ret (.mem e "numerator")], run := some v },
     { id := s!"{shown} as a mask", of := .body [.ret (.bin "&" (.int 0) (.int n.natAbs))], run := some (.mkObj [("hex", "0")]) }]

/-! ## Whole files, and the runtime -/

def docLines : List (List String) :=
  [[], ["One line."], ["Two", "lines."], [""], ["", ""], ["a", "", "b"], ["  indented", "    more"], ["ends in a quote\""], ["\""], ["\"\""],
   ["\"\"\""], ["\"\"\"\""], ["a \"\"\" b"], ["\"starts"], ["'''"], ["a\\"], ["\\\""], ["\\N{DASH} \\x \\u"], ["é 😀 \u2028 \u0085"],
   ["a\u000bb\u001ac"], ["a\uFEFFb"], ["# coding: latin-1"], ["type: ignore"], ["two", "ends in a quote\""], ["ends in a backslash\\", "x"],
   ["a\tb"], ["   "], ["x", "   "], ["trailing  "], ["a\x01b\x7f"]]

def fn (name : String) (body : List S) (doc : List String := []) : PyItem := .func doc ⟨name, [("x", "T")], body⟩ [.simple "T"] (.simple "T")

def someItems : List (String × PyItem) :=
  let T : PyTy := .simple "T"
  [("alias", .alias [] "N" [] T), ("generic alias", .alias ["N."] "N" ["A", "B"] (.union [.simple "A", .simple "B"])),
   ("record", .record [] "R" [] [("f", T)] []), ("empty record", .record [] "R" [] [] []),
   ("generic record", .record ["R."] "R" ["A", "B"] [("f", .simple "A"), ("g", .simple "B")] []),
   ("checked record", .record [] "R" [] [("f", intT)] [.ifS (.bin "<" (.mem (.id "self") "f") (.int 0)) [.run (.call (.id "raise") [a])] []]),
   ("checked record without fields", .record [] "R" [] [] [.set "y" a]),
   ("record with a check of nothing", .record [] "R" [] [("f", intT)] [.block []]),
   ("function", fn "f" [.ret (.id "x")]), ("function of nothing", .func [] ⟨"f", [], []⟩ [] (.simple "None")),
   ("function of nothing with a comment", .func ["F."] ⟨"f", [], []⟩ [] (.simple "None")),
   ("function of two", .func [] ⟨"f", [("x", ""), ("y", "")], [.ret (.id "y")]⟩ [T, intT] intT)] ++
  (List.range docLines.length).flatMap fun i =>
    let doc := docLines[i]!
    [(s!"doc {i} of an alias", .alias doc "N" [] T), (s!"doc {i} of a record", .record doc "R" [] [("f", T)] []),
     (s!"doc {i} of a function", fn "f" [.ret (.id "x")] doc), (s!"doc {i} of an empty function", fn "f" [] doc)]

/-- A file that names other modules. -/
def imported : PyFile :=
  { imports := [("num", "..a", "num"), ("o", ".", "other")], items := [fn "f" [.ret (.call (.id "num.g") [.new "o.H" [], .id "rt.x"])]] }

def fileCases : List Case :=
  (someItems.map fun (n, i) => { id := n, of := .file { items := [i] } }) ++
  (someItems.flatMap fun (n, i) => [("a record", .record ["S."] "S" [] [] []), ("a function", fn "g" [.ret (.id "x")] ["G."])].map fun (m, j) =>
    { id := s!"{n} before {m}", of := .file { items := [i, j] } }) ++
  [{ id := "no items", of := .file {} },
   { id := "exports", of := .file { all := ["f"], items := [fn "f" []] } },
   { id := "three exports", of := .file { all := ["f", "g", "h"], items := [fn "f" [], fn "g" [], fn "h" []] } },
   { id := "four exports", of := .file { all := ["f", "g", "h", "i"], items := [fn "f" [], fn "g" [], fn "h" [], fn "i" []] } },
   { id := "the runtime elsewhere", of := .file { rt := "...", items := [] } },
   { id := "the runtime in a package", of := .file { rt := "..a.b", items := [] } },
   { id := "imports", of := .file imported },
   { id := "a note with a function type", of := .file { items := [fn "f" [.decl "y" (PyTy.fn [] intT).text (some a)]], notes := [.fn [] intT] } },
   { id := "rt.py", of := .runtime rtItems }] ++
  rtItems.zipIdx.map (fun (i, n) => { id := s!"runtime item {n}", of := .runtime [i] }) ++
  (List.range docLines.length).flatMap fun i =>
    let doc := docLines[i]!
    let f : RtFn := { doc, name := "f", params := [("x", intT)], ret := intT, body := [.ret (.id "x")] }
    [{ id := s!"doc {i} of a runtime function", of := .runtime [.fn f] },
     { id := s!"doc {i} of a runtime method", of := .runtime [.cls doc "C" ["a"] [f]] },
     { id := s!"doc {i} of a runtime record", of := .runtime [.record doc "R" [] (some "B") [("a", intT)]] },
     { id := s!"doc {i} of a runtime alias and a comment", of := .runtime [.comment doc, .alias doc "N" [] intT] }] ++
  [{ id := "a runtime function with everything",
     of := .runtime [.fn { name := "f", generics := ["A", "B"], with_ := [.id "w", .call (.id "v") [.kw "k" a]], params := [("x", intT), ("y", intT)], rest := some ("z", intT), ret := intT, body := [] }] },
   { id := "a runtime function of a rest only", of := .runtime [.fn { name := "f", params := [], rest := some ("z", intT), ret := intT, body := [] }] },
   { id := "runtime classes with nothing", of := .runtime [.cls [] "C" [] [], .record [] "R" [] none []] }]

/-! ## Random trees -/

def names := ["a", "b", "x1", "_y", "head", "len", "int", "rt", "ok", "é", "λ", "match", "_"]
def someStrings := ["", "a", "\"", "\\", "\n\t\r", "é", "😀", "\u2028", "\x01\x1f\x7f", "\"\"\"", "#", "\\u0041", "`", "'", "{x}", "%s"]
def someClasses := ["int", "bool", "str", "tuple", "C", "rt.Some"]

def leafTy : R PyTy := pick [.simple "T", intT, .simple "None", .simple "rt.T"]
partial def ty (n : Nat) : R PyTy := do
  if n == 0 then leafTy else
  match ← upto 8 with
  | 0 => return .name (← pick ["T", "rt.List"]) ((← ty (n - 1)) :: (← few 2 (ty (n - 1))))
  | 1 => return .lits ((← pick someStrings) :: (← few 2 (pick someStrings)))
  | 2 => return .many (← ty (n - 1))
  | 3 => return .union ((← ty (n - 1)) :: (← few 3 (ty (n - 1))))
  | 4 => return .fn (← few 3 (ty (n - 1))) (← ty (n - 1))
  | _ => leafTy

def leaf : R X := do
  match ← upto 6 with
  | 0 => return .int (← upto 100)
  | 1 => return .str (← pick someStrings)
  | 2 => return .int (2 ^ (← upto 80))
  | 3 => return .id (← pick ["True", "False", "None", "rt.x"])
  | _ => return .id (← pick names)

/-- `runtime`: with the forms that only the runtime has, which `odd` refuses. -/
partial def expr (n : Nat) (runtime : Bool := false) : R X := do
  if n == 0 then leaf else
  let e : R X := expr (n - 1) runtime
  let cls : R (List String) := do return (← pick someClasses) :: (← if ← chance 4 then pure [← pick ["C", "D"]] else pure [])
  match ← upto 18 with
  | 0 => return .un (← pick unOps) (← e)
  | 1 | 2 | 3 => return .bin (← pick binOps) (← e) (← e)
  | 4 => do
    -- (a chain of one operator, either way)
    let o ← pick binOps
    let x ← e
    let y ← e
    let z ← e
    return if ← chance 2 then .bin o (.bin o x y) z else .bin o x (.bin o y z)
  | 5 => return .call (← e) (← few 3 e)
  | 6 => do
    let f ← e
    let es ← few 2 e
    if !runtime then return .call f es
    return .call f (es ++ [.kw (← pick names) (← e)])
  | 7 => return .mem (← e) (← pick names)
  | 8 => return .idx (← e) (← e)
  | 9 => return .slice (← e) (← e) (← e)
  | 10 => return .tup (← few 4 e)
  | 11 => do
    let es ← few 4 e
    return if runtime then .arr es else .tup es
  | 12 => return .cond (← e) (← e) (← e)
  | 13 =>
    let x ← if ← chance 2 then pure (.isNull (← e)) else pure (.call (.id "in") ((← e) :: (← e) :: (← few 2 e)))
    return if ← chance 2 then .un "!" x else x
  | 14 =>
    let cs ← cls
    -- (of several classes, none that is asked by `type`: odd)
    let cs := if cs.length > 1 then cs.filter (!own.contains ·) ++ ["E"] else cs
    let x : X := .isA (← e) cs none
    return if ← chance 2 then .un "!" x else x
  | 15 => return lambda (← pick names) (← e)
  | 16 => return .new (← pick ["C", "rt.Some"]) (← few 3 e)
  | _ => leaf

partial def stmt (notes : List PyTy) (loop : Bool) (n : Nat) : R S := do
  let e : R X := expr 3
  let body (l : Bool) : R (List S) := if n == 0 then pure [] else few 3 (stmt notes l (n - 1))
  match ← upto 12 with
  | 0 => return .decl (← pick names) (← pick notes).text (← if ← chance 2 then pure none else some <$> e)
  | 1 => return .set (← pick names) (← e)
  | 2 => return .ret (← e)
  | 3 => return .run (.call (.id "raise") [← e])
  | 4 => if loop then return .cont else return .ret (← e)
  | 5 => return .block (← body loop)
  | 6 => return .loop (← body true)
  | 7 | 8 | 9 =>
    let q ← e
    let a ← body loop
    let b ← if ← chance 3 then (if n == 0 then pure [] else do return [.ifS (← e) (← body loop) (← body loop)]) else body loop
    return .ifS q a b
  | _ => return .set (← pick names) (← e)

partial def rtStmt (n : Nat) : R RtS := do
  let e : R X := expr 3 true
  let body : R (List RtS) := if n == 0 then pure [] else few 3 (rtStmt (n - 1))
  match ← upto 14 with
  | 0 => return .set (← pick names) (← if ← chance 2 then pure none else some <$> ty 2) (← e)
  | 1 => return .unpack (← few 3 (pick names)) (← e)
  | 2 => return .push (← pick names) (← e)
  | 3 => return .setAt (← pick names) (← e) (← e)
  | 4 => return .setF (← pick names) (← pick names) (← e)
  | 5 => return .ret (← e)
  | 6 => return .raise (← e) (← chance 2)
  | 7 => return .ifS (← e) (← body) (← body)
  | 8 => return .whileS (← e) (← body)
  | 9 => return .forS (← pick names) (← e) (← body)
  | 10 => return .tryS (← body) (← few 3 (pick ["E", "F"])) (← body)
  | _ => return .run (← e)

def item (notes : List PyTy) (name : String) : R PyItem := do
  let doc ← few 3 (pick ["", "a", "\"", "é", "  b", "\\"])
  let params ← few 3 (pick ["A", "B", "C", "D"])
  let params := params.eraseDups
  let distinct (l : List String) := l.eraseDups
  match ← upto 4 with
  | 0 => return .alias doc name params (← ty 3)
  | 1 =>
    let fs := distinct (← few 4 (pick ["f", "g", "h", "é", "len"]))
    let fs ← fs.mapM fun f => do return (f, ← ty 2)
    return .record doc name params fs (← few 3 (stmt notes false 2))
  | _ =>
    let ps := distinct (← few 4 (pick names))
    let ts ← ps.mapM fun _ => ty 2
    return .func doc ⟨name, ps.map (·, ""), ← few 4 (stmt notes false 2)⟩ ts (← ty 2)

def random (seed count : Nat) (each : Case → IO Unit) : IO Unit := do
  let mut g := mkStdGen seed
  for i in List.range count do
    let (o, g') := (do
      match ← upto 6 with
      | 0 =>
        let notes := [← ty 2, ← ty 2]
        let items ← (List.range (← upto 5)).mapM fun i => item notes s!"N{i}"
        return Of.file { items, notes, all := items.map fun | .alias _ n .. | .record _ n .. => n | .func _ f .. => f.name }
      | 1 => return .rt ((← rtStmt 2) :: (← few 2 (rtStmt 1)))
      | _ =>
        let notes := [← ty 2, ← ty 2]
        return .body ((← stmt notes false 2) :: (← few 2 (stmt notes false 1))) notes : R Of).run g
    g := g'
    each { id := s!"random {i}", of := o }

/-! ## What has to be refused

Each would be read as another tree, or not at all, or not be compiled. -/

def nest (n : Nat) (f : α → α) (x : α) : α := match n with | 0 => x | n + 1 => nest n f (f x)

/-- The trees at the limits of what Python compiles: at `n`, by what they are made of. The largest that `odd` takes has to compile, and one
more has to be refused. -/
def limits : List (String × (Nat → Of)) :=
  let val (e : X) : Of := .body [.ret e]
  [("statements in statements", fun n => .body [nest n (fun s => .ifS a [s] []) (.ret a)]),
   ("statements in a check", fun n => .file { items := [.record [] "R" [] [] [nest n (fun s => .ifS a [s] []) (.set "y" a)]] }),
   ("loops", fun n => .body [nest n (fun s => .loop [s]) .cont]),
   ("parentheses", fun n => val (nest n (fun e => .tup [e]) a)),
   ("brackets of a type", fun n => .file { items := [.alias [] "N" [] (nest n .many intT)] }),
   ("an elif chain", fun n => .body [nest n (fun s => .ifS a [.ret a] [s]) (.ret b)]),
   ("a sum", fun n => val (nest n (fun e => .bin "+" e b) a)),
   ("a chain of `and`", fun n => val (nest n (fun e => .bin "&&" e b) a)),
   ("members", fun n => val (nest n (fun e => .mem e "f") a)),
   ("calls", fun n => val (nest n (fun e => .call e []) a)),
   ("lambdas", fun n => val (nest n (lambda "y") a)),
   ("conditionals", fun n => val (nest n (fun e => .cond a b e) c)),
   ("a union", fun n => .file { items := [.alias [] "N" [] (.union (List.replicate n intT))] })]

/-- The largest `n` that `odd` takes, between two and `most`. -/
partial def largest (of : Nat → Of) (lo hi : Nat) : Nat :=
  if hi ≤ lo then lo else
  let m := (lo + hi + 1) / 2
  if (odd (of m)).isEmpty then largest of m hi else largest of lo (m - 1)
def most : Nat := 12000

def limitCases : List Case := limits.map fun (n, of) =>
  let m := largest of 2 most
  { id := s!"{n}: {m}, the most", of := of m }

def refused : List (String × Of) :=
  let st (s : S) : Of := .body [s] [intT]
  let val (e : X) : Of := .body [.ret e]
  let item (i : PyItem) : Of := .file { items := [i] }
  let T : PyTy := .simple "T"
  let func (name : String) (params : List String) (body : List S) : PyItem := .func [] ⟨name, params.map (·, ""), body⟩ (params.map fun _ => T) T
  let doc (l : String) : List (String × Of) :=
    [("an alias's", item (.alias [l] "N" [] T)), ("a record's", item (.record [l] "R" [] [] [])),
     ("a function's", item (.func [l] ⟨"f", [], []⟩ [] T))].map fun (n, o) => (s!"{n} comment with {reprStr l}", o)
  (limits.map fun (n, of) => (s!"{n}: one more than the most", of (largest of 2 most + 1))) ++
  -- names
  ([("a name that is a word", "def"), ("a name with a space", "a b"), ("a name that is empty", ""), ("a name that starts with a digit", "1a"),
    ("a name with a point", "a."), ("__debug__", "__debug__"), ("a name of a character that may be another", "ﬁ"),
    ("a name with a mark", "a\u0301"), ("a name of a symbol", "😀")].flatMap fun (n, x) =>
    [(s!"{n}: a variable", val (.id x)), (s!"{n}: set", st (.set x a)), (s!"{n}: declared", st (.decl x "int" (some a))),
     (s!"{n}: a member", val (.mem a x)), (s!"{n}: a lambda's", val (lambda x a)), (s!"{n}: a parameter", item (func "f" [x] [])),
     (s!"{n}: a function", item (func x [] [])), (s!"{n}: a record", item (.record [] x [] [] [])), (s!"{n}: an alias", item (.alias [] x [] T)),
     (s!"{n}: a type parameter", item (.alias [] "N" [x] T)), (s!"{n}: a field", item (.record [] "R" [] [(x, T)] [])),
     (s!"{n}: a type", item (.alias [] "N" [] (.simple x))), (s!"{n}: a class", val (.new x [])), (s!"{n}: asked for", val (.isA a [x] none)),
     (s!"{n}: an import's name", .file { imports := [(x, ".", "m")] }), (s!"{n}: an imported module", .file { imports := [("m", ".", x)] })] ++ (if x.isEmpty then [] else [(s!"{n}: a package", .file { imports := [("m", "." ++ x, "m")] }), (s!"{n}: the runtime's package", .file { rt := "." ++ x })])) ++
  (keywords.map fun w => (s!"the word {w} declared", st (.decl w "int" (some a)))) ++
  doc "a\nb" ++ doc "a\rb" ++ doc "a\x00b" ++ doc "a\x0cb" ++
  -- forms that Python hasn't, or that only the runtime has
  [("a character", val (.chr 97)), ("a symbol", val (.sym "null")), ("dots", val (.dots a)), ("a cast", val (.cast "T" a)),
   ("a class as a value", val (.cls "C")), ("another object", val (.obj "C" [("f", a)])), ("a lambda of two", val (.obj "lambda" [("y", a), ("z", a)])),
   ("a list", val (.arr [])), ("a keyword", val (.call a [.kw "k" b])), ("a unary operator that is none", val (.un "*" a)),
   ("an operator that is none", val (.bin "=>" a b)), ("a number with a suffix", val (.int 5 "n")),
   ("isA of no class", val (.isA a [] none)), ("isA with a name for the value", val (.isA a ["C"] (some "y"))),
   ("isA of an int or a class", val (.isA a ["int", "C"] none)), ("isA of two of Python's types", val (.isA a ["str", "tuple"] none)),
   ("in of nothing", val (.call (.id "in") [a])), ("`in` by itself", val (.id "in")), ("`raise` as a value", val (.call (.id "raise") [a])),
   ("a field set", st (.setF "y" "f" a)), ("an element set", st (.setAt "y" a b)), ("a switch", st (.switch a [] none)),
   ("a break", .body [.loop [.brk]]), ("a while", st (.whileS a [])), ("a value that nothing keeps", st (.run a)),
   ("a raise of two", st (.run (.call (.id "raise") [a, b]))),
   ("continue outside a loop", st .cont), ("continue after a loop", .body [.loop [], .cont]), ("continue in a check", item (.record [] "R" [] [] [.cont])),
   ("a variable only annotated that is a parameter", item (func "f" ["x"] [.decl "x" "T" none])),
   ("a variable only annotated", st (.decl "y" "int" none)), ("a type that isn't noted", st (.decl "y" "T" (some a))),
   ("a function twice", .file { items := [func "f" [] [], func "f" [] []] }), ("a parameter twice", item (func "f" ["x", "x"] [])),
   ("a field twice", item (.record [] "R" [] [("f", T), ("f", T)] [])), ("a type parameter twice", item (.alias [] "N" ["A", "A"] T)),
   ("an import twice", .file { imports := [("m", ".", "m"), ("m", ".", "n")] }),
   ("a function that is an import", .file { imports := [("f", ".", "m")], items := [func "f" [] []] }),
   ("a class that is `rt`", item (.record [] "rt" [] [] [])), ("an export that isn't there", .file { all := ["g"] }),
   ("a field of two underscores", item (.record [] "R" [] [("__f", T)] [])), ("a field `self`", item (.record [] "R" [] [("self", T)] [])),
   ("a name that a class would change", item (.record [] "R" [] [] [.set "y" (.id "__g")])),
   ("a member that a class would change", item (.record [] "R" [] [] [.set "y" (.mem a "__g")])),
   ("parameters without types", item (.func [] ⟨"f", [("x", "")], []⟩ [] T)),
   ("a package that isn't imported by points", .file { rt := "a" }), ("literals of none", item (.alias [] "N" [] (.lits []))),
   ("a union of none", item (.alias [] "N" [] (.union [])))]

/-! ## Faults -/

/-- Faults that no text shows. -/
def harmless : List (String × String) :=
  [("escape: delete", "Python reads the character in the literal as itself"),
   ("escape: beyond ASCII", "Python reads the character in the literal as itself")]

def faultyText (F : String) (o : Of) : String :=
  have : PythonFaulty.Fault := ⟨F⟩
  match o with
  | .body b _ => "\n".intercalate (b.flatMap PythonFaulty.sLines)
  | .file f => PythonFaulty.fileText f
  | .rt b => "\n".intercalate (b.flatMap PythonFaulty.rtLines)
  | .runtime items => "\n".intercalate (items.flatMap (fun i => ["", ""] ++ PythonFaulty.rtItemLines i) ++ [""])

def faults (seed : Nat) : IO Nat := do
  let rand ← IO.mkRef ([] : List Case)
  random seed 600 fun k => rand.modify (k :: ·)
  let groups := [pairs, typeCases, lexical, numberCases, fileCases, ← rand.get]
  emit [("faults", ja (PythonFaulty.faults.map .str)), ("harmless", Json.mkObj (harmless.map fun (f, w) => (f, Json.str w)))]
  let mut n := 0
  for cases in groups do
    -- (of each part's trees, a fault is done with once it has some texts that differ)
    let mut seen : Std.HashMap String Nat := {}
    for k in cases do
      let real := text k.of
      unless faultyText "" k.of == real do throw <| IO.userError s!"PythonFaulty.lean writes {k.id} otherwise than PySyntax.lean does:\n{faultyText "" k.of}\n{real}"
      for f in PythonFaulty.faults do
        if seen.getD f 0 ≥ 30 then continue
        let t := faultyText f k.of
        if t != real then
          emit ([("fault", Json.str f)] ++ fields k t ++ (match k.run with | some v => [("value", v)] | none => []))
          seen := seen.insert f (seen.getD f 0 + 1)
          n := n + 1
  return n

end PrinterTest.Python

open PrinterTest.Python in
def main (args : List String) : IO UInt32 := do
  let num (s : String) : IO Nat := match s.toNat? with | some n => pure n | none => throw <| IO.userError s!"not a number: {s}"
  let words : IO Unit := emit [("keywords", ja (keywords.map .str))]
  let send (cases : List Case) : IO Unit := do
    cases.forM fun k => emit (line k)
    done cases.length
  match args with
  | ["pairs"] => send pairs
  | ["types"] => send typeCases
  | ["files"] => send fileCases
  | ["lexical"] => words; send lexical
  | ["numbers"] => send numberCases
  | ["limits"] => send limitCases
  | ["random", seed, count] =>
    random (← num seed) (← num count) fun k => emit (line k)
    done (← num count)
  -- (says by itself what it found: there is nothing for Python to read)
  | ["refused"] =>
    let taken := refused.filter fun (_, o) => (odd o).isEmpty
    for (n, o) in taken do IO.eprintln s!"{n}: not refused\n{(text o).take 400}"
    IO.eprintln s!"printer python refused: {refused.length} trees; {taken.length} failures"
    return if taken.isEmpty then 0 else 1
  | ["faults", seed] => done (← faults (← num seed))
  | _ => throw <| IO.userError "Python.lean pairs|types|files|lexical|numbers|limits|random <seed> <count>|refused|faults <seed>"
  return 0
