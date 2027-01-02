import Leanto.Backend.Ruby.RbRtTree
import tests.printer.Common
import tests.printer.RubyFaulty
/-!
# Ruby's printer against Ruby's parser

`lean --run Ruby.lean <part> [<seed> <count>]` writes what ruby/check.rb reads: for each tree, what the printer writes (a method's body, a
whole file, or rt.rb) and the tree as Prism is to find it. Nothing here reads text: leanto's reader has no part in it.

Parts: `pairs` (every form in every operand position of every other, and of every statement, the runtime's statements too), `files` (items,
whole files, and rt.rb's tree), `lexical` and `numbers` (which are also run), `limits`, `random`, `refused` (what `RbFile.odd` has to refuse,
which nothing else sees), and `faults` (the printer with one fault at a time, each of which has to be found).

A tree that `RbFile.odd` takes has to be a text that Ruby also compiles, in a thread, which parsing alone doesn't say.
-/
open Lean Leanto.Backend.Ruby PrinterTest
open Leanto.Backend.Check.Code (X S Fun)
open Leanto.Backend (Dyn.Rt.Stm)

namespace PrinterTest.Ruby

/-! ## The JSON of a tree, as ruby/check.rb says it

What each form of the tree means, in the words of Prism: an operator, an index or an assignment to a field is a method's call. -/

def ja (l : List Json) : Json := .arr l.toArray
def node (tag : String) (rest : List Json) : Json := ja (.str tag :: rest)
def opt {α} (f : α → Json) : Option α → Json | none => .null | some a => f a

def constj (c : String) : Json := node "const" [.str c]
/-- A name, which can be that of a constant or of `true`, `false` and `nil`. -/
def idj (x : String) : Json := if x == "true" || x == "false" || x == "nil" || x == "self" then node x []
  else if x.startsWith "@" then node "ivar" [.str x] else node "name" [.str x]
def intj (n : Int) : Json := node "int" [.str ((if n < 0 then "-" else "") ++ String.ofList (Nat.toDigits 16 n.natAbs))]
def strj (s : String) : Json := node "str" [.str s]
def symj (s : String) : Json := node "sym" [.str s]
def sendj (recv : Option Json) (name : String) (args : List Json) (block : Option Json := none) : Json :=
  node "send" [recv.getD .null, .str name, ja args, block.getD .null]
def blockj (params : List String) (body : List Json) : Json := ja [ja (params.map .str), ja body]

/-- `Rt.f` and `::A::f` are a method of a module. -/
def callee (x : String) : Option Json × String :=
  if x.startsWith "Rt." then (some (constj "Rt"), (x.drop 3).toString)
  else if x.startsWith "::" then match (x.splitOn "::").reverse with
    | f :: m => (some (constj ("::".intercalate m.reverse)), f)
    | [] => (none, x)
  else (none, x)

partial def ej (e : X) : Json :=
  let es (l : List X) : List Json := l.map ej
  -- a function among the arguments is the block
  let given (recv : Option Json) (name : String) (l : List X) : Json :=
    let block := l.findSome? fun | .obj "lambda" [(v, q)] => some (blockj [v] [ej q]) | _ => none
    sendj recv name (es (l.filter (!· matches .obj "lambda" _))) block
  match e with
  | .id x | .cls x => if e matches .cls _ || x.startsWith "::" then constj x else idj x
  | .int n _ => intj n
  | .str s => strj s
  | .sym s => symj s
  | .un "-" (.int n _) => intj (-n)
  | .un "!" e => sendj (some (ej e)) "!" []
  | .un "-" e => sendj (some (ej e)) "-@" []
  | .bin "&&" a b => node "and" [ej a, ej b]
  | .bin "||" a b => node "or" [ej a, ej b]
  | .bin o a b => sendj (some (ej a)) o [ej b]
  | .cond q a b => node "ternary" [ej q, ej a, ej b]
  | .mem e f => sendj (some (ej e)) f []
  | .idx e i => sendj (some (ej e)) "[]" [ej i]
  | .slice e i n => sendj (some (ej e)) "[]" [ej i, ej n]
  | .arr l => node "array" [ja (es l)]
  | .dots e => node "splat" [ej e]
  | .kw f e => node "kw" [symj f, ej e]
  | .isNull e => sendj (some (ej e)) "nil?" []
  | .isA e cs _ => sendj (some (ej e)) "is_a?" (cs.map constj)
  | .new c l => sendj (some (constj c)) "new" (es l)
  | .call (.id ".tap") (e :: l) => given (some (ej e)) "tap" l
  | .call (.id "&") l => node "yield" [ja (es l)]
  | .obj "" fs => node "hash" [ja (fs.map fun (f, e) => ja [symj f, ej e])]
  | .call (.id x) l => let (r, f) := callee x; given r f l
  | .call (.mem e f) l => given (some (ej e)) f l
  | _ => node "no text" []

partial def sj (s : S) : List Json :=
  let body (b : List S) : Json := ja (b.flatMap sj)
  match s with
  | .set x e => [node "set" [.str x, ej e]]
  | .ret e => [node "ret" [ej e]]
  | .run e => [ej e]
  | .cont => [node "next" []]
  | .loop b => [node "while" [node "true" [], body b]]
  | .ifS q a b => [node "if" [ej q, body a, body b]]
  | .switch e cs d => [node "case" [ej e, ja (cs.map fun (ls, _, b) => ja [ja (ls.map ej), body b]), body (d.getD [])]]
  | _ => [node "no text" []]
def bj (b : List S) : Json := ja (b.flatMap sj)

def defj (name : String) (params : List String) (keywords : List (String × Json)) (body : List Json) : Json :=
  node "def" [.str name, ja (params.map .str), ja (keywords.map fun (k, d) => ja [.str k, d]), ja body]
def classj (name : String) (of : Option String) (body : List Json) : Json := node "class" [.str name, opt constj of, ja body]
def modulej (name : String) (body : List Json) : Json := node "module" [.str name, ja body]
def symsj (l : List String) : List Json := l.map symj
def assign (f : String) (e : Json) : Json := node "ivarset" [.str ("@" ++ f), e]
/-- `with`, which makes a copy with other values for some fields. -/
def withj (name : String) (fields : List String) : Json :=
  defj "with" [] (fields.map fun f => (f, idj ("@" ++ f))) [sendj (some (constj name)) "new" (fields.map idj)]

def classItemj (c : RbClass) : Json :=
  classj c.name (some "Rt::Record") <|
    c.of.toList.map (fun m => sendj none "include" [constj m]) ++
    (if c.fields.isEmpty then [] else
      [sendj none "attr_reader" (symsj c.fields),
       defj "initialize" c.fields [] ((c.fields.zip c.inits).map fun (f, e) => assign f (ej e))] ++
      (if c.copies then [withj c.name c.fields] else []))
def valuesj (vs : List String) : Json := sendj (some (node "array" [ja (symsj vs)])) "freeze" []
def itemj : RbItem → Json
  | .enum _ n vs => modulej n [node "casgn" [.str "VALUES", valuesj vs]]
  | .cls c => classItemj c
  | .union _ n cs => modulej n (cs.map classItemj)
def methodj (f : Fun) : Json := defj f.name f.args [] (f.body.flatMap sj)
def requirej (s : String) : Json := sendj none "require_relative" [strj s]
def selfj (body : List Json) : Json := node "sclass" [node "self" [], ja body]

def filej (f : RbFile) : Json :=
  let fns := f.fns.map fun (_, g) => methodj g
  let hidden := if f.hidden.isEmpty then [] else node "name" [.str "private"] :: f.hidden.map methodj
  let body : List Json := node "casgn" [.str "Rt", constj "Leanto::Rt"] :: f.items.map itemj ++
    if fns.isEmpty && hidden.isEmpty then [] else [selfj (fns ++ hidden)]
  node "file" [ja ((f.rt :: f.requires.map (·.2)).map requirej ++ f.modules.foldr (fun m b => [modulej m b]) body)]

/-- The comments, which are not code: what the items are said to be. -/
def classComments (c : RbClass) : List String := c.doc
def itemComments : RbItem → List String
  | .enum d _ vs => d ++ [s!"One of {", ".intercalate (vs.map (":" ++ ·))}."]
  | .cls c => c.doc ++ if c.fields.isEmpty || !c.copies then [] else ["A copy with other values for some fields."]
  | .union d n cs => d ++ [s!"{n} is one of {", ".intercalate (cs.map (·.name))}."] ++
      cs.flatMap fun c => c.doc ++ if c.fields.isEmpty || !c.copies then [] else ["A copy with other values for some fields."]
def fileComments (f : RbFile) : List String := f.items.flatMap itemComments ++ f.fns.flatMap (·.1)

/-! ### The runtime's tree -/

partial def rj : RtS → List Json
  | .set x _ e => [node "set" [.str x, ej e]]
  | .unpack [x] e => [node "multi" [ja [.str x], .bool true, ej e]]
  | .unpack [] e => [node "multi" [ja [], .bool true, ej e]]
  | .unpack xs e => [node "multi" [ja (xs.map .str), .bool false, ej e]]
  | .push x e => [sendj (some (idj x)) "<<" [ej e]]
  | .run e => [ej e]
  | .setAt x i e => [sendj (some (idj x)) "[]=" [ej i, ej e]]
  | .setF x f e => [sendj (some (idj x)) (f ++ "=") [ej e]]
  | .ret e => [node "ret" [ej e]]
  -- (Ruby has no `bare`: both are `raise e`)
  | .raise e _ => [sendj none "raise" [ej e]]
  | .cont => [node "next" []]
  | .ifS q a b => [node "if" [ej q, ja (a.flatMap rj), ja (b.flatMap rj)]]
  | .whileS q b => [node "while" [ej q, ja (b.flatMap rj)]]
  | .forS x e b => [sendj (some (ej e)) "each" [] (some (blockj [x] (b.flatMap rj)))]
  | .tryS b cs h => [node "begin" [ja (b.flatMap rj), ja (cs.map constj), ja (h.flatMap rj)]]
def rbj (b : List RtS) : Json := ja (b.flatMap rj)

def rtFnj (f : RtFn) : Json := defj f.name f.params [] (f.body.flatMap rj)
def rtClassj (c : RtClass) : Json :=
  classj c.name c.of <|
    c.includes.map (fun m => sendj none "include" [constj m]) ++
    (if c.accessors.isEmpty then [] else [sendj none "attr_accessor" (symsj c.accessors)]) ++
    (if c.fields.isEmpty then [] else
      [sendj none "attr_reader" (symsj c.fields), defj "initialize" c.fields [] (c.fields.map fun f => assign f (idj f))]) ++
    (if c.copies then [withj c.name c.fields] else []) ++
    c.fns.map rtFnj ++ c.aliases.map fun (a, b) => node "alias" [.str a, .str b]

/-! ## Trees and their lines -/

inductive Of where
  | body (b : List S)
  | file (f : RbFile)
  /-- statements that only the runtime has, in a method -/
  | rt (b : List RtS)
  | classes (l : List RtClass)
  | fns (l : List RtFn)
  /-- rt.rb -/
  | runtime
  deriving Inhabited

structure Case where
  id : String
  of : Of
  /-- the value that running it has to give -/
  run : Option Json := none
  deriving Inhabited

/-- A tree as a file, to ask `RbFile.odd` of it. (The runtime is not asked.) -/
def asFile : Of → Option RbFile
  | .body b => some { modules := ["M"], fns := [([], ⟨"f", [("x", "")], b⟩)] }
  | .file f => some f
  | _ => none
def odd (o : Of) : List String := match asFile o with | some f => f.odd | none => []

def written (b : List S) : String := "\n".intercalate (b.flatMap S.lines)
def text : Of → String
  | .body b => written b
  | .file f => f.text
  | .rt b => "\n".intercalate (b.flatMap rtLines)
  | .classes l => "\n".intercalate (sep (l.map RtClass.lines))
  | .fns l => "\n".intercalate (sep (l.map RtFn.lines))
  | .runtime => rtText
def kind : Of → String | .body .. | .rt _ => "body" | .file _ => "file" | .classes _ | .fns _ => "items" | .runtime => "runtime"
def tree : Of → Json
  | .body b => bj b
  | .file f => filej f
  | .rt b => rbj b
  | .classes l => ja (l.map rtClassj)
  | .fns l => ja (l.map rtFnj)
  | .runtime => node "file" [ja [modulej "Leanto" [modulej "Rt" (rtClasses'.map rtClassj ++ [selfj (rtFns.map rtFnj)])]]]
def classDocs (c : RtClass) : List String := c.doc ++ c.fns.flatMap (·.doc)
def comments : Of → Option (List String)
  | .file f => some (fileComments f)
  | .classes l => some (l.flatMap classDocs)
  | .fns l => some (l.flatMap (·.doc))
  | .runtime => some (rtClasses'.flatMap classDocs ++ rtFns.flatMap (·.doc))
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

def binOps : List String := ["||", "&&", "==", "!=", "<", "<=", ">", ">=", "^", "&", ">>", "+", "-", "*", "/", "%"]
def unOps : List String := ["!", "-"]
def lambda (v : String) (q : X) : X := .obj "lambda" [(v, q)]

/-- One of every form that can stand anywhere, with every operator. -/
def children : List (String × X) :=
  [("name", a), ("true", .id "true"), ("false", .id "false"), ("nil", .id "nil"), ("class", .cls "C"), ("qualified class", .cls "A::C"),
   ("class from the top", .cls "::A::C"), ("class as a name", .id "::A::C"),
   ("int", .int 5), ("zero", .int 0), ("str", .str "s"), ("symbol", .sym "s"), ("negated int", .un "-" (.int 5)),
   ("negated zero", .un "-" (.int 0)), ("and of an int", .bin "&" b (.int 255)), ("sum with an int", .bin "+" b (.int 5)),
   ("is nil", .isNull b), ("is not nil", .un "!" (.isNull b)), ("is_a", .isA b ["C"] none), ("is_a qualified", .isA b ["::A::C"] none),
   ("not is_a", .un "!" (.isA b ["C"] none))] ++
  unOps.map (fun o => (s!"un {o}", X.un o b)) ++
  binOps.map (fun o => (s!"bin {o}", X.bin o b c)) ++
  [("ternary", .cond b c d), ("call", .call (.id "f") [c]), ("call none", .call (.id "f") []), ("call two", .call (.id "f") [c, d]),
   ("call of the runtime", .call (.id "Rt.f") [c]), ("call of another file", .call (.id "::A::B::f") [c]),
   ("call with a keyword", .call (.id "f") [c, .kw "k" d]), ("call with a splat", .call (.id "f") [.dots c]),
   ("call of a method", .call (.mem b "g") [c]), ("call of a method of none", .call (.mem b "g") []),
   ("call with a block", .call (.mem b "map") [lambda "v" c]), ("call with an argument and a block", .call (.mem b "map") [c, lambda "v" d]),
   ("call of a name with a block", .call (.id "f") [lambda "v" c]), ("tap", .call (.id ".tap") [b, lambda "v" c]),
   ("new", .new "C" [b]), ("new none", .new "Rt::C" []),
   ("mem", .mem b "g"), ("idx", .idx b c), ("slice", .slice b c d),
   ("arr none", .arr []), ("arr one", .arr [b]), ("arr two", .arr [b, c]), ("arr with a splat", .arr [.dots b, c])]

/-- Every operand position of every form. -/
def places : List (String × (X → X)) :=
  unOps.map (fun o => (s!"un {o}", fun x => X.un o x)) ++
  binOps.flatMap (fun o => [(s!"left of {o}", (X.bin o · d)), (s!"right of {o}", (X.bin o d ·))]) ++
  binOps.flatMap (fun o => [(s!"middle of {o}", (fun x => X.bin o (.bin o d x) c)), (s!"right of the right of {o}", (fun x => X.bin o d (.bin o c x)))]) ++
  [("masked", (.bin "&" · (.int 15))), ("asked if nil", .isNull), ("asked if a class", (.isA · ["C"] none)),
   ("condition", (.cond · c d)), ("then", (.cond c · d)), ("else", (.cond c d ·)),
   ("argument", (fun x => .call (.id "f") [x])), ("first argument", fun x => .call (.id "f") [x, c]),
   ("second argument", fun x => .call (.id "f") [c, x]), ("keyword", fun x => .call (.id "f") [.kw "k" x]),
   ("splatted", fun x => .call (.id "f") [.dots x]), ("receiver", fun x => .call (.mem x "g") [d]),
   ("receiver of none", fun x => .call (.mem x "g") []), ("method's argument", fun x => .call (.mem d "g") [x]),
   ("receiver of a block", fun x => .call (.mem x "map") [lambda "v" d]), ("block's body", fun x => .call (.mem d "map") [lambda "v" x]),
   ("argument before a block", fun x => .call (.mem d "map") [x, lambda "v" c]), ("tapped", fun x => .call (.id ".tap") [x, lambda "v" c]),
   ("tap's body", fun x => .call (.id ".tap") [d, lambda "v" x]),
   ("new argument", fun x => .new "C" [x]), ("member", (.mem · "f")), ("indexed", (.idx · d)), ("index", (.idx d ·)),
   ("sliced", (.slice · c d)), ("start", (.slice d · c)), ("length", (.slice d c ·)),
   ("element", fun x => .arr [x]), ("second element", fun x => .arr [c, x]), ("splatted element", fun x => .arr [.dots x])]

/-- Every position of an expression in a statement. -/
def statementPlaces : List (String × (X → List S)) :=
  [("set", fun x => [.set "y" x]), ("return", fun x => [.ret x]), ("run", fun x => [.run x]),
   ("run after a name", fun x => [.run a, .run x]), ("run before a name", fun x => [.run x, .run a]),
   ("if", fun x => [.ifS x [.ret a] []]), ("if with else", fun x => [.ifS x [.ret a] [.ret b]]),
   ("elsif", fun x => [.ifS a [.ret a] [.ifS x [.ret b] []]]), ("in a loop", fun x => [.loop [.run x, .cont]]),
   ("in a branch", fun x => [.ifS a [.run x] [.run x]]), ("case", fun x => [.switch x [([.sym "s"], none, [.ret a])] none]),
   ("in a case", fun x => [.switch a [([.sym "s"], none, [.run x])] (some [.run x])])]

def arm (b : List S) : List X × Option String × List S := ([.sym "s"], none, b)

/-- Statements of every form, each of which has to be what it is wherever it stands. -/
def statements : List (String × S) :=
  [("set", .set "y" a), ("return", .ret a), ("run", .run a), ("run a minus", .run (.un "-" a)), ("run a not", .run (.un "!" a)),
   ("run an array", .run (.arr [a])), ("run parentheses", .run (.bin "+" (.bin "+" a b) c)), ("run a ternary", .run (.cond a b c)),
   ("run a symbol", .run (.sym "s")), ("run a class from the top", .run (.cls "::A")), ("run a call", .run (.call (.id "f") [])),
   ("loop", .loop [.cont]), ("empty loop", .loop []), ("loop in a loop", .loop [.loop [.cont], .cont]),
   ("if", .ifS a [.ret a] []), ("if of nothing", .ifS a [] []), ("if else", .ifS a [.ret a] [.ret b]), ("else only", .ifS a [] [.ret b]),
   ("elsif", .ifS a [] [.ifS b [.ret b] []]), ("elsif else", .ifS a [.ret a] [.ifS b [] [.ret b]]),
   ("else with an if and more", .ifS a [] [.ifS b [] [], .ret c]), ("else with more and an if", .ifS a [] [.set "y" c, .ifS b [] []]),
   ("if in a then", .ifS a [.ifS b [.ret b] []] [.ret c]),
   ("case", .switch a [arm [.ret b]] none), ("case of nothing", .switch a [arm []] none),
   ("case with a default", .switch a [arm [.ret b]] (some [.ret c])), ("case with an empty default", .switch a [arm [.ret b]] (some [])),
   ("case with an if as default", .switch a [arm [.ret b]] (some [.ifS c [.ret d] []])),
   ("case with an if and more as default", .switch a [arm []] (some [.ifS c [] [], .ret d])),
   ("case of two arms", .switch a [arm [.ret b], ([.cls "C", .str "t"], none, [.ret c])] none)]

def pairs : List Case :=
  (places.flatMap fun (pn, p) => children.map fun (cn, x) => { id := s!"{cn} as {pn}", of := .body [.ret (p x)] }) ++
  (statementPlaces.flatMap fun (pn, p) => children.map fun (cn, x) => { id := s!"{cn} in {pn}", of := .body (p x) }) ++
  (statements.flatMap fun (sn, s) => statements.map fun (fn, f) => { id := s!"{sn} before {fn}", of := .body [s, f] }) ++
  (statements.flatMap fun (sn, s) =>
    [("a branch", [S.ifS a [s] []]), ("an else", [S.ifS a [] [s]]), ("an elsif", [S.ifS a [] [.ifS b [s] []]]), ("a loop", [S.loop [s]]),
     ("an arm", [S.switch a [arm [s]] none]), ("a default", [S.switch a [arm []] (some [s])]),
     ("an else before more", [S.ifS a [] [s, .ret d], .ret c])].map fun (wn, w) => { id := s!"{sn} in {wn}", of := .body w }) ++
  rtPairs
where
  /-- The runtime's statements, and its forms. -/
  rtPairs : List Case :=
    let forms : List (String × X) :=
      children ++ [("hash", .obj "" [("g", b)]), ("hash none", .obj "" []), ("yield", .call (.id "&") [b]), ("yield none", .call (.id "&") []),
        ("instance variable", .id "@f"), ("self", .id "self")]
    let places : List (String × (X → List RtS)) :=
      [("set", fun x => [.set "y" none x]), ("unpacked", fun x => [.unpack ["y", "z"] x]), ("unpacked to one", fun x => [.unpack ["y"] x]),
       ("pushed", fun x => [.push "y" x]), ("run", fun x => [.run x]), ("set at", fun x => [.setAt "y" x a]),
       ("set at's value", fun x => [.setAt "y" a x]), ("field", fun x => [.setF "y" "f" x]), ("return", fun x => [.ret x]),
       ("raise", fun x => [.raise x]), ("bare raise", fun x => [.raise x true]), ("if", fun x => [.ifS x [.cont] []]),
       ("while", fun x => [.whileS x [.cont]]), ("for", fun x => [.forS "y" x [.cont]]),
       ("hash value", fun x => [.ret (.obj "" [("g", x)])]), ("yielded", fun x => [.ret (.call (.id "&") [x])])]
    let statements : List (String × RtS) :=
      [("set", .set "y" none a), ("unpack", .unpack ["y", "z"] a), ("unpack none", .unpack [] a), ("push", .push "y" a), ("run", .run a),
       ("run a hash", .run (.obj "" [("g", a)])), ("set at", .setAt "y" a b), ("set field", .setF "y" "f" a), ("return", .ret a),
       ("raise", .raise a), ("bare raise", .raise a true), ("next", .cont), ("if", .ifS a [.cont] []), ("if of nothing", .ifS a [] []),
       ("if else", .ifS a [] [.cont]), ("else if", .ifS a [] [.ifS b [.cont] []]), ("while", .whileS a []), ("for", .forS "y" a []),
       ("try", .tryS [.ret a] ["E"] [.ret b]), ("try of two", .tryS [] ["E", "::F"] [])]
    (places.flatMap fun (pn, p) => forms.map fun (cn, x) => { id := s!"{cn} in the runtime's {pn}", of := .rt [.whileS a (p x)] }) ++
    (statements.flatMap fun (sn, s) => statements.map fun (fn, f) => { id := s!"the runtime's {sn} before {fn}", of := .rt [.whileS a [s, f]] }) ++
    (statements.flatMap fun (sn, s) =>
      [("a branch", [Dyn.Rt.Stm.ifS a [s] []]), ("an else", [.ifS a [] [s]]), ("a while", [.whileS a [s]]), ("a for", [.forS "y" a [s]]),
       ("a try", [.tryS [s] ["E"] []]), ("a handler", [.tryS [] ["E"] [s]])].map fun (wn, w) =>
        { id := s!"the runtime's {sn} in {wn}", of := .rt [.whileS a w] })

/-! ## Lexical boundaries, and numbers -/

def strV (s : String) : Json := Json.mkObj [("str", codes s)]

/-- Words that Ruby has a use for, and names that it might take for one; `odd` says which of them a file can have, and those have to be
read as names. -/
def words : List String :=
  keywords ++ reserved ++ ["__ENCODING__", "__LINE__", "__FILE__", "BEGIN", "END", "defined", "__method__", "__dir__", "_", "__", "_1",
    "_2", "_9", "_0", "_10", "_1a", "it", "a1", "puts", "print", "p", "lambda_", "proc_", "fail", "catch", "throw", "format", "sleep",
    "x", "Z", "self_", "if_", "attr_reader", "include", "require_relative", "private_", "module_function", "using", "refine", "and_", "or_"]

/-- Every character beyond ASCII that a name may have. (All of the first plane, and of the others one in a thousand.) -/
def nameChars : List Char := (List.range 0x110000).filterMap fun n =>
  if n ≥ 0x80 && n.isValidChar && (n < 0x10000 || n % 1009 == 0) then some (Char.ofNat n) else none
partial def chunks {α} (n : Nat) (l : List α) : List (List α) := if l.isEmpty then [] else l.take n :: chunks n (l.drop n)
def uses (x : String) : List (String × List S) :=
  [("set", [.set x a, .set "y" (.id x)]), ("read", [.set "y" (.id x)]), ("member", [.set "y" (.mem a x)]),
   ("method", [.set "y" (.call (.id x) [])]), ("keyword", [.set "y" (.call (.id "f") [.kw x a])]),
   ("block's", [.set "y" (.call (.mem a "fold") [b, lambda x (.id x)])]), ("symbol", [.set "y" (.sym x)])]
def fileUses (x : String) : List (String × RbFile) :=
  [("a method", { modules := ["M"], fns := [([], ⟨x, [], []⟩)] }),
   ("a parameter", { modules := ["M"], fns := [([], ⟨"f", [(x, "")], [.ret (.id x)]⟩)] }),
   ("a field", { modules := ["M"], items := [.cls { name := "R", fields := [x], inits := [.id x], copies := true }] }),
   ("a class", { modules := ["M"], items := [.cls { name := x }] }), ("a module", { modules := [x] }),
   ("an enum", { modules := ["M"], items := [.enum [] "E" [x]] })]

/-- Methods and fields of names that start with a capital beyond ASCII. -/
def capitalMethods : List Case := ["Δ", "ǅ", "Ñx"].flatMap fun x =>
  [{ id := s!"the method {x}", of := .file { modules := ["M"], fns := [([], ⟨x, [], []⟩), ([], ⟨"f", [], [.ret (.call (.id x) [])]⟩)] } },
   { id := s!"the field {x}", of := .body [.set "y" (.mem a x), .set "y" (.call (.mem a x) [b])] }]

def lexical : List Case := capitalMethods ++
  (strings.map fun s => { id := s!"the string {reprStr s}", of := .body [.ret (.str s)], run := some (strV s) }) ++
  -- (those that `odd` takes: the others are among what is refused)
  (words.eraseDups.flatMap fun x =>
    ((uses x).map fun (n, u) => ({ id := s!"the word {x}: {n}", of := .body u } : Case)) ++
    ((fileUses x).map fun (n, f) => ({ id := s!"the word {x}: {n}", of := .file f } : Case))).filter (fun k => (odd k.of).isEmpty) ++
  -- (within a name, and at its start where `odd` takes it: many in one tree)
  ((chunks 400 nameChars).zipIdx.map fun (cs, i) =>
    { id := s!"names with the characters from U+{String.ofList (Nat.toDigits 16 cs.head!.toNat)}, {i}", of := .body (cs.flatMap fun ch =>
        let s := String.singleton ch
        (if (odd (.body [.set s a])).isEmpty then [S.set s a, .set "y" (.id s)] else []) ++
        [.set "y" (.call (.id s) []), .set "y" (.mem a s)] ++
        [.set ("a" ++ s) a, .set "y" (.mem a ("a" ++ s ++ "a")), .set "y" (.sym ("a" ++ s))]) })

def large : List Nat := [10 ^ 640, 10 ^ 4300, 10 ^ 5000, 2 ^ 20000 - 1]
def numberCases : List Case :=
  (numbers ++ large.map Int.ofNat ++ large.map fun n => -Int.ofNat n).flatMap fun n =>
    let e : X := if n < 0 then .un "-" (.int n.natAbs) else .int n.toNat
    let shown := if n.natAbs < 10 ^ 40 then toString n else s!"of {n.natAbs.log2 + 1} bits" ++ (if n < 0 then ", negative" else "")
    let hex (n : Int) : Json := Json.mkObj [("hex", Json.str ((if n < 0 then "-" else "") ++ String.ofList (Nat.toDigits 16 n.natAbs)))]
    [{ id := s!"the number {shown}", of := .body [.ret e], run := some (hex n) },
     { id := s!"a member of {shown}", of := .body [.ret (.mem e "numerator")], run := some (hex n) },
     { id := s!"{shown} negated after a member", of := .body [.ret (.un "-" (.mem (.int n.natAbs) "bit_length"))],
       run := some (hex (-(Int.ofNat (if n.natAbs == 0 then 0 else n.natAbs.log2 + 1)))) },
     { id := s!"{shown} as a mask", of := .body [.ret (.bin "&" (.int 0) (.int n.natAbs))], run := some (hex 0) }]

/-! ## Whole files, and the runtime -/

def docLines : List (List String) :=
  [[], ["One line."], ["Two", "lines."], [""], ["", ""], ["a", "", "b"], ["  indented", "    more"], ["ends in a quote\""], ["a\\"],
   ["#{x}"], ["=begin", "=end"], ["__END__"], ["é 😀 \u2028 \u0085"], ["a\uFEFFb"], ["# coding: latin-1"], ["encoding: latin-1"],
   ["frozen_string_literal: false"], ["shareable_constant_value: none"], ["x", "   "], ["trailing  "], ["end"], ["*/ -->"]]

def fn (name : String) (body : List S) : Fun := ⟨name, [("x", "")], body⟩

def someItems : List (String × RbItem) :=
  let r : RbClass := { name := "R", fields := ["f"], inits := [.id "f"] }
  [("enum", .enum [] "E" ["a", "b"]), ("enum of one", .enum ["E."] "E" ["a"]), ("enum of none", .enum [] "E" []),
   ("class", .cls r), ("empty class", .cls { name := "R" }), ("class with copies", .cls { r with copies := true }),
   ("class of two fields", .cls { doc := ["R."], name := "R", fields := ["f", "g"], inits := [.call (.id "Rt.nat") [.id "f", .str "R.f"], .id "g"], copies := true }),
   ("union", .union [] "U" [{ r with name := "A", of := some "U" }, { name := "B", of := some "U" }]),
   ("union of none", .union ["U."] "U" [])] ++
  (List.range docLines.length).flatMap fun i =>
    let doc := docLines[i]!
    [(s!"doc {i} of an enum", .enum doc "E" ["a"]), (s!"doc {i} of a class", .cls { r with doc }),
     (s!"doc {i} of a union", .union doc "U" [{ r with doc, of := some "U" }])]

def file (items : List RbItem := []) (fns : List (List String × Fun) := []) (hidden : List Fun := []) : RbFile := { modules := ["M"], items, fns, hidden }

def fileCases : List Case :=
  (someItems.map fun (n, i) => { id := n, of := .file (file [i]) }) ++
  (someItems.flatMap fun (n, i) => [("a class", RbItem.cls { doc := ["S."], name := "S" }), ("an enum", .enum [] "F" ["z"])].map fun (m, j) =>
    { id := s!"{n} before {m}", of := .file (file [i, j] [([], fn "f" [.ret (.id "x")])]) }) ++
  ((List.range docLines.length).map fun i => { id := s!"doc {i} of a method", of := .file (file [] [(docLines[i]!, fn "f" [.ret (.id "x")]), ([], fn "g" [])]) }) ++
  [{ id := "no items", of := .file (file) },
   { id := "methods", of := .file (file [] [(["F."], fn "f" [.ret (.id "x")]), ([], ⟨"g", [], []⟩), ([], ⟨"h", [("x", ""), ("y", "")], [.ret (.id "y")]⟩)]) },
   { id := "hidden methods only", of := .file (file [] [] [fn "f" [.ret (.id "x")]]) },
   { id := "both kinds", of := .file (file [] [([], fn "f" [.ret (.call (.id "g") [.id "x"])])] [fn "g" [.ret (.id "x")], fn "h" []]) },
   { id := "modules", of := .file { modules := ["Leanto", "A", "B"] } },
   { id := "requires", of := .file { modules := ["M"], rt := "../leanto/rt", requires := [("::A", "../a"), ("::B", "b.rb")] } },
   { id := "rt.rb", of := .runtime },
   { id := "the runtime's classes", of := .classes rtClasses' }, { id := "the runtime's methods", of := .fns rtFns }] ++
  rtClasses'.map (fun c => { id := s!"the runtime's class {c.name}", of := .classes [c] }) ++
  rtFns.map (fun f => { id := s!"the runtime's {f.name}", of := .fns [f] }) ++
  ((List.range docLines.length).flatMap fun i =>
    let doc := docLines[i]!
    let f : RtFn := { doc, name := "f", params := ["x"], body := [.ret (.id "x")] }
    [{ id := s!"doc {i} of a runtime method", of := .fns [f] },
     { id := s!"doc {i} of a runtime class", of := .classes [{ doc, name := "C", fns := [f] }] }]) ++
  [{ id := "a runtime class with everything", of := .classes [everything] },
   { id := "runtime classes with nothing", of := .classes [{ name := "C" }, { name := "D" }] }]
where
  everything : RtClass :=
    { name := "C", of := some "D", includes := ["::E", "F"], accessors := ["p", "q"], fields := ["a", "b"], copies := true,
      fns := [{ name := "==", params := ["o"], body := [] }, { name := "g", body := [] }], aliases := [("eql?", "=="), ("to_s", "g")] }

/-! ## Random trees -/

def names := ["a", "b", "x1", "_y", "head", "len", "int", "rt", "ok", "é", "λ", "puts", "_"]
def someStrings := ["", "a", "\"", "\\", "\n\t\r", "é", "😀", "\u2028", "\x01\x1f\x7f", "#{x}", "#", "\\u0041", "`", "'", "%s", "#@a"]

def leaf : R X := do
  match ← upto 7 with
  | 0 => return .int (← upto 100)
  | 1 => return .str (← pick someStrings)
  | 2 => return .int (2 ^ (← upto 80))
  | 3 => return .id (← pick ["true", "false", "nil"])
  | 4 => return .sym (← pick names)
  | 5 => return .cls (← pick ["C", "A::C", "::A"])
  | _ => return .id (← pick names)

/-- `runtime`: with the forms that only the runtime has, which `odd` refuses. -/
partial def expr (n : Nat) (runtime : Bool := false) : R X := do
  if n == 0 then leaf else
  let e : R X := expr (n - 1) runtime
  let args : R (List X) := do
    let es ← few 3 (do if ← chance 5 then return .dots (← e) else e)
    let kws ← if ← chance 4 then few 3 (do return X.kw (← pick names) (← e)) else pure []
    return es ++ (kws.foldl (fun l k => match k with | .kw f _ => if l.any (fun | .kw g _ => g == f | _ => false) then l else l ++ [k] | _ => l) [])
  match ← upto 18 with
  | 0 => return .un (← pick unOps) (← e)
  | 1 | 2 | 3 => return .bin (← pick binOps) (← e) (← e)
  | 4 => do
    let o ← pick binOps
    let x ← e
    let y ← e
    let z ← e
    return if ← chance 2 then .bin o (.bin o x y) z else .bin o x (.bin o y z)
  | 5 => return .call (.id (← pick ("Rt.f" :: "::A::f" :: names))) (← args)
  | 6 => return .call (.mem (← e) (← pick names)) (← args)
  | 7 => return .mem (← e) (← pick names)
  | 8 => return .idx (← e) (← e)
  | 9 => if runtime then return .slice (← e) (← e) (← e) else return .idx (← e) (← e)
  | 10 => return .arr (← few 4 (do if ← chance 5 then return .dots (← e) else e))
  | 11 => return .cond (← e) (← e) (← e)
  | 12 => return .isNull (← e)
  | 13 => return .isA (← e) [← pick ["C", "::A::C"]] none
  -- (as generated code has it: after the first argument)
  | 14 => do
    let first ← e
    let f ← pick [X.id "f", .id "Rt.map", .mem (.id "a") "fold"]
    return .call f (first :: lambda (← pick ["v", "w", "_y"]) (← e) :: (← few 2 e))
  | 15 => return .call (.id ".tap") [← e, lambda (← pick ["v", "w"]) (← e)]
  | 16 => return .new (← pick ["C", "Rt::Some"]) (← few 3 e)
  | 17 =>
    if !runtime then leaf else
    if ← chance 2 then return .call (.id "&") (← few 2 e) else return .obj "" (← few 2 (do return (← pick ["f", "g"], ← e)))
  | _ => leaf

partial def stmt (loop : Bool) (n : Nat) : R S := do
  let e : R X := expr 3
  let body (l : Bool) : R (List S) := if n == 0 then pure [] else few 3 (stmt l (n - 1))
  match ← upto 12 with
  | 0 | 1 => return .set (← pick names) (← e)
  | 2 => return .ret (← e)
  | 3 => return .run (← e)
  | 4 => if loop then return .cont else return .ret (← e)
  | 5 | 6 =>
    let cs ← (List.range (1 + (← upto 3))).mapM fun _ => do
      let ls ← (List.range (1 + (← upto 3))).mapM fun _ => do pick [X.sym (← pick names), .cls "::A::C", .str (← pick someStrings)]
      return (ls, (none : Option String), ← body loop)
    let d ← if ← chance 2 then some <$> body loop else pure none
    return .switch (← e) cs d
  | 7 => return .loop (← body true)
  | 8 | 9 | 10 =>
    let q ← e
    let a ← body loop
    let b ← if ← chance 3 then (if n == 0 then pure [] else do return [.ifS (← e) (← body loop) (← body loop)]) else body loop
    return .ifS q a b
  | _ => return .set (← pick names) (← e)

partial def rtStmt (n : Nat) : R RtS := do
  let e : R X := expr 3 true
  let body : R (List RtS) := if n == 0 then pure [] else few 3 (rtStmt (n - 1))
  match ← upto 14 with
  | 0 => return .set (← pick names) none (← e)
  | 1 => return .unpack (← few 3 (pick names)) (← e)
  | 2 => return .push (← pick names) (← e)
  | 3 => return .setAt (← pick names) (← e) (← e)
  | 4 => return .setF (← pick names) (← pick names) (← e)
  | 5 => return .ret (← e)
  | 6 => return .raise (← e) (← chance 2)
  | 7 => return .ifS (← e) (← body) (← body)
  | 8 => return .whileS (← e) (← body)
  | 9 => return .forS (← pick names) (← e) (← body)
  | 10 => return .tryS (← body) (← few 3 (pick ["E", "::F"])) (← body)
  | _ => return .run (← e)

def distinct (l : List String) := l.eraseDups

def cls (name : String) (of : Option String) : R RbClass := do
  let fields := distinct (← few 4 (pick ["f", "g", "h", "é", "size"]))
  let inits ← fields.mapM fun _ => expr 2
  return { doc := ← few 3 (pick ["", "a", "é", "  b", "\\"]), name, of, fields, inits, copies := !fields.isEmpty && (← chance 2) }

def item (name : String) : R RbItem := do
  let doc ← few 3 (pick ["", "a", "é", "  b", "#{x}"])
  match ← upto 3 with
  | 0 => return .enum doc name (distinct (← few 4 (pick names)))
  | 1 => return .cls (← cls name none)
  | _ =>
    let cs ← (List.range (← upto 3)).mapM fun i => cls s!"K{i}" (some name)
    return .union doc name cs

def method (name : String) : R Fun := do
  let ps := distinct (← few 4 (pick names))
  return ⟨name, ps.map (·, ""), ← few 4 (stmt false 2)⟩

def random (seed count : Nat) (each : Case → IO Unit) : IO Unit := do
  let mut g := mkStdGen seed
  for i in List.range count do
    let (o, g') := (do
      match ← upto 7 with
      | 0 =>
        let items ← (List.range (← upto 5)).mapM fun i => item s!"N{i}"
        let fns ← (List.range (← upto 3)).mapM fun i => do return ((← few 2 (pick ["", "F."])), ← method s!"f{i}")
        let hidden ← (List.range (← upto 2)).mapM fun i => method s!"g{i}"
        return Of.file { modules := ["M"], items, fns, hidden }
      | 1 => return .rt [.whileS (.id "a") ((← rtStmt 2) :: (← few 2 (rtStmt 1)))]
      | _ => return .body ((← stmt false 2) :: (← few 2 (stmt false 1))) : R Of).run g
    g := g'
    each { id := s!"random {i}", of := o }

/-! ## What has to be refused

Each would be read as another tree, or not at all, or not be compiled. -/

def nest (n : Nat) (f : α → α) (x : α) : α := match n with | 0 => x | n + 1 => nest n f (f x)

/-- The trees at the limits of what Ruby compiles: at `n`, by what they are made of. The largest that `odd` takes has to compile, and one
more has to be refused. -/
def limits : List (String × (Nat → Of)) :=
  let val (e : X) : Of := .body [.ret e]
  [("statements in statements", fun n => .body [nest n (fun s => .ifS a [s] []) (.ret a)]),
   ("statements with an else", fun n => .body [nest n (fun s => .ifS a [.ret b] [s, .ret c]) (.ret a)]),
   ("loops", fun n => .body [nest n (fun s => .loop [s]) .cont]),
   ("cases", fun n => .body [nest n (fun s => .switch a [arm [s]] none) (.ret a)]),
   ("an elsif chain", fun n => .body [nest n (fun s => .ifS a [.ret a] [s]) (.ret b)]),
   ("a sum", fun n => val (nest n (fun e => .bin "+" e b) a)),
   ("sums in sums", fun n => val (nest n (fun e => .bin "+" b e) a)),
   ("a chain of `&&`", fun n => val (nest n (fun e => .bin "&&" e b) a)),
   ("members", fun n => val (nest n (fun e => .mem e "f") a)),
   ("calls in calls", fun n => val (nest n (fun e => .call (.id "f") [e]) a)),
   ("new in new", fun n => val (nest n (fun e => .new "C" [e]) a)),
   ("blocks", fun n => val (nest n (fun e => .call (.id "f") [a, lambda "v" e]) a)),
   ("ternaries", fun n => val (nest n (fun e => .cond a b e) c)),
   ("arrays", fun n => val (nest n (fun e => .arr [e]) a)),
   ("nots", fun n => val (nest n (fun e => .un "!" e) a)),
   ("a class's field", fun n => .file { modules := ["M"], items := [.cls { name := "R", fields := ["f"], inits := [nest n (fun e => .call (.id "f") [e]) a] }] }),
   ("modules", fun n => .file { modules := List.replicate n "A" })]

/-- The largest `n` that `odd` takes, between two and `most`. -/
partial def largest (of : Nat → Of) (lo hi : Nat) : Nat :=
  if hi ≤ lo then lo else
  let m := (lo + hi + 1) / 2
  if (odd (of m)).isEmpty then largest of m hi else largest of lo (m - 1)
def most : Nat := 3000

def limitCases : List Case := limits.map fun (n, of) =>
  let m := largest of 2 most
  { id := s!"{n}: {m}, the most", of := of m }

def refused : List (String × Of) :=
  let st (s : S) : Of := .body [s]
  let val (e : X) : Of := .body [.ret e]
  let item (i : RbItem) : Of := .file (file [i])
  let meth (name : String) (params : List String) (body : List S) : Of := .file (file [] [([], ⟨name, params.map (·, ""), body⟩)])
  let cls (c : RbClass) : Of := item (.cls c)
  let doc (l : String) : List (String × Of) :=
    [("an enum's", item (.enum [l] "E" [])), ("a class's", cls { name := "R", doc := [l] }), ("a union's", item (.union [l] "U" [])),
     ("a method's", .file (file [] [([l], fn "f" [])]))].map fun (n, o) => (s!"{n} comment with {reprStr l}", o)
  (limits.map fun (n, of) => (s!"{n}: one more than the most", of (largest of 2 most + 1))) ++
  -- names
  ([("a name that is a word", "def"), ("a name with a space", "a b"), ("a name that is empty", ""), ("a name that starts with a digit", "1a"),
    ("a name with a point", "a."), ("a numbered parameter", "_1"), ("__LINE__", "__LINE__"), ("__FILE__", "__FILE__"),
    ("__ENCODING__", "__ENCODING__"), ("a capital", "Ab")].flatMap fun (n, x) =>
    [(s!"{n}: a variable", val (.id x)), (s!"{n}: set", st (.set x a)), (s!"{n}: a method called", val (.call (.id x) [])),
     (s!"{n}: a block's", val (.call (.mem a "map") [lambda x a])), (s!"{n}: a parameter", meth "f" [x] []),
     (s!"{n}: a method", meth x [] []), (s!"{n}: a field", cls { name := "R", fields := [x], inits := [a] })]) ++
  -- (a method or a field can have a capital beyond ASCII: a variable can't)
  ([("a capital beyond ASCII", "Δ"), ("a title case letter", "ǅ")].flatMap fun (n, x) =>
    [(s!"{n}: a variable", val (.id x)), (s!"{n}: set", st (.set x a)), (s!"{n}: a block's", val (.call (.mem a "map") [lambda x a])),
     (s!"{n}: a parameter", meth "f" [x] []), (s!"{n}: a field", cls { name := "R", fields := [x], inits := [a] })]) ++
  ([("a constant that is a word", "BEGIN"), ("a constant that is END", "END"), ("a constant in small letters", "ab"),
    ("a constant with a space", "A b"), ("a constant that is empty", ""), ("a constant beyond ASCII", "Δ"), ("a constant with a letter beyond ASCII", "Aß")].flatMap fun (n, x) =>
    [(s!"{n}: a class", cls { name := x }), (s!"{n}: an enum", item (.enum [] x [])), (s!"{n}: a union", item (.union [] x [])),
     (s!"{n}: a module", .file { modules := [x] }), (s!"{n}: a constant read", val (.cls x)), (s!"{n}: made", val (.new x [])),
     (s!"{n}: asked for", val (.isA a [x] none))]) ++
  doc "a\nb" ++ doc "a\rb" ++ doc "a\x00b" ++ doc "a\x0cb" ++ doc "a\tb" ++
  -- forms that Ruby hasn't, or that only the runtime has
  [("a character", val (.chr 97)), ("a tuple", val (.tup [a])), ("a cast", val (.cast "T" a)), ("another object", val (.obj "C" [("f", a)])),
   ("a hash", val (.obj "" [("f", a)])), ("a lambda by itself", val (lambda "v" a)), ("yield", val (.call (.id "&") [a])),
   ("a unary operator that is none", val (.un "*" a)), ("an operator that is none", val (.bin "=>" a b)),
   ("a number with a suffix", val (.int 5 "n")), ("is_a of no class", val (.isA a [] none)), ("is_a of two", val (.isA a ["C", "D"] none)),
   ("is_a with a name for the value", val (.isA a ["C"] (some "y"))), ("a symbol that is none", val (.sym "a b")),
   ("a keyword before an argument", val (.call (.id "f") [.kw "k" a, b])),
   ("a keyword before an argument, after a block", val (.call (.mem a "map") [b, lambda "v" a, .kw "k" a, b])),
   ("a keyword before a block and an argument", val (.call (.mem a "map") [.kw "k" a, lambda "v" a, b])),
   ("two blocks", val (.call (.mem a "map") [b, lambda "v" a, lambda "w" a])),
   ("a keyword twice", val (.call (.id "f") [.kw "k" a, .kw "k" b])), ("a keyword by itself", val (.kw "k" a)),
   ("a splat by itself", st (.run (.dots a))), ("a splat returned", val (.dots a)), ("a call of what has no name", val (.call (.cond a b c) [])),
   ("a field set", st (.setF "y" "f" a)), ("an element set", st (.setAt "y" a b)), ("a declaration", st (.decl "y" "T" none)),
   ("a block", st (.block [])), ("a break", .body [.loop [.brk]]), ("a while", st (.whileS a [])),
   ("next outside a loop", st .cont), ("next in a case outside a loop", st (.switch a [arm [.cont]] none)),
   ("next after a loop", .body [.loop [], .cont]),
   -- (the first of these is one that Ruby's compiler is never done with)
   ("a constant condition in a loop", .body [.ifS a [.run b] [], .loop [.ifS (.int 1) [] []]]),
   ("false as a condition in a loop", .body [.loop [.ifS (.id "false") [.ret a] []]]),
   ("a condition that `||` makes constant", .body [.loop [.ifS (.bin "||" (.int 1) a) [] []]]),
   ("a constant ternary in a loop", .body [.loop [.run (.cond (.id "nil") a b)]]),
   ("a constant condition deep in a loop", .body [.loop [.switch a [arm [.ifS (.sym "s") [] []]] none]]),
   ("a case of nothing", st (.switch a [] none)), ("an arm of no label", st (.switch a [([], none, [])] none)),
   ("a label that is a variable", st (.switch a [([b], none, [])] none)), ("an arm with a name", st (.switch a [([.sym "s"], some "y", [])] none)),
   ("a method twice", .file (file [] [([], fn "f" [])] [fn "f" []])), ("a parameter twice", meth "f" ["x", "x"] []),
   ("a field twice", cls { name := "R", fields := ["f", "f"], inits := [a, a] }),
   ("a class twice", .file (file [.cls { name := "R" }, .cls { name := "R" }])),
   ("fields without values", cls { name := "R", fields := ["f"] }), ("copies of no fields", cls { name := "R", copies := true }),
   ("a class of a module that it is not in", cls { name := "R", of := some "U" }),
   ("a class in a union that it does not say", item (.union [] "U" [{ name := "A" }])),
   ("a field that every object has", cls { name := "R", fields := ["hash"], inits := [a] }),
   ("a class that is `Rt`", cls { name := "Rt" }), ("a module that is `Rt`", .file { modules := ["Rt"] }),
   ("no module", .file { modules := [] }), ("a require with a quote", .file { modules := ["M"], rt := "a\"b" }),
   ("a require twice", .file { modules := ["M"], requires := [("::A", "rt")] })]

/-! ## Faults -/

/-- Faults that no text shows. -/
def harmless : List (String × String) :=
  [("escape: delete", "Ruby reads the character in the literal as itself"),
   ("escape: beyond ASCII", "Ruby reads the character in the literal as itself")]

def faultyText (F : String) (o : Of) : String :=
  have : RubyFaulty.Fault := ⟨F⟩
  match o with
  | .body b => "\n".intercalate (b.flatMap RubyFaulty.sLines)
  | .file f => RubyFaulty.fileText f
  | .rt b => "\n".intercalate (b.flatMap RubyFaulty.rtLines)
  | .classes l => "\n".intercalate (RubyFaulty.sepL (l.map RubyFaulty.rtClassLines))
  | .fns l => "\n".intercalate (RubyFaulty.sepL (l.map RubyFaulty.rtFnLines))
  | .runtime => RubyFaulty.rtFileText

def faults (seed : Nat) : IO Nat := do
  let rand ← IO.mkRef ([] : List Case)
  random seed 600 fun k => rand.modify (k :: ·)
  let groups := [pairs, lexical, numberCases, fileCases, ← rand.get]
  emit [("faults", ja (RubyFaulty.faults.map .str)), ("harmless", Json.mkObj (harmless.map fun (f, w) => (f, Json.str w)))]
  let mut n := 0
  for cases in groups do
    -- (of each part's trees, a fault is done with once it has some texts that differ)
    let mut seen : Std.HashMap String Nat := {}
    for k in cases do
      let real := text k.of
      unless faultyText "" k.of == real do throw <| IO.userError s!"RubyFaulty.lean writes {k.id} otherwise than RbSyntax.lean does:\n{faultyText "" k.of}\n{real}"
      for f in RubyFaulty.faults do
        if seen.getD f 0 ≥ 30 then continue
        let t := faultyText f k.of
        if t != real then
          emit ([("fault", Json.str f)] ++ fields k t ++ (match k.run with | some v => [("value", v)] | none => []))
          seen := seen.insert f (seen.getD f 0 + 1)
          n := n + 1
  return n

end PrinterTest.Ruby

open PrinterTest.Ruby in
def main (args : List String) : IO UInt32 := do
  let num (s : String) : IO Nat := match s.toNat? with | some n => pure n | none => throw <| IO.userError s!"not a number: {s}"
  let send (cases : List Case) : IO Unit := do
    cases.forM fun k => emit (line k)
    done cases.length
  match args with
  | ["pairs"] => send pairs
  | ["files"] => send fileCases
  | ["lexical"] => send lexical
  | ["numbers"] => send numberCases
  | ["limits"] => send limitCases
  | ["random", seed, count] =>
    random (← num seed) (← num count) fun k => emit (line k)
    done (← num count)
  -- (says by itself what it found: there is nothing for Ruby to read)
  | ["refused"] =>
    let taken := refused.filter fun (_, o) => (odd o).isEmpty
    for (n, o) in taken do IO.eprintln s!"{n}: not refused\n{(text o).take 400}"
    IO.eprintln s!"printer ruby refused: {refused.length} trees; {taken.length} failures"
    return if taken.isEmpty then 0 else 1
  | ["faults", seed] => done (← faults (← num seed))
  | _ => throw <| IO.userError "Ruby.lean pairs|files|lexical|numbers|limits|random <seed> <count>|refused|faults <seed>"
  return 0
