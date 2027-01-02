import Leanto.Backend.Rust.RustSyntax
import Leanto.Backend.Rust.RustRtTree
import tests.printer.Common
import tests.printer.RustFaulty
/-!
# Rust's printer against `syn`

`lean --run Rust.lean <part> [<seed> <count>]` writes what rust/src/main.rs reads: for each tree, what the printer writes (a block, or a whole
file) and the tree's JSON. Nothing here reads text: leanto's reader has no part in it.

Parts: `pairs` (every form of an expression, a pattern and a type in every place of every other, and statements after statements), `lexical`,
`numbers`, `types`, `files` (items, and the runtime), `random`, and `faults` (the printer, and the check of names, with one fault at a time,
each of which has to be found).

What a line expects: `same`, that `syn` reads the tree; `file`, nothing, since `RsFile.odd` refuses it, which it may; `known`, that `syn` does
not read the tree, for a fault of the printer's that `knownText` names.

The JSON is the tree's, but for what the text cannot tell apart, which is one program to Rust: a pattern that is one name is a binding; a
block's last statement, if it is an `if`, a `match` or a block with no value after it, is the block's value; and a condition that is `a && b`
is two conditions.
-/
open Lean Leanto.Backend.Rust Leanto.Backend.Rust.Ast PrinterTest

namespace PrinterTest.Rust
open PrinterTest.RustFaulty (binOps assignOps)

/-! ## The JSON of a tree -/

def ja (l : List Json) : Json := .arr l.toArray
def strs (l : List String) : Json := ja (l.map .str)
def opt {α} (f : α → Json) : Option α → Json | some x => f x | none => .null
def os : Option String → Json := opt Json.str

partial def tj : Ty → Json
  | .app p as => ja ["app", strs (parts p), ja (as.map tj)]
  | .ref l m t => ja ["ref", os l, m, tj t]
  | .tup ts => ja ["tup", ja (ts.map tj)]
  | .slice t => ja ["slice", tj t]
  | .life x => ja ["life", x]
  | .bind x t => ja ["bind", x, tj t]
  | .dynFn as r => ja ["dynFn", ja (as.map tj), tj r]

partial def pj : P → Json
  | .wild => ja ["_"]
  | .bind m x => ja ["bind", m, x]
  | .path p => match parts p with | [x] => ja ["bind", false, x] | w => ja ["path", strs w]
  | .con p ps => ja ["con", strs (parts p), ja (ps.map pj)]
  | .struct p fs more => ja ["pstruct", strs (parts p), ja (fs.map fun (f, q) => ja [f, pj q]), more]
  | .tup ps => ja ["ptup", ja (ps.map pj)]
def psj (ps : List P) : Json := ja (ps.map pj)

def blocky : E → Bool | .ifE .. | .matchE .. | .block _ => true | _ => false

mutual
partial def ej : E → Json
  | .path p => ja ["path", strs (parts p)]
  | .of t f => ja ["of", tj t, f]
  | .int n s => ja ["int", toString n, s]
  | .chr n => ja ["chr", n]
  | .str s => ja ["str", s]
  | .un o e => ja ["un", o, ej e]
  | .bin o a b => ja ["bin", o, ej a, ej b]
  | .cast e t => ja ["cast", ej e, tj t]
  | .call f es => ja ["call", ej f, ja (es.map ej)]
  | .method e m ts es => ja ["method", ej e, m, ja (ts.map tj), ja (es.map ej)]
  | .field e f => ja ["field", ej e, f]
  | .index e i => ja ["index", ej e, ej i]
  | .range a b => ja ["range", opt ej a, opt ej b]
  | .tup es => ja ["tup", ja (es.map ej)]
  | .struct p fs base => ja ["struct", strs (parts p), ja (fs.map fun (f, e) => ja [f, ej e]), opt ej base]
  | .vec es => ja ["vec", ja (es.map ej)]
  | .arr es => ja ["arr", ja (es.map ej)]
  | .isMatch e ps => ja ["matches", ej e, psj ps]
  | .unreachable => ja ["unreachable"]
  | .fn ps e => ja ["closure", psj ps, ej e]
  | .ifE qs a b => ja ["if", qsj qs, bj a, opt bj b]
  | .matchE e arms => ja ["match", ej e, ja (arms.map fun (ps, g, e) => ja [psj ps, opt ej g, ej e])]
  | .block b => bj b
  | .ret e => ja ["return", opt ej e]
  | .cont => ja ["continue"]
  | .ask e => ja ["ask", ej e]
partial def qsj : List Q → Json
  | [] => ja [ja ["is", ej (.path ["true"])]]
  | [.is (.bin "&&" a b)] => ja [ja ["is", ej a], ja ["is", ej b]]
  | qs => ja (qs.map fun | .is e => ja ["is", ej e] | .isP p e => ja ["isP", pj p, ej e])
partial def sj : S → Json
  | .letS p t e => ja ["let", pj p, opt tj t, opt ej e]
  | .letElse p e b => ja ["letElse", pj p, ej e, bj b]
  | .set l e => ja ["set", ej l, ej e]
  | .setOp o l e => ja ["setOp", o, ej l, ej e]
  | .run e => ja ["run", ej e]
  | .whileS qs b => ja ["while", qsj qs, bj b]
  | .loop b => ja ["loop", bj b]
partial def bj : B → Json
  | .mk ss last =>
    let (ss, last) := match last, ss.getLast? with
      | none, some (.run e) => if blocky e then (ss.dropLast, some e) else (ss, last)
      | _, _ => (ss, last)
    ja ["block", ja (ss.map sj), opt ej last]
end

def genj (ps : List Param) : Json := ja (ps.map fun p => ja [p.name, ja (p.bounds.map tj)])
def selfText : Ast.Self → String | .no => "no" | .own => "self" | .ownMut => "mut self" | .ref => "&self" | .refMut => "&mut self"
def fnj (f : Ast.Fn) : Json :=
  ja ["fn", strs f.doc, strs f.allow, f.pub, f.const, f.name, genj f.generics, selfText f.self,
    ja (f.params.map fun (p, t) => ja [pj p, tj t]), opt tj f.ret, bj f.body]
def fieldsj (pubs : Bool) : Fields → Json
  | .none => ja ["none"]
  | .named fs => ja ["named", ja (fs.map fun f => ja [strs f.doc, pubs && f.pub, f.name, tj f.type])]
  | .tuple ts => ja ["tuple", ja (ts.map tj)]
def itemj : Item → List Json
  | .comment _ => []
  | .use pub p ns => [ja ["use", pub, strs (parts p), strs ns]]
  | .struct d dv al pub n gs fs => [ja ["struct", strs d, strs dv, strs al, pub, n, genj gs, fieldsj true fs]]
  | .enum d dv al pub n gs cs => [ja ["enum", strs d, strs dv, strs al, pub, n, genj gs, ja (cs.map fun (d, c, fs) => ja [strs d, c, fieldsj false fs])]]
  | .fn f => [fnj f]
  | .impl d al gs tr t types consts fns =>
    [ja ["impl", strs d, strs al, genj gs, opt tj tr, tj t, ja (types.map fun (x, t) => ja [x, tj t]),
      ja (consts.map fun (x, t, e) => ja [x, tj t, ej e]), ja (fns.map fnj)]]
/-- A file has what is used first (`Ast.file`). -/
def filej (items : List Item) : Json :=
  let uses := items.filter fun | .use .. => true | _ => false
  let rest := items.filter fun | .use .. => false | _ => true
  ja ((uses ++ rest).flatMap itemj)

/-! ## Trees, and what refuses them -/

inductive Of where
  /-- the body of a function -/
  | block (b : B)
  | file (f : RsFile)
  /-- `Ast.file` of items that are no `RsFile`: the runtime -/
  | items (top : List String) (l : List Item)

structure Case where
  id : String
  of : Of
  /-- whether it may be refused -/
  mayRefuse : Bool := false

def wrapper (f : Ast.Fn) : Item := .impl [] [] [] none (.path ["T"]) [] [] [f]
def asFile (l : List Item) : RsFile :=
  { items := l.map fun i => match i with | .struct .. | .enum .. => .type i | .fn f => .free (wrapper f) | i => .free i }
def rsFile : Of → RsFile
  | .block b => asFile [.fn { name := "f", params := [], ret := none, body := b }]
  | .file f => f
  | .items _ l => asFile l
/-- What `RsFile.odd` says of a tree. Of a tree that is no generated file it says also that a comment, say, is no type, and of a lifetime
parameter that `'a` is no name, which would keep the runtime's kind of items from being tried: both are left out there. -/
def oddly (o : Of) (w : List String) : List String :=
  match o with
  | .items _ l =>
    let params := l.flatMap fun
      | .struct _ _ _ _ _ gs _ | .enum _ _ _ _ _ gs _ => gs
      | .impl _ _ gs _ _ _ _ fns => gs ++ fns.flatMap (·.generics)
      | .fn f => f.generics
      | _ => []
    let lifetimes := params.filterMap fun p => if p.name == "'a" then some p.name else none
    w.filter fun w => w != "an item that is no type" && !lifetimes.contains w
  | _ => w
def odd (o : Of) : List String := oddly o (rsFile o).odd

def astItems (f : RsFile) : List Item :=
  let items := f.items.map (·.ast)
  RsFile.uses (Ast.namesOf items) ++ items

def text : Of → String
  | .block b => "\n".intercalate b.lines
  | .file f => f.text
  | .items top l => Ast.file top l
def tree : Of → Json
  | .block b => bj b
  | .file f =>
    -- (what the proofs are about says the parameters' names, and the signature has to say the same)
    filej (astItems f)
  | .items _ l => filej l
def kind : Of → String | .block _ => "block" | _ => "file"

/-! ## What is known to be written wrong -/

def knownText : List (String × String) :=
  [("field-callee", "a call of a field, `x.f(…)`, is read as a call of the method `f`: it needs `(x.f)(…)`"),
   ("assigned-bare", "what is assigned to is written as it is, so `a..b = c` or `|y| a = c` is read otherwise: no place that can be assigned to"),
   ("self-name", "`self` as the name of a field, a method, a declaration, a parameter or a `mut` binding is not refused"),
   ("range-as-base", "a struct's base that is a range with no start is written after `..` with no space: `....c`"),
   ("crate-alone", "`crate` by itself as a path or a struct's name is not refused"),
   ("bool-path", "`true` or `false` as the start of a longer path, or as a struct's, a constructor's or a type's name, is not refused"),
   ("name-beyond-ascii", "any character beyond ASCII is taken for part of a name: `x₁`, `😀`, a no-break space"),
   ("lifetime-name", "a lifetime's name is not checked at all"),
   ("no-pattern", "a match arm, or `matches!`, of no pattern is not refused"),
   ("no-such-char", "a character that is no scalar value is written as `\\u{0}`"),
   ("not-a-type", "a lifetime or a binding by itself, where a type is, is not refused")]

def badNames : List String := ["x₁", "x¹", "a′", "a\u00a0b", "a\u2028", "😀", "\u0301"]
def nameKey (w : String) : List String := (if badNames.contains w then ["name-beyond-ascii"] else [])
/-- A name where `self` is none. -/
def declared (w : String) : List String := nameKey w ++ if w == "self" then ["self-name"] else []
def lifeKey (l : String) : List String := nameKey l ++ if ["'a", "a b", "1a", "a-b", ""].contains l || Read.keywords.contains l && l != "static" then ["lifetime-name"] else []
/-- A path: `named`, where it names a struct, a constructor or a type. -/
def pathKeys (p : List String) (named : Bool := false) : List String :=
  let q := parts p
  q.flatMap nameKey ++ if ["true", "false"].contains (q.headD "") && (named || q.length > 1) then ["bool-path"] else []

partial def tk : Ty → List String
  | .app p as => pathKeys p true ++ as.flatMap fun
      | .life x => lifeKey x | .bind x t => nameKey x ++ tk t | t => tk t
  | .ref l _ t => (l.map lifeKey).getD [] ++ tk t
  | .tup ts => ts.flatMap tk
  | .slice t => tk t
  | .life _ | .bind .. => ["not-a-type"]
  | .dynFn as r => as.flatMap tk ++ tk r
partial def pk : P → List String
  | .wild => []
  | .bind m x => nameKey x ++ if m && x == "self" then ["self-name"] else []
  | .path p => pathKeys p
  | .con p ps => pathKeys p true ++ (if parts p == ["self"] then ["self-name"] else []) ++ ps.flatMap pk
  | .struct p fs _ => pathKeys p true ++ fs.flatMap fun (f, q) => declared f ++ pk q
  | .tup ps => ps.flatMap pk

def endsDyn : Ty → Bool
  | .dynFn .. => true
  | .ref _ _ (.dynFn ..) => true
  | _ => false
/-- Whether `l = …` is read as assigning to all of `l`. -/
def bare : E → Bool | .range .. | .fn .. | .ret (some _) | .ifE .. | .matchE .. | .block _ => true | _ => false

mutual
partial def ek : E → List String
  | .path p => pathKeys p ++ if parts p == ["crate"] then ["crate-alone"] else []
  | .of t f => tk t ++ nameKey f
  | .int .. | .str _ | .unreachable | .cont => []
  | .chr n => if n.isValidChar then [] else ["no-such-char"]
  | .un _ e | .ask e => ek e
  | .bin _ a b | .index a b => ek a ++ ek b
  | .cast e t => ek e ++ tk t
  | .call f es => (match f with | .field _ g => if g.toNat?.isSome then [] else ["field-callee"] | _ => []) ++ ek f ++ es.flatMap ek
  | .method e m ts es => ek e ++ declared m ++ ts.flatMap tk ++ es.flatMap ek
  | .field e f => ek e ++ declared f
  | .range a b => (a.map ek).getD [] ++ (b.map ek).getD []
  | .tup es | .vec es | .arr es => es.flatMap ek
  | .struct p fs base => (if base matches some (.range none _) then ["range-as-base"] else []) ++ pathKeys p true ++ (if parts p == ["crate"] then ["crate-alone"] else []) ++
      fs.flatMap (fun (f, e) => declared f ++ ek e) ++ (base.map ek).getD []
  | .isMatch e ps => ek e ++ (if ps.isEmpty then ["no-pattern"] else []) ++ ps.flatMap pk
  | .fn ps e => ps.flatMap pk ++ ek e
  | .ifE qs a b => qs.flatMap qk ++ bk a ++ (b.map bk).getD []
  | .matchE e arms => ek e ++ arms.flatMap fun (ps, g, e) => (if ps.isEmpty then ["no-pattern"] else []) ++ ps.flatMap pk ++ (g.map ek).getD [] ++ ek e
  | .block b => bk b
  | .ret e => (e.map ek).getD []
partial def qk : Q → List String
  | .is e => ek e
  | .isP p e => pk p ++ ek e
partial def sk : S → List String
  | .letS p t e => pk p ++ (t.map tk).getD [] ++ (e.map ek).getD []
  | .letElse p e b => pk p ++ ek e ++ bk b
  | .set l e => (if bare l then ["assigned-bare"] else []) ++ ek l ++ ek e
  -- (`a as &dyn Fn() -> u8 += b`: rustc reads the `+` as part of the type)
  | .setOp o l e => (if bare l || o == "+" && (match l with | .cast _ t => endsDyn t | _ => false) then ["assigned-bare"] else []) ++ ek l ++ ek e
  | .run e => ek e
  | .whileS qs b => qs.flatMap qk ++ bk b
  | .loop b => bk b
partial def bk : B → List String
  | .mk ss e => ss.flatMap sk ++ (e.map ek).getD []
end

def paramKeys (p : Param) : List String := (if p.name.startsWith "'" then [] else declared p.name) ++ p.bounds.flatMap tk
def fnKeys (f : Ast.Fn) : List String :=
  declared f.name ++ f.generics.flatMap paramKeys ++ (f.params.flatMap fun (p, t) =>
    (match p with | .bind _ x => declared x | p => pk p) ++ tk t) ++ (f.ret.map tk).getD [] ++ bk f.body
def fieldKeys : Fields → List String
  | .none => []
  | .named fs => fs.flatMap fun f => declared f.name ++ tk f.type
  | .tuple ts => ts.flatMap tk
def itemKeys : Item → List String
  | .comment _ | .use .. => []
  | .struct _ _ _ _ n gs fs => declared n ++ gs.flatMap paramKeys ++ fieldKeys fs
  | .enum _ _ _ _ n gs cs => declared n ++ gs.flatMap paramKeys ++ cs.flatMap fun (_, c, fs) => declared c ++ fieldKeys fs
  | .fn f => fnKeys f
  | .impl _ _ gs tr t types consts fns => gs.flatMap paramKeys ++ (tr.map tk).getD [] ++ tk t ++ (types.flatMap fun (x, t) => declared x ++ tk t) ++
      (consts.flatMap fun (x, t, e) => declared x ++ tk t ++ ek e) ++ fns.flatMap fnKeys

/-- The fault of the printer's that a tree runs into, if it is one of those listed. -/
def known : Of → Option String
  | .block b => (bk b).head?
  | .file f => ((astItems f).flatMap itemKeys).head?
  | .items _ l => (l.flatMap itemKeys).head?

def line (k : Case) : List (String × Json) :=
  let w := odd k.of
  let (expect, why) :=
    if !w.isEmpty then (if k.mayRefuse then "file" else "unexpected", some (", ".intercalate w.eraseDups))
    else match known k.of with
      | some key => ("known", some key)
      | none => ("same", none)
  [("id", Json.str k.id), ("kind", kind k.of), ("text", text k.of), ("tree", tree k.of), ("expect", expect)] ++
  match why with | some w => [("why", Json.str w)] | none => []

/-! ## Expressions, patterns and types: one of each, and every place for each -/

def x (n : String) : E := .path [n]
def b : E := x "b"
def c : E := x "c"
def d : E := x "d"
def T : Ty := .path ["T"]
def u8 : Ty := .path ["u8"]
def yes (e : E) : B := .gives e
def none_ : B := .mk [] none
def some_ (p : P) : P := .con ["Some"] [p]
def pv (n : String) : P := .bind false n

def children : List (String × E) :=
  [("path", x "a"), ("long path", .path ["m", "a"]), ("true", x "true"), ("of", .of (.app ["Vec"] [u8]) "new"),
   ("int", .int 5), ("int u64", .int 5 "u64"), ("chr", .chr 97), ("str", .str "s"),
   ("!", .un "!" b), ("neg", .un "-" b), ("neg int", .un "-" (.int 5)), ("deref", .un "*" b), ("ref", .un "&" b), ("ref mut", .un "&mut" b),
   ("cast", .cast b u8), ("cast generic", .cast b (.app ["V"] [u8])), ("cast dyn", .cast b (.dynFn [u8] u8)),
   ("call", .call b [c]), ("call none", .call b []), ("method", .method b "m" [] [c]), ("turbofish", .method b "m" [u8] []),
   ("method of int", .method (.int 5) "m" [] []), ("field", .field b "g"), ("field 0", .field b "0"), ("index", .index b c),
   ("range", .range (some b) (some c)), ("range from", .range (some b) none), ("range to", .range none (some c)), ("range full", .range none none),
   ("tup none", .tup []), ("tup one", .tup [b]), ("tup", .tup [b, c]),
   ("struct", .struct ["S"] [("f", b), ("g", c)] none), ("struct short", .struct ["S"] [("f", x "f")] none), ("struct none", .struct ["S"] [] none),
   ("struct base", .struct ["S"] [("f", b)] (some c)), ("struct base only", .struct ["S"] [] (some c)),
   ("vec", .vec [b, c]), ("vec none", .vec []), ("arr", .arr [b, c]), ("arr none", .arr []),
   ("matches", .isMatch b [some_ (pv "y"), .path ["None"]]), ("unreachable", .unreachable),
   ("closure none", .fn [] b), ("closure", .fn [pv "y"] b), ("closure two", .fn [pv "y", .tup [pv "z", .wild]] b),
   ("closure of block", .fn [pv "y"] (.block (yes b))),
   ("if", .ifE [.is b] (yes c) none), ("if else", .ifE [.is b] (yes c) (some (yes d))),
   ("else if", .ifE [.is b] (yes c) (some (yes (.ifE [.is d] (yes c) none)))),
   ("if let", .ifE [.isP (some_ (pv "y")) b] (yes c) (some (yes d))), ("if chain", .ifE [.is b, .isP (some_ (pv "y")) c] (yes d) none),
   ("if of nothing", .ifE [.is b] none_ none), ("if of a statement", .ifE [.is b] (.does [.run (.call c [])]) none),
   ("match", .matchE b [([some_ (pv "y")], none, c), ([.wild], none, d)]), ("match none", .matchE b []),
   ("match guard", .matchE b [([pv "y"], some c, d), ([.wild], none, d)]),
   ("block none", .block none_), ("block", .block (yes b)), ("block of statements", .block (.mk [.letV (pv "y") b] (some c))),
   ("return", .ret none), ("return value", .ret (some b)), ("continue", .cont), ("ask", .ask b)] ++
  binOps.map fun o => (s!"bin {o}", E.bin o b c)

/-- Every operand position. -/
def places : List (String × (E → E)) :=
  (["!", "-", "*", "&", "&mut"].map fun o => (s!"under {o}", (E.un o ·))) ++
  (binOps.flatMap fun o => [(s!"left of {o}", (E.bin o · d)), (s!"right of {o}", (E.bin o d ·))]) ++
  [("cast of", (.cast · u8)), ("cast to dyn of", (.cast · (.dynFn [] u8))), ("callee", (.call · [d])), ("argument", (.call d [·])),
   ("first argument", (.call d [·, c])), ("second argument", (.call d [c, ·])), ("receiver", (.method · "m" [] [d])),
   ("method argument", (.method d "m" [] [·])), ("field base", (.field · "g")), ("field 0 base", (.field · "0")), ("indexed", (.index · d)),
   ("index", (.index d ·)), ("from", fun e => .range (some e) (some d)), ("from, no to", fun e => .range (some e) none), ("to", fun e => .range (some d) (some e)),
   ("to, no from", fun e => .range none (some e)), ("tup one of", (.tup [·])), ("in tup", (.tup [·, c])),
   ("struct field", fun e => .struct ["S"] [("f", e), ("g", c)] none), ("last struct field", fun e => .struct ["S"] [("g", c), ("f", e)] none),
   ("struct base of", fun e => .struct ["S"] [("f", b)] (some e)), ("in vec", (.vec [·, c])), ("in arr", (.arr [c, ·])),
   ("matched by matches!", (.isMatch · [some_ (pv "y")])), ("closure body", (.fn [pv "y"] ·)),
   ("guard", fun e => .matchE b [([pv "y"], some e, c), ([.wild], none, d)]), ("arm", fun e => .matchE b [([pv "y"], none, e)]),
   ("arm before another", fun e => .matchE b [([pv "y"], none, e), ([.wild], none, d)]),
   ("match scrutinee", fun e => .matchE e [([.wild], none, c)]),
   ("if condition", fun e => .ifE [.is e] (yes c) none), ("first in a chain", fun e => .ifE [.is e, .is c] (yes d) none),
   ("second in a chain", fun e => .ifE [.is c, .is e] (yes d) none), ("if let scrutinee", fun e => .ifE [.isP (some_ (pv "y")) e] (yes c) none),
   ("let in a chain", fun e => .ifE [.is c, .isP (some_ (pv "y")) e] (yes d) none),
   ("let before in a chain", fun e => .ifE [.isP (some_ (pv "y")) e, .is c] (yes d) none),
   ("then value", fun e => .ifE [.is b] (yes e) (some (yes d))), ("else value", fun e => .ifE [.is b] (yes c) (some (yes e))),
   ("block value", fun e => .block (yes e)), ("return of", fun e => .ret (some e)), ("asked with ?", (.ask ·))]

/-! ## Statements -/

def call (n : String) : E := .call (x n) []

def statements : List (String × S) :=
  [("let", .letV (pv "y") b), ("let mut", .letV (.bind true "y") b), ("let typed", .letS (pv "y") (some u8) (some b)),
   ("let none", .letS (pv "y") (some u8) none), ("let else", .letElse (some_ (pv "y")) b (.does [.run .cont])),
   ("set", .set (x "y") b), ("add to", .setOp "+" (x "y") b), ("run", .run (call "g")), ("while", .whileS [.is b] (.does [.run (call "g")])),
   ("while let", .whileS [.isP (some_ (pv "y")) b] none_), ("loop", .loop (.does [.run .cont])), ("if", .run (.ifE [.is b] none_ none)),
   ("if else", .run (.ifE [.is b] (.does [.run (call "g")]) (some (.does [.run (call "h")])))),
   ("match", .run (.matchE b [([.wild], none, .tup [])])), ("block", .run (.block (.does [.run (call "g")]))),
   ("empty block", .run (.block none_)), ("return", .run (.ret none)), ("continue", .run .cont)]

/-- What can begin the next statement. -/
def followers : List (String × E) :=
  [("path", x "z"), ("neg", .un "-" (x "z")), ("deref", .un "*" (x "z")), ("ref", .un "&" (x "z")), ("two refs", .un "&" (.un "&" (x "z"))),
   ("parenthesis", .bin "-" (.cast (x "z") u8) d), ("tup", .tup [x "z", d]), ("arr", .arr [x "z"]), ("range", .range none none),
   ("range to", .range none (some (x "z"))), ("closure", .fn [] (x "z")), ("closure of one", .fn [pv "y"] (x "z")),
   ("of", .call (.of u8 "m") []), ("!", .un "!" (x "z")), ("block", .block (yes (x "z"))), ("if", .ifE [.is b] (yes c) (some (yes d))),
   ("call", call "z"), ("struct", .struct ["S"] [] none), ("int", .int 1), ("str", .str "z")]

/-- Every place for a statement. -/
def statementPlaces : List (String × (S → B)) :=
  [("body", fun s => .does [s]), ("before a value", fun s => .mk [s] (some d)), ("between", fun s => .mk [.run (call "g"), s] (some d)),
   ("in a block", fun s => .does [.run (.block (.does [s]))]), ("then", fun s => .does [.run (.ifE [.is b] (.does [s]) none)]),
   ("else", fun s => .does [.run (.ifE [.is b] none_ (some (.does [s])))]), ("in loop", fun s => .does [.loop (.does [s])]),
   ("in while", fun s => .does [.whileS [.is b] (.does [s])]), ("in let else", fun s => .does [.letElse (some_ (pv "y")) b (.does [s])]),
   ("in an arm", fun s => .does [.run (.matchE b [([.wild], none, .block (.does [s]))])]),
   ("in a closure", fun s => .does [.run (.call (x "g") [.fn [] (.block (.does [s]))])])]

/-- Every place for an expression in a statement, and in a function's body. -/
def expressionPlaces : List (String × (E → B)) :=
  [("the value", fun e => .gives e), ("the value after a statement", fun e => .mk [.run (call "g")] (some e)),
   ("statement", fun e => .does [.run e]), ("statement before another", fun e => .mk [.run e, .run (call "g")] none),
   ("let value", fun e => .does [.letV (pv "y") e]), ("let typed value", fun e => .does [.letS (pv "y") (some u8) (some e)]),
   ("let else value", fun e => .does [.letElse (some_ (pv "y")) e (.does [.run .cont])]), ("assigned", fun e => .does [.set (x "y") e]),
   ("added", fun e => .does [.setOp "+" (x "y") e]), ("while condition", fun e => .does [.whileS [.is e] none_]),
   ("while chain", fun e => .does [.whileS [.is b, .is e] none_]), ("while let", fun e => .does [.whileS [.isP (some_ (pv "y")) e] none_])]

/-- A place that can be assigned to. -/
def lefts : List (String × E) :=
  [("path", x "y"), ("long path", .path ["m", "y"]), ("field", .field (x "y") "g"), ("field 0", .field (x "y") "0"),
   ("index", .index (x "y") d), ("deref", .un "*" (x "y")), ("deref of call", .un "*" (call "g")), ("field of deref", .field (.un "*" (x "y")) "g"),
   ("tup", .tup [x "y", x "z"]), ("field of if", .field (.ifE [.is b] (yes c) (some (yes d))) "g")]

def expressionPairs : List Case :=
  places.flatMap fun (pn, p) => children.map fun (cn, e) => { id := s!"{cn} as {pn}", of := .block (.gives (p e)) }

def statementCases : List Case :=
  (expressionPlaces.flatMap fun (pn, p) => children.map fun (cn, e) => { id := s!"{cn} as {pn}", of := Of.block (p e) }) ++
  (lefts.flatMap fun (n, l) => [{ id := s!"assign to {n}", of := .block (.does [.set l b]) },
    { id := s!"add to {n}", of := .block (.does [.setOp "+" l b]) }]) ++
  -- (and every other expression there: most are no places, and what is written still has to be read as the tree)
  (children.flatMap fun (n, l) => [{ id := s!"{n} assigned to", of := .block (.does [.set l d]) },
    { id := s!"{n} added to", of := .block (.does [.setOp "+" l d]) }]) ++
  (assignOps.map fun o => { id := s!"{o}=", of := .block (.does [.setOp o (x "y") (.bin o b c)]) }) ++
  (statementPlaces.flatMap fun (pn, p) => statements.map fun (cn, s) => { id := s!"{cn} as {pn}", of := Of.block (p s) }) ++
  (statements.flatMap fun (an, a) => statements.map fun (bn, s) => { id := s!"{an}, then {bn}", of := Of.block (.does [a, s]) }) ++
  [{ id := "else with statements and an if", of := .block (.gives (.ifE [.is b] (yes c)
      (some (.mk [.run (call "g")] (some (.ifE [.is d] (yes c) none)))))) }] ++
  -- (every expression as a statement, before every kind of beginning)
  (children.flatMap fun (cn, e) => followers.flatMap fun (fn, f) =>
    [{ id := s!"{cn}, then a statement of {fn}", of := .block (.does [.run e, .run f]) },
     { id := s!"{cn}, then the value {fn}", of := .block (.mk [.run e] (some f)) }])

/-! ## Patterns -/

def patterns : List (String × P) :=
  [("wild", .wild), ("name", pv "y"), ("mut name", .bind true "y"), ("path", .path ["O", "None"]), ("one name", .path ["None"]),
   ("true", .path ["true"]), ("con none", .con ["A"] []), ("con", .con ["A"] [pv "y"]), ("con two", .con ["m", "A"] [pv "y", .wild]),
   ("struct", .struct ["S"] [("f", pv "y"), ("g", .wild)] false), ("struct short", .struct ["S"] [("f", pv "f")] false),
   ("struct short mut", .struct ["S"] [("f", .bind true "f")] false), ("struct more", .struct ["S"] [("f", pv "f")] true),
   ("struct only more", .struct ["S"] [] true), ("struct none", .struct ["S"] [] false), ("struct of 0", .struct ["S"] [("0", pv "y")] true),
   ("tup none", .tup []), ("tup one", .tup [pv "y"]), ("tup", .tup [pv "y", pv "z"])]
def patternPlaces : List (String × (P → P)) :=
  [("itself", id), ("in con", fun p => .con ["B"] [p]), ("second in con", fun p => .con ["B"] [.wild, p]),
   ("in struct", fun p => .struct ["U"] [("h", p)] false), ("before more", fun p => .struct ["U"] [("h", p)] true),
   ("tup one of", fun p => .tup [p]), ("in tup", fun p => .tup [.wild, p])]
def patternUses : List (String × (P → B)) :=
  [("let", fun p => .does [.letV p b]), ("let typed", fun p => .does [.letS p (some T) (some b)]),
   ("let else", fun p => .does [.letElse p b (.does [.run .cont])]), ("if let", fun p => .gives (.ifE [.isP p b] (yes c) none)),
   ("let in a chain", fun p => .gives (.ifE [.is d, .isP p b] (yes c) none)), ("while let", fun p => .does [.whileS [.isP p b] none_]),
   ("arm", fun p => .gives (.matchE b [([p], none, c)])), ("first alternative", fun p => .gives (.matchE b [([p, .wild], none, c)])),
   ("second alternative", fun p => .gives (.matchE b [([.wild, p], some d, c)])), ("matches", fun p => .gives (.isMatch b [p])),
   ("matches alternative", fun p => .gives (.isMatch b [.wild, p])), ("closure", fun p => .gives (.fn [p] c)),
   ("second closure parameter", fun p => .gives (.fn [pv "z", p] c))]
def patternCases : List Case :=
  patterns.flatMap fun (cn, p) => patternPlaces.flatMap fun (pn, f) => patternUses.map fun (un, u) =>
    -- (a field that is a number is refused in a pattern and in a struct, though it is read back where it is read)
    { id := s!"pattern {cn}, {pn}, {un}", of := .block (u (f p)), mayRefuse := cn == "struct of 0" }

/-! ## Types -/

def types : List (String × Ty) :=
  [("word", u8), ("long path", .path ["m", "T"]), ("joined path", .path ["crate::m::T"]), ("generic", .app ["V"] [u8]),
   ("of two", .app ["M", "N"] [u8, T]), ("nested", .app ["V"] [.app ["V"] [.app ["V"] [u8]]]), ("ref", .ref none false u8),
   ("ref mut", .ref none true u8), ("ref with life", .ref (some "a") false u8), ("ref mut with life", .ref (some "a") true (.app ["V"] [u8])),
   ("ref of ref", .ref none false (.ref none false u8)), ("tup none", .tup []), ("tup one", .tup [u8]), ("tup", .tup [u8, T]),
   ("slice", .slice u8), ("dyn none", .dynFn [] u8), ("dyn", .dynFn [u8, T] (.app ["V"] [T])), ("dyn of dyn", .dynFn [] (.dynFn [u8] u8)),
   ("ref of dyn", .ref none false (.dynFn [u8] u8)), ("of lifetime", .app ["V"] [.life "a", u8]), ("of binding", .app ["I"] [.bind "Item" u8])]
def typePlaces : List (String × (Ty → Ty)) :=
  [("itself", id), ("argument", fun t => .app ["W"] [t]), ("second argument", fun t => .app ["W"] [u8, t]), ("referred", (.ref none false ·)),
   ("referred mutably", (.ref none true ·)), ("referred with life", (.ref (some "a") false ·)), ("in a tup of one", fun t => .tup [t]),
   ("in a tup", fun t => .tup [u8, t]), ("in a slice", (.slice ·)), ("dyn parameter", fun t => .dynFn [t, u8] u8),
   ("dyn result", (.dynFn [u8] ·)), ("bound to", fun t => .app ["I"] [.bind "Item" t])]
def genericOne (t : Ty) : List Param := [⟨"A", [t]⟩]
def body_ : B := .gives b
def typeUses : List (String × (Ty → Of)) :=
  let blk (e : E) : Of := .block (.gives e)
  let item (i : Item) : Of := .items [] [i]
  [("cast", fun t => blk (.cast b t)), ("cast, then <", fun t => blk (.bin "<" (.cast b t) c)), ("cast, then <<", fun t => blk (.bin "<<" (.cast b t) c)),
   ("cast, then >", fun t => blk (.bin ">" (.cast b t) c)), ("cast, then +", fun t => blk (.bin "+" (.cast b t) c)),
   ("cast, then &&", fun t => blk (.bin "&&" (.cast b t) c)), ("cast of a cast", fun t => blk (.cast (.cast b t) t)),
   ("cast before a block", fun t => blk (.ifE [.is (.cast b t)] (yes c) none)),
   ("cast scrutinee", fun t => blk (.matchE (.cast b t) [([.wild], none, c)])),
   ("cast assigned to <<", fun t => .block (.does [.setOp "<<" (.index (x "y") (.cast b t)) c])),
   ("let type", fun t => .block (.does [.letS (pv "y") (some t) (some b)])),
   ("let type, no value", fun t => .block (.does [.letS (pv "y") (some t) none])),
   ("qualified", fun t => blk (.call (.of t "m") [])), ("qualified statement", fun t => .block (.does [.run (.call (.of t "m") [])])),
   ("turbofish", fun t => blk (.method b "m" [t] [])), ("second turbofish", fun t => blk (.method b "m" [u8, t] [c])),
   ("parameter", fun t => item (.fn { name := "g", params := [(pv "y", t)], ret := none, body := body_ })),
   ("result", fun t => item (.fn { name := "g", params := [], ret := some t, body := body_ })),
   ("struct field", fun t => item (.struct [] [] [] true "S" [] (.named [{ name := "f", type := t }, { name := "g", type := u8 }]))),
   ("tuple struct field", fun t => item (.struct [] [] [] true "S" [] (.tuple [t, u8]))),
   ("variant field", fun t => item (.enum [] [] [] true "En" [] [([], "V", .named [{ name := "f", type := t }])])),
   ("variant", fun t => item (.enum [] [] [] true "En" [] [([], "V", .tuple [t])])),
   ("type of impl", fun t => item (.impl [] [] [] none t [] [] [])),
   ("associated type", fun t => item (.impl [] [] [] (some (.path ["Tr"])) T [("Out", t)] [] [])),
   ("constant type", fun t => item (.impl [] [] [] none T [] [("K", t, b)] []))]
def typeCases : List Case :=
  (types.flatMap fun (cn, t) => typePlaces.flatMap fun (pn, f) => typeUses.map fun (un, u) =>
    { id := s!"type {cn}, {pn}, {un}", of := u (f t) }) ++
  -- (a bound is a trait, and a trait's name)
  ([("bound", .app ["Tr"] []), ("generic bound", .app ["Tr"] [u8]), ("bound with binding", .app ["I"] [.bind "Item" u8]),
    ("long bound", .app ["std", "fmt", "Debug"] [])].flatMap fun (n, t) =>
    [{ id := s!"{n} of a function", of := .items [] [.fn { name := "g", generics := [⟨"'a", []⟩, ⟨"A", [t, t]⟩, ⟨"B", []⟩], params := [], ret := none, body := body_ }] },
     { id := s!"{n} of a struct", of := .items [] [.struct [] [] [] false "S" (genericOne t) .none] },
     { id := s!"{n} of an impl", of := .items [] [.impl [] [] (genericOne t) (some t) (.app ["S"] [.path ["A"]]) [] [] []] }])

/-! ## Trees that mean nothing

The types of the tree allow these, and `RsFile.odd` does not refuse them. -/

def degenerate : List Case :=
  [("an arm of no pattern", .matchE b [([], none, c)]), ("matches! of no pattern", .isMatch b []),
   ("a character that is none", .chr 0xD800), ("a lifetime by itself", .cast b (.life "a")),
   ("a binding by itself", .cast b (.bind "Item" u8))].map fun (n, e) => { id := n, of := .block (.gives e) }

/-! ## Lexical boundaries -/

/-- Words of Rust's, strict, reserved and weak, and what is near to being a name. -/
def words : List String :=
  Read.keywords ++ ["union", "raw", "safe", "macro_rules", "auto", "default", "_", "__", "r#type", "r#a", "'a", "a b", "1a", "a-b", "",
    "naïve", "é", "Σ", "ǅ", "名", "x₁", "x¹", "a′", "a\u00a0b", "a\u2028", "😀", "a\u200d", "\u0301"]
/-- Every place that a tree has for a name. -/
def nameUses : List (String × (String → Of)) :=
  let blk (bd : B) : Of := .block bd
  let val (e : E) : Of := blk (.gives e)
  let st (s : S) : Of := blk (.does [s])
  let item (i : Item) : Of := .items [] [i]
  let fn (f : Ast.Fn) : Of := item (.fn f)
  [("a path", fun w => val (x w)), ("a path's start", fun w => val (.path [w, "a"])), ("a path's end", fun w => val (.path ["a", w])),
   ("a statement", fun w => st (.run (x w))), ("a callee", fun w => st (.run (.call (x w) []))),
   ("a binding", fun w => st (.letV (pv w) b)), ("a mut binding", fun w => st (.letV (.bind true w) b)),
   ("a field read", fun w => val (.field b w)), ("a method", fun w => val (.method b w [] [])),
   ("a struct's field", fun w => val (.struct ["S"] [(w, b)] none)), ("a short field", fun w => val (.struct ["S"] [(w, x w)] none)),
   ("a struct's name", fun w => val (.struct [w] [] none)), ("a field of a pattern", fun w => st (.letV (.struct ["S"] [(w, pv "y")] false) b)),
   ("a constructor of a pattern", fun w => st (.letV (.con [w] []) b)), ("qualified", fun w => val (.of u8 w)),
   ("a type", fun w => st (.letS (pv "y") (some (.path [w])) none)), ("a type's argument bound", fun w => st (.letS (pv "y") (some (.app ["I"] [.bind w u8])) none)),
   ("a function", fun w => fn { name := w, params := [], ret := none, body := none_ }),
   ("a parameter", fun w => fn { name := "g", params := [(pv w, u8)], ret := none, body := none_ }),
   ("a type parameter", fun w => fn { name := "g", generics := [⟨w, []⟩], params := [], ret := none, body := none_ }),
   ("a struct", fun w => item (.struct [] [] [] false w [] .none)),
   ("a declared field", fun w => item (.struct [] [] [] false "S" [] (.named [{ name := w, type := u8 }]))),
   ("an enum", fun w => item (.enum [] [] [] false w [] [])), ("a variant", fun w => item (.enum [] [] [] false "En" [] [([], w, .none)])),
   ("an associated type", fun w => item (.impl [] [] [] (some (.path ["Tr"])) T [(w, u8)] [] [])),
   ("a constant", fun w => item (.impl [] [] [] none T [] [(w, u8, .int 1)] []))]
def lifetimeUses : List (String × (String → Of)) :=
  [("a reference's lifetime", fun w => .block (.does [.letS (pv "y") (some (.ref (some w) false u8)) none])),
   ("a lifetime argument", fun w => .block (.does [.letS (pv "y") (some (.app ["V"] [.life w])) none]))]

def nameCases : List Case :=
  (words.flatMap fun w => nameUses.map fun (un, u) => { id := s!"the name {repr w} as {un}", of := u w, mayRefuse := true }) ++
  ((words ++ ["static", "a"]).flatMap fun w => lifetimeUses.map fun (un, u) => { id := s!"the name {repr w} as {un}", of := u w, mayRefuse := true })

def moreChars : List Nat := chars ++ (List.range 32).map (· + 128) ++ [0xA0, 0xAD, 0x200B, 0x200E, 0x202E, 0x2066, 0x2069, 0xFEFF, 0x301, 0xFFFD]

def docCases : List Case :=
  (strings.zipIdx.flatMap fun (s, i) =>
    let lines := s.any (['\n', '\r'].contains ·)
    let item (n : String) (l : Item) : Case := { id := s!"{n} {i}", of := .items [] [l], mayRefuse := lines }
    [item "doc of a function" (.fn { doc := [s, "x", "", s], name := "g", params := [], ret := none, body := none_ }),
     item "doc of a struct" (.struct [s] [] [] true "S" [] (.named [{ doc := [s], name := "f", type := u8 }])),
     item "doc of an enum" (.enum [s] [] [] true "En" [] [([s], "V", .none)]),
     item "doc of an impl" (.impl [s] [] [] none T [] [] []),
     { id := s!"comment {i}", of := .items [] [.comment [s, "x"], .struct [] [] [] true "S" [] .none], mayRefuse := lines }])

def lexical : List Case :=
  (strings.zipIdx.flatMap fun (s, i) =>
    [{ id := s!"string {i}", of := .block (.gives (.str s)) },
     { id := s!"string {i} in a call", of := .block (.does [.run (.call (x "g") [.str s, .str s])]) }]) ++
  (moreChars.flatMap fun n =>
    [{ id := s!"character {n}", of := .block (.gives (.chr n)) }, { id := s!"string of {n}", of := .block (.gives (.str (str n))) },
     { id := s!"characters {n} in a range", of := .block (.gives (.range (some (.chr n)) (some (.chr n)))) }]) ++
  docCases ++ nameCases

/-! ## Numbers -/

def suffixes : List String := ["", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"]
def numberCases : List Case :=
  (numbers.zipIdx.flatMap fun (v, i) => suffixes.flatMap fun s =>
    let lit : E := if v < 0 then .un "-" (.int v.natAbs s) else .int v.natAbs s
    [("itself", lit), ("receiver", .method lit "m" [] []), ("cast", .cast lit u8), ("field base", .field lit "g"), ("indexed", .index lit b),
     ("from", .range (some lit) none), ("between", .range (some lit) (some lit)), ("to", .range none (some lit)),
     ("subtracted", .bin "-" lit lit), ("negated", .un "-" lit), ("compared", .bin "<" (.cast lit u8) lit)].map fun (n, e) =>
      { id := s!"number {i}{s} {n}", of := .block (.gives e) }) ++
  ([("x.0.1", .field (.field (x "x") "0") "1"), ("x.0.1.2", .field (.field (.field (x "x") "0") "1") "2"),
    ("x.1.0.m()", .method (.field (.field (x "x") "1") "0") "m" [] []), ("5.0", .field (.int 5) "0"), ("5.0.1", .field (.field (.int 5) "0") "1"),
    ("x.0..x.1", .range (some (.field (x "x") "0")) (some (.field (x "x") "1"))), ("..x.0.1", .range none (some (.field (.field (x "x") "0") "1"))),
    ("x.0.e1", .field (.field (x "x") "0") "e1"), ("x.10.10", .field (.field (x "x") "10") "10")].map fun (n, e) => { id := n, of := .block (.gives e) })

/-! ## Random trees -/

def names := ["a", "b", "x1", "_y", "head", "union", "raw", "naïve", "Some", "T"]
def paths : R (List String) := do
  return ← pick [[← pick names], [← pick names], ["m", ← pick names], ["crate::a::b"], ["Vec", "new"], ["self"], ["Self", "f"]]
def someStrings := ["", "a", "\"", "\\", "\n\t\r", "é", "😀", "\u2028", "\x00\x1f\x7f", "*/", "//", "\\u{41}", "{}", "'"]

partial def ty (n : Nat) : R Ty := do
  if n == 0 then return ← pick [u8, T, .path ["m", "T"]]
  let t := ty (n - 1)
  match ← upto 10 with
  | 0 => return .app [← pick names] (← few 3 t)
  | 1 => return .ref (if ← chance 3 then some "a" else none) (← chance 3) (← t)
  | 2 => return .tup (← few 3 t)
  | 3 => return .slice (← t)
  | 4 => return .dynFn (← few 3 t) (← t)
  | _ => ty 0

partial def pat (n : Nat) : R P := do
  let leaf : R P := do return ← pick [.wild, pv (← pick names), .bind true (← pick names), .path ["O", "None"]]
  if n == 0 then return ← leaf
  let p := pat (n - 1)
  match ← upto 8 with
  | 0 => return .con [← pick names] (← few 3 p)
  | 1 => return .struct [← pick names] (← few 3 do return (← pick names, ← p)) (← chance 3)
  | 2 => return .tup (← few 3 p)
  | _ => leaf

def leaf : R E := do
  match ← upto 10 with
  | 0 | 1 => return .path (← paths)
  | 2 => return .int (← pick [0, 7, 2 ^ 63, 2 ^ 128]) (← pick suffixes)
  | 3 => return .chr (← pick moreChars)
  | 4 => let rare ← chance 3; return .str (← pick (if rare then strings else someStrings))
  | 5 => return .unreachable
  | 6 => return .cont
  | 7 => return .ret none
  | _ => return x (← pick names)

/-- A named field that is called is one of the faults that are listed: a pair's field instead. -/
def callable : E → E
  | .field a g => .field a (if g.toNat?.isSome then g else "0")
  | e => e
mutual
partial def maybeOf {α} (oneIn : Nat) (g : R α) : R (Option α) := do
  if ← chance oneIn then return none else return some (← g)
partial def expr (n : Nat) : R E := do
  if n == 0 then return ← leaf
  let e := expr (n - 1)
  let bl := block (n - 1)
  let pats : R (List P) := do let p ← pat 2; let ps ← few 2 (pat 1); return p :: ps
  match ← upto 30 with
  | 0 => let o ← pick ["!", "-", "*", "&", "&mut"]; return .un o (← e)
  | 1 | 2 | 3 => let o ← pick binOps; let a ← e; return .bin o a (← e)
  | 4 => let a ← e; return .cast a (← ty 2)
  | 5 => let f ← e; return .call (callable f) (← few 3 e)
  | 6 => let r ← e; let m ← pick names; let ts ← few 2 (ty 1); return .method r m ts (← few 3 e)
  | 7 => let a ← e; return .field a (← pick ["0", "1", "g"])
  | 8 => let a ← e; return .index a (← e)
  | 9 => let a ← maybeOf 3 e; return .range a (← maybeOf 3 e)
  | 10 => return .tup (← few 3 e)
  | 11 =>
    let s ← pick names
    let fs ← few 3 do let f ← pick names; return (f, ← e)
    -- (a range with no start is one of the faults that are listed)
    let base ← if ← chance 4 then (fun | .range none _ => none | b => some b) <$> e else pure none
    return .struct [s] fs base
  | 12 => return .vec (← few 3 e)
  | 13 => return .arr (← few 3 e)
  | 14 => let a ← e; return .isMatch a (← pats)
  | 15 => let ps ← few 3 (pat 2); return .fn ps (← e)
  | 16 | 17 =>
    let qs ← conds (n - 1)
    let a ← bl
    let no ← if ← chance 2 then some <$> bl else pure none
    return .ifE qs a no
  | 18 | 19 =>
    let on ← e
    let arms ← few 3 do
      let ps ← pats
      let g ← if ← chance 4 then some <$> e else pure none
      return (ps, g, ← e)
    return .matchE on arms
  | 20 => return .block (← bl)
  | 21 => return .ret (some (← e))
  | 22 => return .ask (← e)
  | _ => leaf
partial def conds (n : Nat) : R (List Q) := do
  let one : R Q := do
    if ← chance 3 then
      let p ← pat 2
      return .isP p (← expr n)
    else return .is (← expr n)
  let q ← one
  return q :: (← few 3 one)
partial def statement (n : Nat) : R S := do
  match ← upto 9 with
  | 0 =>
    let p ← pat 2
    let t ← if ← chance 3 then some <$> ty 2 else pure none
    let v ← if ← chance 5 then pure none else some <$> expr n
    return .letS p t v
  | 1 => let p ← pat 2; let v ← expr n; return .letElse p v (← block (n - 1))
  | 2 => let l ← pick [x "y", .field (x "y") "g", .un "*" (x "y"), .index (x "y") (x "i")]; return .set l (← expr n)
  | 3 => let o ← pick assignOps; let l ← pick [x "y", .field (x "y") "g"]; return .setOp o l (← expr n)
  | 4 => let qs ← conds (n - 1); return .whileS qs (← block (n - 1))
  | 5 => return .loop (← block (n - 1))
  | _ => return .run (← expr n)
partial def block (n : Nat) : R B := do
  let ss ← if n == 0 then pure [] else few 3 (statement n)
  let last ← if ← chance 2 then some <$> expr n else pure none
  return .mk ss last
end

/-- A tree `n` levels deep along one way down. -/
def deep (n : Nat) : R E := do
  let mut e ← leaf
  for _ in [0:n] do
    let (pn, p) ← pick places
    unless pn == "struct base of" && e matches .range none _ do e := p (if pn == "callee" then callable e else e)
  return e

/-- The `i`th function of a run. -/
def function (i : Nat) : R Case := do
  let body ← match i % 10 with
    | 0 => do pure (B.gives (← deep (10 + (← upto 60))))
    | _ => block 3
  return { id := s!"random {i}", of := .block body }

def random (seed count : Nat) (each : Case → IO Unit) : IO Unit := do
  let mut g := mkStdGen seed
  for i in [0:count] do
    let (k, g') := (function i).run g
    g := g'
    each k

/-! ## Whole files -/

def gfn : Read.Fn := { name := "g", params := ["y", "z"], loop := false, body := .mk [] (some (.path ["y"])) }
def rsFn (f : Read.Fn) (ps : List String) (doc : List String := []) (pub : Bool := true) : RsItem :=
  .fn { doc, pub, params := ps.map fun p => (pv p, .path ["Nat"]), ret := .app ["Vec"] [.path ["Int"]], fn := f }

def full : Ast.Fn :=
  { doc := ["one", "", "two"], allow := ["dead_code", "clippy::x"], pub := true, const := true, name := "h",
    generics := [⟨"'a", []⟩, ⟨"A", [.path ["Clone"], .path ["std", "fmt", "Debug"]]⟩, ⟨"B", []⟩], self := .refMut,
    params := [(pv "y", .ref (some "a") false u8), (.bind true "z", T)], ret := some u8, body := .mk [.letV (pv "w") b] (some c) }

def someItems : List (String × Item) :=
  [("comment", .comment ["one", "", "two"]), ("use", .use false ["a", "b"] []), ("pub use", .use true ["crate", "rt"] ["self", "Int"]),
   ("use of one", .use false ["a"] ["b"]),
   ("struct", .struct ["d", ""] ["Clone", "Debug"] ["dead_code"] true "S" [⟨"A", [.path ["Clone"]]⟩, ⟨"B", []⟩] (.named
     [{ doc := ["f"], name := "f", type := u8 }, { pub := false, name := "g", type := .app ["V"] [.path ["A"]] }])),
   ("struct of none", .struct [] [] [] false "S0" [] .none), ("struct of nothing", .struct [] [] [] false "S1" [] (.named [])),
   ("struct of a tuple", .struct [] [] [] true "S2" [] (.tuple [u8, T])), ("struct of an empty tuple", .struct [] [] [] true "S3" [] (.tuple [])),
   ("enum", .enum ["e"] ["Clone"] ["x"] true "En" [⟨"A", []⟩] [(["v"], "V", .none), ([], "W", .tuple [u8, T]), ([], "X", .named [{ name := "f", type := u8 }]), ([], "Y", .named []), ([], "Z", .tuple [])]),
   ("enum of nothing", .enum [] [] [] false "E0" [] []),
   ("function", .fn full), ("function of self", .fn { name := "i", self := .own, params := [(pv "y", u8)], ret := none, body := none_ }),
   ("function of mut self", .fn { name := "j", self := .ownMut, params := [], ret := none, body := none_ }),
   ("function of &self", .fn { name := "k", self := .ref, params := [], ret := none, body := none_ }),
   ("impl of nothing", .impl [] [] [] (some (.path ["Copy"])) (.path ["S"]) [] [] []),
   ("impl", .impl ["d"] ["x"] [⟨"'a", []⟩, ⟨"A", [.path ["Clone"]]⟩] (some (.app ["Tr"] [.path ["A"]])) (.app ["S"] [.life "a", .path ["A"]])
     [("Item", .ref (some "a") false (.path ["A"])), ("Out", u8)] [("K", u8, .int 1), ("L", T, .struct ["S"] [] none)] [full, full]),
   ("impl of a function", .impl [] [] [] none (.path ["S"]) [] [] [full])]

def fileCases : List Case :=
  (someItems.map fun (n, i) => { id := n, of := .items ["// top"] [i] }) ++
  (someItems.flatMap fun (an, a) => someItems.map fun (bn, i) => { id := s!"{an}, then {bn}", of := .items [] [a, i] }) ++
  [{ id := "nothing", of := .items [] [] },
   { id := "all", of := .items ["// top", ""] (someItems.map (·.2)) },
   -- the runtime: rt.rs and num.rs
   { id := "rtItems", of := .items ["// rt"] rtItems }, { id := "numItems", of := .items ["// num"] numItems },
   -- generated files
   { id := "an empty file", of := .file {} },
   { id := "a file", of := .file { items := [.type (.enum ["e"] ["Clone"] [] true "En" [] [([], "V", .none)]),
      .free (.impl [] [] [] (some (.path ["Drop"])) (.path ["En"]) [] [] [{ name := "drop", self := .refMut, params := [], ret := none, body := none_ }]),
      rsFn gfn ["y", "z"] ["d"], rsFn { gfn with loop := true, name := "l", body := .mk [.assign "y" (.path ["z"])] (some .cont) } ["y", "z"] [] false] } },
   { id := "a file that uses rt", of := .file { items := [rsFn { gfn with body := .mk [] (some (.call (.path ["rt", "f"]) [.path ["Nat", "zero"]])) } ["y", "z"]] } },
   { id := "other parameters than its tree's", of := .file { items := [rsFn gfn ["z", "y"]] }, mayRefuse := true },
   { id := "a function as a type", of := .file { items := [.type (.fn full)] }, mayRefuse := true }]

def all : List (String × List Case) :=
  [("pairs", expressionPairs ++ statementCases ++ patternCases ++ degenerate), ("types", typeCases), ("lexical", lexical),
   ("numbers", numberCases), ("files", fileCases)]

/-! ## Faults -/

/-- The faults that no test of this kind can find, and why. -/
def harmless : List (String × String) :=
  [("no parentheses: guard", "a guard ends at `=>`, which no expression goes on past"),
   ("no escape: delete", "U+007F may stand in a literal as it is"),
   ("no escape: beyond ASCII", "any other character may stand in a literal as it is (rustc has a lint for those that turn text around)")]

def faulty (F : String) : Of → String
  | .block b => "\n".intercalate (RustFaulty.bLines F b)
  | .file f => RustFaulty.file F ["// Generated by leanto. Do not edit."] (astItems f)
  | .items top l => RustFaulty.file F top l

def faults (seed : Nat) : IO Unit := do
  let rand ← IO.mkRef ([] : List Case)
  random seed 300 fun k => rand.modify (k :: ·)
  let groups := all.map (·.2) ++ [← rand.get]
  emit [("faults", ja ((RustFaulty.faults ++ RustFaulty.oddFaults).map .str)),
    ("harmless", Json.mkObj (harmless.map fun (f, w) => (f, Json.str w)))]
  let mut n := 0
  for cases in groups do
   -- (of each part's trees, a fault is done with once it has some texts that differ)
   let mut seen : Std.HashMap String Nat := {}
   for k in cases do
     let real := text k.of
     unless faulty "" k.of == real do throw <| IO.userError s!"RustFaulty.lean writes {k.id} otherwise than RustAst.lean does:\n{faulty "" k.of}\n{real}"
     let f' := rsFile k.of
     unless RustFaulty.odd "" f' == f'.odd do throw <| IO.userError s!"RustFaulty.lean says otherwise of {k.id} than RustSyntax.lean does"
     if (odd k.of).isEmpty then
       if (known k.of).isSome then continue
       for f in RustFaulty.faults do
         if seen.getD f 0 ≥ 60 then continue
         let t := faulty f k.of
         if t != real then
           emit [("fault", f), ("id", k.id), ("kind", kind k.of), ("text", t), ("tree", tree k.of)]
           seen := seen.insert f (seen.getD f 0 + 1)
           n := n + 1
     else
       -- a check of names that is gone lets through what has to read as its tree, or it was for nothing
       for f in RustFaulty.oddFaults do
         if seen.getD f 0 ≥ 60 then continue
         if (oddly k.of (RustFaulty.odd f f')).isEmpty then
           emit [("fault", f), ("id", k.id), ("kind", kind k.of), ("text", real), ("tree", tree k.of)]
           seen := seen.insert f (seen.getD f 0 + 1)
           n := n + 1
  done n

end PrinterTest.Rust

open PrinterTest.Rust in
def main (args : List String) : IO UInt32 := do
  let emitAll (cs : List Case) : IO Unit := do
    for k in cs do emit (line k)
    done cs.length
  match args with
  | ["random", seed, count] =>
    let n ← IO.mkRef 0
    random seed.toNat! count.toNat! fun k => do
      emit (line k)
      n.modify (· + 1)
    done (← n.get)
  | ["faults", seed] => faults seed.toNat!
  | [part] => match all.lookup part with
    | some cs => emitAll cs
    | none => IO.eprintln s!"no part {part}"; return 1
  | _ => IO.eprintln "pairs, types, lexical, numbers, files, random <seed> <count>, or faults <seed>"; return 1
  return 0
