import Leanto.Backend.Rust.RustSyntax
/-!
# Rust's printer with one fault

The writing of RustAst.lean, and the check of names of RustSyntax.lean, again, with a place for each fault. With no fault they say what those
say, which Rust.lean checks of every tree: the copy can't come to differ from them unnoticed.
-/
namespace PrinterTest.RustFaulty
open Leanto.Backend.Rust Leanto.Backend.Rust.Ast
open Leanto.Backend.Rust.Read (inWord keywords)

/-- The operators that the printer is given: any, since it writes all alike. -/
def binOps : List String := ["||", "&&", "==", "!=", "<", "<=", ">", ">=", "|", "^", "&", "<<", ">>", "+", "-", "*", "/", "%"]
def assignOps : List String := ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"]

/-- The places where `inner`, `head`, `asked` or `given` may put parentheses. -/
def sites : List String :=
  ["unary", "left", "right", "cast", "callee", "receiver", "field base", "indexed", "asked with ?", "from", "to", "guard", "match scrutinee",
   "condition", "in a chain", "let scrutinee", "let else"]

def faults : List String :=
  sites.map ("no parentheses: " ++ ·) ++
  ["no parentheses: && after let =", "no parentheses: a number before . [ ?",
   "no escape: the quote in a string", "no escape: the quote in a character", "no escape: backslash in a string",
   "no escape: backslash in a character", "no escape: line feed", "no escape: other controls", "no escape: delete", "no escape: beyond ASCII",
   "no escape: braces", "escape in decimal",
   "no comma: expression of one", "no comma: pattern of one", "no comma: type of one",
   "swapped: type arguments", "swapped: types of a tuple", "swapped: parameters of dyn Fn", "swapped: parts of a pattern",
   "swapped: parts of a tuple pattern", "swapped: alternatives", "swapped: operands", "swapped: arguments", "swapped: arguments of a method",
   "swapped: index", "swapped: ends of a range", "swapped: elements of a tuple", "swapped: elements of vec!", "swapped: elements of an array",
   "swapped: fields of a struct", "swapped: parameters of a closure", "swapped: branches of if", "swapped: arms", "swapped: conditions",
   "swapped: sides of =", "swapped: statements", "swapped: names of use", "swapped: derive", "swapped: allow", "swapped: bounds",
   "swapped: generics", "swapped: parameters", "swapped: fields of a tuple struct", "swapped: declared fields", "swapped: variants",
   "swapped: types of impl", "swapped: constants", "swapped: functions of impl", "swapped: items",
   "dropped: lifetime", "dropped: mut of a reference", "dropped: result of dyn Fn", "dropped: mut of a binding", "dropped: .. of a pattern",
   "dropped: turbofish", "dropped: suffix", "dropped: cast", "dropped: base of a struct", "dropped: vec!", "dropped: ! of matches!",
   "dropped: ! of unreachable!", "dropped: else", "dropped: guard", "dropped: , of an arm", "dropped: value of return", "dropped: ?",
   "dropped: type of let", "dropped: ; of let", "dropped: ; of a statement", "dropped: operator of +=", "dropped: {} of nothing",
   "dropped: braces of a block", "dropped: doc", "dropped: derive", "dropped: allow", "dropped: bounds", "dropped: generics",
   "dropped: mut of self", "dropped: pub of a function", "dropped: const", "dropped: self", "dropped: result type", "dropped: pub of a field",
   "dropped: pub of use", "dropped: pub of a type", "dropped: ; of a struct", "dropped: trait of impl",
   "always short: pattern", "always short: struct", "collapsed else"]

variable (F : String)

def swap {α} (on : Bool) (l : List α) : List α := if on then l.reverse else l
def swap2 {α} (on : Bool) (a b : α) : α × α := if on then (b, a) else (a, b)



def join (p : List String) : String := "::".intercalate p
def commas (xs : List String) : String := ", ".intercalate xs
/-- What a tuple of one has after it. -/
def tupled (what : String) (xs : List String) : String := match xs with
  | [x] => if F == s!"no comma: {what} of one" then s!"({x})" else s!"({x},)"
  | xs => s!"({commas xs})"
/-- A character of a literal: as it is from a space to `~`, and else by its number. -/
def charText (quote c : Char) : String :=
  let n := c.toNat
  let q := if quote == '"' then "string" else "character"
  if c == quote then (if F == s!"no escape: the quote in a {q}" then c.toString else "\\" ++ c.toString)
  else if c == '\\' then (if F == s!"no escape: backslash in a {q}" then "\\" else "\\\\")
  else if c == '\n' then (if F == "no escape: line feed" then "\n" else "\\n")
  else if 32 ≤ n && n < 127 then c.toString
  else if n < 32 && F == "no escape: other controls" then c.toString
  else if n == 127 && F == "no escape: delete" then c.toString
  else if 127 < n && F == "no escape: beyond ASCII" then c.toString
  else if F == "no escape: braces" then "\\u" ++ String.ofList (Nat.toDigits 16 n)
  else if F == "escape in decimal" then "\\u{" ++ toString n ++ "}"
  else "\\u{" ++ String.ofList (Nat.toDigits 16 n) ++ "}"
def inner (b : List String) : List String := b.map fun l => if l.isEmpty then l else "    " ++ l

partial def tyText : Ty → String
  | .app p [] => join p
  | .app p as => s!"{join p}<{commas (swap (F == "swapped: type arguments") (as.map (tyText)))}>"
  | .ref l m t => "&" ++ (match l with | some l => if F == "dropped: lifetime" then "" else s!"'{l} " | none => "") ++
      (if m && F != "dropped: mut of a reference" then "mut " else "") ++ (tyText t)
  | .tup ts => tupled F "type" (swap (F == "swapped: types of a tuple") (ts.map (tyText)))
  | .slice t => s!"[{(tyText t)}]"
  | .life x => s!"'{x}"
  | .bind x t => s!"{x} = {(tyText t)}"
  | .dynFn as r => s!"&dyn Fn({commas (swap (F == "swapped: parameters of dyn Fn") (as.map (tyText)))}){if F == "dropped: result of dyn Fn" then "" else s!" -> {(tyText r)}"}"
partial def pText : P → String
  | .wild => "_"
  | .bind m x => if m && F != "dropped: mut of a binding" then "mut " ++ x else x
  | .path p => join p
  | .con p ps => s!"{join p}({commas (swap (F == "swapped: parts of a pattern") (ps.map (pText)))})"
  | .struct p fs more =>
    let field : String × P → String := fun (f, q) => let q := (pText q); if f == q || F == "always short: pattern" then f else s!"{f}: {q}"
    s!"{join p} \{ {commas (fs.map field ++ if more && F != "dropped: .. of a pattern" then [".."] else [])} }"
  | .tup ps => tupled F "pattern" (swap (F == "swapped: parts of a tuple pattern") (ps.map (pText)))
def anyOf (ps : List P) : String := " | ".intercalate (swap (F == "swapped: alternatives") (ps.map (pText F)))
def turbofish (ts : List Ty) : String := if ts.isEmpty || F == "dropped: turbofish" then "" else s!"::<{commas (ts.map (tyText F))}>"

/-- What nothing beside it can take a part of, wherever it is: `S { f: 1 }` isn't, since `{` after `if` begins a block. -/
def closed : E → Bool
  | .path _ | .of .. | .int .. | .chr _ | .str _ | .call .. | .method .. | .field .. | .index .. | .tup _ | .vec _ | .arr _ | .isMatch .. | .unreachable | .ask _ => true
  | _ => false

/-- `head` before the first of `ls` and `after` after the last. -/
def around (head : String) (ls : List String) (after : String) : List String := match ls with
  | [] => [head ++ after]
  | [l] => [head ++ l ++ after]
  | l :: ls => (head ++ l) :: ls.dropLast ++ [ls.getLast?.getD "" ++ after]

/-- An operator, and what begins with a word and ends in `}`: rustc would rather have no parentheses around one where nothing else is. An
operator's operands are in parentheses, so that no `{` in it is bare. -/
partial def alone : E → Bool | .bin .. | .un .. | .cast .. | .ifE .. | .matchE .. => true | _ => false
/-- The last line of one and the first of the other are one. -/
partial def glue (a b : List String) : List String := match a.reverse, b with
  | l :: r, m :: b => r.reverse ++ (l ++ m) :: b
  | [], b => b
  | _, [] => a
partial def around1 (head ls : List String) (after : String) : List String := around "" (glue head ls) after
partial def between (xs : List (List String)) : List String := match xs with
  | [] => [""]
  | x :: xs => xs.foldl (fun a b => glue (around "" a ", ") b) x

mutual
/-- An expression by itself, in lines: only a block has more than one. -/
partial def eLines (e : E) : List String :=
  let list (head : List String) (es : List E) (after : String) : List String := around1 head (between (es.map (eLines))) after
  match e with
  | .path p => [join p]
  | .of t f => [s!"<{(tyText F t)}>::{f}"]
  | .int n s => [s!"{n}{if F == "dropped: suffix" then "" else s}"]
  | .chr n => [s!"'{charText F '\'' (Char.ofNat n)}'"]
  | .str s => ["\"" ++ String.join (s.toList.map (charText F '"')) ++ "\""]
  | .un o e => around (if o == "&mut" then "&mut " else o) ((einner e "unary")) ""
  | .bin o a b => let (a, b) := swap2 (F == "swapped: operands") ((einner a "left")) ((einner b "right")); glue (around "" a s!" {o} ") b
  | .cast e t => around "" ((einner e "cast")) (if F == "dropped: cast" then "" else s!" as {(tyText F t)}")
  | .call f es => list (around "" ((einner f "callee")) "(") (swap (F == "swapped: arguments") es) ")"
  | .method e m ts es => list (around "" ((head e "receiver")) s!".{m}{turbofish F ts}(") (swap (F == "swapped: arguments of a method") es) ")"
  | .field e f => around "" ((head e "field base")) s!".{f}"
  | .index e i => let (a, b) := swap2 (F == "swapped: index") ((head e "indexed")) (eLines i); glue (around "" a "[") (around "" b "]")
  | .range a b => let (a, b) := swap2 (F == "swapped: ends of a range") ((a.map fun a => (einner a "from")).getD [""]) ((b.map fun b => (einner b "to")).getD [""])
    glue (around "" a "..") b
  | .tup [e] => around "(" (eLines e) (if F == "no comma: expression of one" then ")" else ",)")
  | .tup es => list ["("] (swap (F == "swapped: elements of a tuple") es) ")"
  | .vec es => list [if F == "dropped: vec!" then "[" else "vec!["] (swap (F == "swapped: elements of vec!") es) "]"
  | .arr es => list ["["] (swap (F == "swapped: elements of an array") es) "]"
  | .struct p [] none => [join p ++ " {}"]
  | .struct p fs base =>
    let field : String × E → List String := fun (f, e) => match e with
      | .path [x] => if x == f || F == "always short: struct" then [f] else [s!"{f}: {x}"]
      | e => around s!"{f}: " (eLines e) ""
    let base := if F == "dropped: base of a struct" then none else base
    around1 [join p ++ " { "] (between ((swap (F == "swapped: fields of a struct") fs).map field ++ (base.map fun e => around ".." (eLines e) "").toList)) " }"
  | .isMatch e ps => around (if F == "dropped: ! of matches!" then "matches(" else "matches!(") (eLines e) s!", {anyOf F ps})"
  | .unreachable => [if F == "dropped: ! of unreachable!" then "unreachable()" else "unreachable!()"]
  | .fn ps e => around s!"|{commas (swap (F == "swapped: parameters of a closure") (ps.map (pText F)))}| " (eLines e) ""
  | .ifE qs a b => glue (around "if " (conditions qs) " ") (match b with
    | none => (bLines a)
    | some b' =>
      if F == "dropped: else" then (bLines a) else
      let (a, b') := swap2 (F == "swapped: branches of if") a b'
      match b' with
      | .mk ss (some e@(.ifE ..)) =>
        if ss.isEmpty || F == "collapsed else" then glue (around "" (bLines a) " else ") (eLines e) else glue (around "" (bLines a) " else ") (bLines b')
      | b' => glue (around "" (bLines a) " else ") (bLines b'))
  | .matchE e arms =>
    let arm : List P × Option E × E → List String := fun (ps, g, e) =>
      glue (glue [anyOf F ps] (match g with
        | some g => if F == "dropped: guard" then [" => "] else around " if " ((einner g "guard")) " => "
        | none => [" => "])) (around "" (eLines e) (if F == "dropped: , of an arm" then "" else ","))
    around "match " ((asked e "match scrutinee")) " {" ++ inner ((swap (F == "swapped: arms") arms).flatMap arm) ++ ["}"]
  | .block b => (bLines b)
  | .ret none => ["return"]
  | .ret (some e) => if F == "dropped: value of return" then ["return"] else around "return " (eLines e) ""
  | .cont => ["continue"]
  | .ask e => around "" ((head e "asked with ?")) (if F == "dropped: ?" then "" else "?")
/-- Beside an operator, or before a `{`. -/
partial def einner (e : E) (site : String) : List String := if closed e || F == s!"no parentheses: {site}" then (eLines e) else around "(" (eLines e) ")"
/-- Before `.f`, `[i]` or `?`: `5.f` is no field of 5. -/
partial def head (e : E) (site : String) : List String := match e with
  | .int .. => if F == "no parentheses: a number before . [ ?" then (eLines e) else around "(" (eLines e) ")"
  | e => einner e site
/-- After `match`, `if` or `while`. -/
partial def asked (e : E) (site : String) : List String := if alone e then (eLines e) else einner e site
/-- After `let p =` where there is a condition: `a && b` would be two conditions. -/
partial def given (e : E) (site : String) : List String :=
  if alone e && (!(e matches .bin ..) || F == "no parentheses: && after let =") then (eLines e) else einner e site
/-- `let p = e` is in no parentheses. -/
partial def conditions (qs : List Q) : List String :=
  let one : Q → List String
    | .is e => if qs.length == 1 then (asked e "condition") else (einner e "in a chain")
    | .isP p e => around s!"let {(pText F p)} = " ((given e "let scrutinee")) ""
  match swap (F == "swapped: conditions") qs with
  | [] => ["true"]
  | q :: qs => qs.foldl (fun ls q => glue (around "" ls " && ") (one q)) (one q)
partial def sLines : S → List String
  | .letS p t e =>
    let head := s!"let {(pText F p)}{match t with | some t => if F == "dropped: type of let" then "" else s!": {(tyText F t)}" | none => ""}"
    let semi := if F == "dropped: ; of let" then "" else ";"
    match e with | some e => around s!"{head} = " (eLines e) semi | none => [head ++ semi]
  -- (`}` right before `else` is an error)
  | .letElse p e b => glue (around s!"let {(pText F p)} = " (if e matches .ifE .. | .matchE .. then (einner e "let else") else (given e "let else")) " else ") (around "" (bLines b) ";")
  | .set l e => let (l, e) := swap2 (F == "swapped: sides of =") l e; glue (around "" (eLines l) " = ") (around "" (eLines e) ";")
  | .setOp o l e => glue (around "" (eLines l) (if F == "dropped: operator of +=" then " = " else s!" {o}= ")) (around "" (eLines e) ";")
  | .run e => match e with
    | .ifE .. | .matchE .. | .block _ => (eLines e)
    | e => around "" (eLines e) (if F == "dropped: ; of a statement" then "" else ";")
  | .whileS qs b => glue (around "while " (conditions qs) " ") (bLines b)
  | .loop b => glue ["loop "] (bLines b)
/-- With its braces. -/
partial def bLines : B → List String
  | .mk [] none => [if F == "dropped: {} of nothing" then "" else "{}"]
  | .mk ss last =>
    let ls := inner ((swap (F == "swapped: statements") ss).flatMap (sLines) ++ ((last.map (eLines)).getD []))
    if F == "dropped: braces of a block" then ls else ["{"] ++ ls ++ ["}"]
end

def docs (ls : List String) : List String := if F == "dropped: doc" then [] else ls.map fun l => if l.isEmpty then "///" else s!"/// {l}"
def attr (name : String) (xs : List String) : List String :=
  if xs.isEmpty || F == s!"dropped: {name}" then [] else [s!"#[{name}({commas (swap (F == s!"swapped: {name}") xs)})]"]
def genericsText (ps : List Param) : String :=
  let one (p : Param) : String := p.name ++ if p.bounds.isEmpty || F == "dropped: bounds" then "" else ": " ++ " + ".intercalate (swap (F == "swapped: bounds") (p.bounds.map (tyText F)))
  if ps.isEmpty || F == "dropped: generics" then "" else s!"<{commas (swap (F == "swapped: generics") (ps.map one))}>"
def selfText : Self → List String
  | .no => [] | .own => ["self"] | .ownMut => [if F == "dropped: mut of self" then "self" else "mut self"] | .ref => ["&self"]
  | .refMut => [if F == "dropped: mut of self" then "&self" else "&mut self"]

def fnLines (f : Fn) : List String :=
  let head := s!"{if f.pub && F != "dropped: pub of a function" then "pub " else ""}{if f.const && F != "dropped: const" then "const " else ""}fn {f.name}{genericsText F f.generics}"
  let ps := (if F == "dropped: self" then [] else selfText F f.self) ++ (swap (F == "swapped: parameters") f.params).map fun (p, t) => s!"{(pText F p)}: {(tyText F t)}"
  docs F f.doc ++ attr F "allow" f.allow ++ glue [s!"{head}({commas ps}){match f.ret with | some t => if F == "dropped: result type" then "" else s!" -> {(tyText F t)}" | none => ""} "] (bLines F f.body)

/-- The fields of a structure or a variant, as lines, and whether a structure ends in `;` after them. -/
def fieldsLines (pubs : Bool) : Fields → List String × Bool
  | .none => ([""], true)
  | .tuple ts => ([s!"({commas (swap (F == "swapped: fields of a tuple struct") (ts.map (tyText F)))})"], true)
  | .named [] => ([" {}"], false)
  | .named fs => ([" {"] ++ inner ((swap (F == "swapped: declared fields") fs).flatMap fun f =>
      docs F f.doc ++ [s!"{if pubs && f.pub && F != "dropped: pub of a field" then "pub " else ""}{f.name}: {tyText F f.type},"]) ++ ["}"], false)

def itemLines : Item → List String
  | .comment ls => ls.map fun l => if l.isEmpty then "//" else s!"// {l}"
  | .use pub p ns =>
    let pub := if F == "dropped: pub of use" then "" else if pub then "pub " else ""
    match ns with
    | [] => [s!"{pub}use {join p};"]
    | ns => [s!"{pub}use {join p}::\{{commas (swap (F == "swapped: names of use") ns)}};"]
  | .struct doc derive allow pub n gs fs =>
    let (ls, semi) := fieldsLines F true fs
    docs F doc ++ attr F "derive" derive ++ attr F "allow" allow ++ around s!"{if pub && F != "dropped: pub of a type" then "pub " else ""}struct {n}{genericsText F gs}" ls (if semi && F != "dropped: ; of a struct" then ";" else "")
  | .enum doc derive allow pub n gs cs =>
    docs F doc ++ attr F "derive" derive ++ attr F "allow" allow ++ [s!"{if pub && F != "dropped: pub of a type" then "pub " else ""}enum {n}{genericsText F gs} \{"] ++
      inner ((swap (F == "swapped: variants") cs).flatMap fun (d, c, fs) => docs F d ++ around c (fieldsLines F false fs).1 ",") ++ ["}"]
  | .fn f => fnLines F f
  | .impl doc allow gs tr t types consts fns =>
    let head := s!"impl{genericsText F gs} {match tr with | some tr => if F == "dropped: trait of impl" then "" else s!"{(tyText F tr)} for " | none => ""}{(tyText F t)} \{"
    let parts := (if types.isEmpty then [] else [(swap (F == "swapped: types of impl") types).map fun (x, t) => s!"type {x} = {(tyText F t)};"]) ++
      (if consts.isEmpty then [] else [(swap (F == "swapped: constants") consts).flatMap fun (x, t, e) => around s!"pub const {x}: {(tyText F t)} = " (eLines F e) ";"]) ++
      (swap (F == "swapped: functions of impl") fns).map (fnLines F)
    if parts.isEmpty then docs F doc ++ attr F "allow" allow ++ [head ++ "}"]
    else docs F doc ++ attr F "allow" allow ++ [head] ++ inner ([""].intercalate parts) ++ ["}"]

/-- A file: the lines before its items, and the items with a line between two, but for what is used. -/
def file (top : List String) (items : List Item) : String :=
  let uses := items.filterMap fun | i@(.use ..) => some i | _ => none
  let rest := items.filter fun | .use .. => false | _ => true
  "\n".intercalate (top ++ uses.flatMap (itemLines F) ++ (if uses.isEmpty then [] else [""]) ++ [""].intercalate ((swap (F == "swapped: items") rest).map (itemLines F)) ++ [""])

/-! ## The check of names -/

/-- Each check that can be left out: a word of the language taken for a name, and the others. -/
def oddFaults : List String := keywords.map ("keyword as a name: " ++ ·) ++ ["no check: names", "no check: paths", "no check: a comment's line"]

def isName (x : String) : Bool :=
  !x.isEmpty && x.all inWord && !x.front.isDigit && x != "_" && (!keywords.contains x || F == s!"keyword as a name: {x}")
def odd (f : RsFile) : List String :=
  let items := f.items.map (·.ast)
  let n := Ast.namesOf items
  let pathOk (p : List String) : Bool := !p.isEmpty && (parts p).zipIdx.all fun (x, i) => isName F x || i == 0 && ["crate", "self", "Self", "true", "false"].contains x
  (if F == "no check: names" then [] else n.names.toList.filter (fun x => !isName F x && x != "self")) ++
    (if F == "no check: paths" then [] else (n.paths.toList.filter (!pathOk ·)).map Ast.join) ++
    (if F != "no check: a comment's line" && items.any (·.docs.any (·.any (['\n', '\r'].contains ·))) then ["a comment's line"] else []) ++
    f.items.flatMap fun
      | .type (.struct ..) | .type (.enum ..) | .free (.enum ..) | .free (.impl ..) => []
      | .type _ | .free _ => ["an item that is no type"]
      | .fn g => if g.params.map (fun | (.bind _ x, _) => x | _ => "") == g.fn.params then [] else [s!"{g.fn.name}'s parameters"]

end PrinterTest.RustFaulty
