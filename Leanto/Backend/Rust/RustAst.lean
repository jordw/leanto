/-!
# Rust, as a tree, and how it is written

`Item` is what a file of Rust has in it: of generated code, and of rt.rs and num.rs. `Item.lines` writes it. An expression inside of another is
in parentheses unless nothing beside it could take a part of it (`E.closed`), whatever the operators: how tightly they bind is nowhere.
-/
namespace Leanto.Backend.Rust.Ast

/-- `bind`: `Item = T`, in a trait's arguments. -/
inductive Ty where
  /-- `a::b<args>` -/
  | app (p : List String) (args : List Ty)
  | ref (life : Option String) (isMut : Bool) (t : Ty)
  | tup (ts : List Ty)
  | slice (t : Ty)
  | life (x : String)
  | bind (x : String) (t : Ty)
  /-- `&dyn Fn(as) -> r` -/
  | dynFn (as : List Ty) (r : Ty)
  deriving Repr, Inhabited, BEq
@[match_pattern] abbrev Ty.path (p : List String) : Ty := .app p []

inductive P where
  | wild
  | bind (isMut : Bool) (x : String)
  | path (p : List String)
  | con (p : List String) (ps : List P)
  /-- `more`: with `..` -/
  | struct (p : List String) (fs : List (String × P)) (more : Bool)
  | tup (ps : List P)
  deriving Repr, Inhabited, BEq

mutual
inductive E where
  | path (p : List String)
  /-- `<T>::f` -/
  | of (t : Ty) (f : String)
  | int (n : Nat) (suffix : String := "")
  | chr (n : Nat)
  | str (s : String)
  /-- `!` `-` `*` `&` `&mut` -/
  | un (o : String) (e : E)
  | bin (o : String) (a b : E)
  | cast (e : E) (t : Ty)
  | call (f : E) (es : List E)
  /-- `e.m::<ts>(es)` -/
  | method (e : E) (m : String) (ts : List Ty) (es : List E)
  | field (e : E) (f : String)
  | index (e i : E)
  | range (a b : Option E)
  | tup (es : List E)
  | struct (p : List String) (fs : List (String × E)) (base : Option E)
  | vec (es : List E)
  /-- `[a, b]` -/
  | arr (es : List E)
  /-- `matches!(e, p | q)` -/
  | isMatch (e : E) (ps : List P)
  | unreachable
  | fn (ps : List P) (e : E)
  /-- A condition is `q && …`, each of them an expression or `let p = e`. -/
  | ifE (qs : List Q) (a : B) (b : Option B)
  | matchE (e : E) (arms : List (List P × Option E × E))
  | block (b : B)
  | ret (e : Option E)
  | cont
  /-- `e?` -/
  | ask (e : E)
inductive Q where
  | is (e : E)
  | isP (p : P) (e : E)
inductive S where
  | letS (p : P) (t : Option Ty) (e : Option E)
  | letElse (p : P) (e : E) (b : B)
  | set (l e : E)
  /-- `l += e`; `o`: `+` -/
  | setOp (o : String) (l e : E)
  | run (e : E)
  | whileS (qs : List Q) (b : B)
  | loop (b : B)
inductive B where
  | mk (ss : List S) (last : Option E)
end
instance : Inhabited E := ⟨E.unreachable⟩
instance : Inhabited B := ⟨B.mk [] none⟩
instance : Inhabited S := ⟨S.loop default⟩
instance : Inhabited Q := ⟨Q.is default⟩

/-! Short names for common forms. -/
def E.dot (e : E) (m : String) (es : List E := []) : E := .method e m [] es
def B.does (ss : List S) : B := .mk ss none
def B.gives (e : E) : B := .mk [] (some e)
def S.letV (p : P) (e : E) : S := .letS p none (some e)

/-- `A: Clone + Debug`; `'a`, without a bound. -/
structure Param where
  name : String
  bounds : List Ty := []
  deriving Repr, Inhabited, BEq
/-- What `self` is: `self`, `mut self`, `&self`, `&mut self`. -/
inductive Self where | no | own | ownMut | ref | refMut deriving Repr, Inhabited, BEq

structure Fn where
  doc : List String := []
  /-- the lints that it is allowed -/
  allow : List String := []
  pub : Bool := false
  const : Bool := false
  name : String
  generics : List Param := []
  self : Self := .no
  params : List (P × Ty)
  ret : Option Ty
  body : B
  deriving Inhabited

structure Field where
  doc : List String := []
  pub : Bool := true
  name : String
  type : Ty
  deriving Repr, Inhabited, BEq
inductive Fields where
  | none | named (fs : List Field) | tuple (ts : List Ty)
  deriving Repr, Inhabited, BEq

inductive Item where
  | comment (ls : List String)
  | use (pub : Bool) (p : List String) (names : List String)
  | struct (doc derive allow : List String) (pub : Bool) (name : String) (generics : List Param) (fs : Fields)
  | enum (doc derive allow : List String) (pub : Bool) (name : String) (generics : List Param) (cs : List (List String × String × Fields))
  | fn (f : Fn)
  /-- `impl<generics> trait for type`; `types`: `type Item = T;` -/
  | impl (doc allow : List String) (generics : List Param) (trait : Option Ty) (type : Ty) (types : List (String × Ty)) (consts : List (String × Ty × E)) (fns : List Fn)
  deriving Inhabited

/-! ## Writing -/

def join (p : List String) : String := "::".intercalate p
def commas (xs : List String) : String := ", ".intercalate xs
/-- What a tuple of one has after it. -/
def tupled (xs : List String) : String := match xs with | [x] => s!"({x},)" | xs => s!"({commas xs})"
/-- A character of a literal: as it is from a space to `~`, and else by its number. -/
def charText (quote c : Char) : String :=
  let n := c.toNat
  if c == quote || c == '\\' then "\\" ++ c.toString else if c == '\n' then "\\n"
  else if 32 ≤ n && n < 127 then c.toString else "\\u{" ++ String.ofList (Nat.toDigits 16 n) ++ "}"
def inner (b : List String) : List String := b.map fun l => if l.isEmpty then l else "    " ++ l

partial def Ty.text : Ty → String
  | .app p [] => join p
  | .app p as => s!"{join p}<{commas (as.map Ty.text)}>"
  | .ref l m t => "&" ++ (match l with | some l => s!"'{l} " | none => "") ++ (if m then "mut " else "") ++ t.text
  | .tup ts => tupled (ts.map Ty.text)
  | .slice t => s!"[{t.text}]"
  | .life x => s!"'{x}"
  | .bind x t => s!"{x} = {t.text}"
  | .dynFn as r => s!"&dyn Fn({commas (as.map Ty.text)}) -> {r.text}"
partial def P.text : P → String
  | .wild => "_"
  | .bind m x => if m then "mut " ++ x else x
  | .path p => join p
  | .con p ps => s!"{join p}({commas (ps.map P.text)})"
  | .struct p fs more =>
    let field : String × P → String := fun (f, q) => let q := q.text; if f == q then f else s!"{f}: {q}"
    s!"{join p} \{ {commas (fs.map field ++ if more then [".."] else [])} }"
  | .tup ps => tupled (ps.map P.text)
def anyOf (ps : List P) : String := " | ".intercalate (ps.map P.text)
def turbofish (ts : List Ty) : String := if ts.isEmpty then "" else s!"::<{commas (ts.map Ty.text)}>"

/-- What nothing beside it can take a part of, wherever it is: `S { f: 1 }` isn't, since `{` after `if` begins a block. -/
def E.closed : E → Bool
  | .path _ | .of .. | .int .. | .chr _ | .str _ | .call .. | .method .. | .field .. | .index .. | .tup _ | .vec _ | .arr _ | .isMatch .. | .unreachable | .ask _ => true
  | _ => false

/-- `head` before the first of `ls` and `after` after the last. -/
def around (head : String) (ls : List String) (after : String) : List String := match ls with
  | [] => [head ++ after]
  | [l] => [head ++ l ++ after]
  | l :: ls => (head ++ l) :: ls.dropLast ++ [ls.getLast?.getD "" ++ after]

mutual
/-- An expression by itself, in lines: only a block has more than one. -/
partial def E.lines (e : E) : List String :=
  let list (head : List String) (es : List E) (after : String) : List String := around1 head (between (es.map E.lines)) after
  match e with
  | .path p => [join p]
  | .of t f => [s!"<{t.text}>::{f}"]
  | .int n s => [s!"{n}{s}"]
  | .chr n => [s!"'{charText '\'' (Char.ofNat n)}'"]
  | .str s => ["\"" ++ String.join (s.toList.map (charText '"')) ++ "\""]
  | .un o e => around (if o == "&mut" then "&mut " else o) e.inner ""
  | .bin o a b => glue (around "" a.inner s!" {o} ") b.inner
  | .cast e t => around "" e.inner s!" as {t.text}"
  | .call f es => list (around "" f.callee "(") es ")"
  | .method e m ts es => list (around "" e.head s!".{m}{turbofish ts}(") es ")"
  | .field e f => around "" e.head s!".{f}"
  | .index e i => glue (around "" e.head "[") (around "" i.lines "]")
  | .range a b => glue (around "" ((a.map E.inner).getD [""]) "..") ((b.map E.inner).getD [""])
  | .tup [e] => around "(" e.lines ",)"
  | .tup es => list ["("] es ")"
  | .vec es => list ["vec!["] es "]"
  | .arr es => list ["["] es "]"
  | .struct p [] none => [join p ++ " {}"]
  | .struct p fs base =>
    let field : String × E → List String := fun (f, e) => match e with
      | .path [x] => if x == f then [f] else [s!"{f}: {x}"]
      | e => around s!"{f}: " e.lines ""
    -- (`....c` would be read as `...` and `.c`)
    let rest (e : E) : List String := match e with
      | .range none _ => around "..(" e.lines ")"
      | e => around ".." e.lines ""
    around1 [join p ++ " { "] (between (fs.map field ++ (base.map rest).toList)) " }"
  | .isMatch e ps => around "matches!(" e.lines s!", {anyOf ps})"
  | .unreachable => ["unreachable!()"]
  | .fn ps e => around s!"|{commas (ps.map P.text)}| " e.lines ""
  | .ifE qs a b => glue (around "if " (conditions qs) " ") (match b with
    | none => a.lines
    | some (.mk [] (some e@(.ifE ..))) => glue (around "" a.lines " else ") e.lines
    | some b => glue (around "" a.lines " else ") b.lines)
  | .matchE e arms =>
    let arm : List P × Option E × E → List String := fun (ps, g, e) =>
      glue (glue [anyOf ps] (match g with | some g => around " if " g.inner " => " | none => [" => "])) (around "" e.lines ",")
    around "match " e.asked " {" ++ inner (arms.flatMap arm) ++ ["}"]
  | .block b => b.lines
  | .ret none => ["return"]
  | .ret (some e) => around "return " e.lines ""
  | .cont => ["continue"]
  | .ask e => around "" e.head "?"
/-- Beside an operator, or before a `{`. -/
partial def E.inner (e : E) : List String := if e.closed then e.lines else around "(" e.lines ")"
/-- Before `.f`, `[i]` or `?`: `5.f` is no field of 5. -/
partial def E.head (e : E) : List String := match e with | .int .. => around "(" e.lines ")" | e => e.inner
/-- Before `(`: `x.f()` calls the method `f`, not the field. (A pair's fields are numbers, and no method is.) -/
partial def E.callee (e : E) : List String := match e with
  | .field _ f => if f.all Char.isDigit then e.inner else around "(" e.lines ")"
  | e => e.inner
/-- An operator, and what begins with a word and ends in `}`: rustc would rather have no parentheses around one where nothing else is. An
operator's operands are in parentheses, so that no `{` in it is bare. -/
partial def E.alone : E → Bool | .bin .. | .un .. | .cast .. | .ifE .. | .matchE .. => true | _ => false
/-- After `match`, `if` or `while`. -/
partial def E.asked (e : E) : List String := if e.alone then e.lines else e.inner
/-- After `let p =` where there is a condition: `a && b` would be two conditions. -/
partial def E.given (e : E) : List String := if e.alone && !(e matches .bin ..) then e.lines else e.inner
/-- `let p = e` is in no parentheses. -/
partial def conditions (qs : List Q) : List String :=
  let one : Q → List String
    | .is e => if qs.length == 1 then e.asked else e.inner
    | .isP p e => around s!"let {p.text} = " e.given ""
  match qs with
  | [] => ["true"]
  | q :: qs => qs.foldl (fun ls q => glue (around "" ls " && ") (one q)) (one q)
partial def S.lines : S → List String
  | .letS p t e =>
    let head := s!"let {p.text}{match t with | some t => s!": {t.text}" | none => ""}"
    match e with | some e => around s!"{head} = " e.lines ";" | none => [head ++ ";"]
  -- (`}` right before `else` is an error)
  | .letElse p e b => glue (around s!"let {p.text} = " (if e matches .ifE .. | .matchE .. then e.inner else e.given) " else ") (around "" b.lines ";")
  | .set l e => glue (around "" l.lines " = ") (around "" e.lines ";")
  | .setOp o l e => glue (around "" l.lines s!" {o}= ") (around "" e.lines ";")
  | .run e => match e with
    | .ifE .. | .matchE .. | .block _ => e.lines
    | e => around "" e.lines ";"
  | .whileS qs b => glue (around "while " (conditions qs) " ") b.lines
  | .loop b => glue ["loop "] b.lines
/-- With its braces. -/
partial def B.lines : B → List String
  | .mk [] none => ["{}"]
  | .mk ss last => ["{"] ++ inner (ss.flatMap S.lines ++ ((last.map E.lines).getD [])) ++ ["}"]
/-- The last line of one and the first of the other are one. -/
partial def glue (a b : List String) : List String := match a.reverse, b with
  | l :: r, m :: b => r.reverse ++ (l ++ m) :: b
  | [], b => b
  | _, [] => a
partial def around1 (head ls : List String) (after : String) : List String := around "" (glue head ls) after
partial def between (xs : List (List String)) : List String := match xs with
  | [] => [""]
  | x :: xs => xs.foldl (fun a b => glue (around "" a ", ") b) x
end

def docs (ls : List String) : List String := ls.map fun l => if l.isEmpty then "///" else s!"/// {l}"
def attr (name : String) (xs : List String) : List String := if xs.isEmpty then [] else [s!"#[{name}({commas xs})]"]
def genericsText (ps : List Param) : String :=
  let one (p : Param) : String := p.name ++ if p.bounds.isEmpty then "" else ": " ++ " + ".intercalate (p.bounds.map Ty.text)
  if ps.isEmpty then "" else s!"<{commas (ps.map one)}>"
def Self.text : Self → List String
  | .no => [] | .own => ["self"] | .ownMut => ["mut self"] | .ref => ["&self"] | .refMut => ["&mut self"]

def Fn.lines (f : Fn) : List String :=
  let head := s!"{if f.pub then "pub " else ""}{if f.const then "const " else ""}fn {f.name}{genericsText f.generics}"
  let ps := f.self.text ++ f.params.map fun (p, t) => s!"{p.text}: {t.text}"
  docs f.doc ++ attr "allow" f.allow ++ glue [s!"{head}({commas ps}){match f.ret with | some t => s!" -> {t.text}" | none => ""} "] f.body.lines

/-- The fields of a structure or a variant, as lines, and whether a structure ends in `;` after them. -/
def Fields.lines (pubs : Bool) : Fields → List String × Bool
  | .none => ([""], true)
  | .tuple ts => ([s!"({commas (ts.map Ty.text)})"], true)
  | .named [] => ([" {}"], false)
  | .named fs => ([" {"] ++ inner (fs.flatMap fun f => docs f.doc ++ [s!"{if pubs && f.pub then "pub " else ""}{f.name}: {f.type.text},"]) ++ ["}"], false)

def Item.lines : Item → List String
  | .comment ls => ls.map fun l => if l.isEmpty then "//" else s!"// {l}"
  | .use pub p ns => match ns with
    | [] => [s!"{if pub then "pub " else ""}use {join p};"]
    | ns => [s!"{if pub then "pub " else ""}use {join p}::\{{commas ns}};"]
  | .struct doc derive allow pub n gs fs =>
    let (ls, semi) := fs.lines true
    docs doc ++ attr "derive" derive ++ attr "allow" allow ++ around s!"{if pub then "pub " else ""}struct {n}{genericsText gs}" ls (if semi then ";" else "")
  | .enum doc derive allow pub n gs cs =>
    docs doc ++ attr "derive" derive ++ attr "allow" allow ++ [s!"{if pub then "pub " else ""}enum {n}{genericsText gs} \{"] ++
      inner (cs.flatMap fun (d, c, fs) => docs d ++ around c (fs.lines false).1 ",") ++ ["}"]
  | .fn f => f.lines
  | .impl doc allow gs tr t types consts fns =>
    let head := s!"impl{genericsText gs} {match tr with | some tr => s!"{tr.text} for " | none => ""}{t.text} \{"
    let parts := (if types.isEmpty then [] else [types.map fun (x, t) => s!"type {x} = {t.text};"]) ++
      (if consts.isEmpty then [] else [consts.flatMap fun (x, t, e) => around s!"pub const {x}: {t.text} = " e.lines ";"]) ++ fns.map Fn.lines
    if parts.isEmpty then docs doc ++ attr "allow" allow ++ [head ++ "}"]
    else docs doc ++ attr "allow" allow ++ [head] ++ inner ([""].intercalate parts) ++ ["}"]

/-- A file: the lines before its items, and the items with a line between two, but for what is used. -/
def file (top : List String) (items : List Item) : String :=
  let uses := items.filterMap fun | i@(.use ..) => some i | _ => none
  let rest := items.filter fun | .use .. => false | _ => true
  "\n".intercalate (top ++ uses.flatMap Item.lines ++ (if uses.isEmpty then [] else [""]) ++ [""].intercalate (rest.map Item.lines) ++ [""])

end Leanto.Backend.Rust.Ast
