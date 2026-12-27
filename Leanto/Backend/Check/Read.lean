import Leanto.Core.Core
/-!
# Reading generated code

The syntax that function bodies are written in, for the languages that read alike (all but Rust, which has a tree of its own): one tree, words, and expressions grouped as a language's table of operators says. Each language's
`*Read.lean` adds its own forms. A reader accepts only what it knows; anything else is an error, and never a guess.
-/
namespace Leanto.Backend.Check.Read
open Leanto.Core

inductive X where
  | id (x : String)
  /-- `suffix`: what is written after the digits -/
  | int (n : Nat) (suffix : String := "")
  | chr (n : Nat)
  | str (s : String)
  /-- `:name`; of TypeScript, `true`, `false` or `null` -/
  | sym (s : String)
  /-- `!` `-` `*` `&` -/
  | un (o : String) (e : X)
  /-- with the operators of C: `&&`, `||`, `==`, … -/
  | bin (o : String) (a b : X)
  | cond (q a b : X)
  | call (f : X) (es : List X)
  | mem (e : X) (f : String)
  | idx (e i : X) | slice (e i j : X)
  | tup (es : List X)
  /-- `[a, b]` -/
  | arr (es : List X)
  /-- every part of `e` -/
  | dots (e : X)
  /-- `f: e`, among arguments -/
  | kw (f : String) (e : X)
  | new (cls : String) (es : List X)
  /-- `T{f: e}` -/
  | obj (cls : String) (fs : List (String × X))
  /-- `y`: a name for `e` where it is one of these -/
  | isA (e : X) (cls : List String) (y : Option String)
  | cast (ty : String) (e : X)
  | isNull (e : X)
  /-- a class, as a value -/
  | cls (c : String)
  deriving BEq, Repr, Inhabited
inductive S where
  | decl (x ty : String) (e : Option X)
  | set (x : String) (e : X)
  /-- `x.f = e` -/
  | setF (x f : String) (e : X)
  | ret (e : X)
  | cont
  | block (b : List S)
  | ifS (q : X) (a b : List S)
  /-- Cases, each with its labels and a name for the value; a default, unless the cases are all there are. -/
  | switch (e : X) (cs : List (List X × Option String × List S)) (d : Option (List S))
  | loop (b : List S)
  /-- a value that nothing keeps -/
  | run (e : X)
  -- (only in TypeScript:)
  | brk
  | whileS (q : X) (b : List S)
  /-- `x[i] = e` -/
  | setAt (x : String) (i e : X)
  deriving Repr, Inhabited
structure Fun where
  name : String
  params : List (String × String)
  body : List S
  deriving Inhabited
/-- The parameters' names. -/
def Fun.args (f : Fun) : List String := f.params.map (·.1)

/-- `f` of every part of an expression, the inner ones first. -/
partial def mapX (f : X → X) (e : X) : X :=
  let m := mapX f
  f <| match e with
  | .un o e => .un o (m e) | .bin o a b => .bin o (m a) (m b) | .cond q a b => .cond (m q) (m a) (m b)
  | .call f es => .call (m f) (es.map m) | .mem e f => .mem (m e) f | .idx e i => .idx (m e) (m i) | .slice e i j => .slice (m e) (m i) (m j)
  | .tup es => .tup (es.map m) | .arr es => .arr (es.map m) | .dots e => .dots (m e) | .kw f e => .kw f (m e) | .new c es => .new c (es.map m)
  | .obj c fs => .obj c (fs.map fun (f, e) => (f, m e)) | .isA e cs y => .isA (m e) cs y | .cast t e => .cast t (m e) | .isNull e => .isNull (m e)
  | .id _ | .int .. | .chr _ | .str _ | .sym _ | .cls _ => e
/-- `f` of every expression. -/
partial def mapS (f : X → X) : S → S
  | .decl x t e => .decl x t (e.map f) | .set x e => .set x (f e) | .setF x g e => .setF x g (f e)
  | .ret e => .ret (f e) | .cont => .cont | .brk => .brk | .run e => .run (f e) | .setAt x i e => .setAt x (f i) (f e)
  | .block b => .block (b.map (mapS f)) | .loop b => .loop (b.map (mapS f)) | .whileS q b => .whileS (f q) (b.map (mapS f))
  | .ifS q a b => .ifS (f q) (a.map (mapS f)) (b.map (mapS f))
  | .switch e cs d => .switch (f e) (cs.map fun (ls, y, b) => (ls.map f, y, b.map (mapS f))) (d.map (·.map (mapS f)))
/-- `a.b.c` -/
partial def X.path? : X → Option String
  | .id x => some x | .mem e f => (path? e).map (s!"{·}.{f}") | _ => none

/-! ## Words -/

inductive Word where
  | word (s : String) | int (n : Nat) (suffix : String) | chr (n : Nat) | str (s : String) | sym (s : String) | eof
  deriving BEq, Repr, Inhabited
def Word.show : Word → String
  | .word s | .sym s => if s == "\n" then "the line's end" else s | .int n s => s!"{n}{s}" | .chr n => s!"character {n}" | .str s => s!"{repr s}" | .eof => "the end"
/-- A word, whether there is space before it, whether it is the first of its line, and where it starts there. -/
structure Tok where
  w : Word
  space : Bool := true
  first : Bool := false
  col : Nat := 0
  deriving Inhabited, BEq

structure Lang where
  /-- Longest first, with those that aren't accepted: they are no two others. -/
  syms : List String
  unused : List String := []
  /-- the characters that `\` can stand before, besides `n`, `t`, `\` and `"` -/
  escapes : List Char := []
  /-- `'a'` is a character -/
  chars : Bool := false
  suffixes : List String := []
  /-- `#{` in a string is code -/
  code : Bool := false
  /-- words that go on with a `?`, and `:name` -/
  ruby : Bool := false
  /-- those words -/
  asks : List String := ["nil", "is_a"]
  /-- what a word goes on with -/
  inWord : Char → Bool := fun c => c.isAlphanum || c == '_' || c.toNat > 0x7f
  /-- `/* … */`, on one line -/
  comments : Bool := false

def hex (ds : List Char) : Except String Nat := do
  if ds.isEmpty then throw "a bad escape"
  ds.foldlM (init := 0) fun n c =>
    let c := c.toLower
    if c.isDigit then .ok (n * 16 + (c.toNat - 48)) else if 'a' ≤ c && c ≤ 'f' then .ok (n * 16 + (c.toNat - 87)) else .error "a bad escape"
/-- The numbers of a literal's characters (Java's: UTF-16 units), up to `q`, and what follows. -/
partial def units (L : Lang) (q : Char) (acc : List Nat) : List Char → Except String (List Nat × List Char)
  | '\\' :: 'u' :: '{' :: r => do
    unless L.escapes.contains '{' do throw "the escape \\u{"
    let ds := r.takeWhile (· != '}')
    units L q ((← hex ds) :: acc) (r.drop (ds.length + 1))
  | '\\' :: 'u' :: r => do
    unless L.escapes.contains 'u' && 4 ≤ r.length do throw "the escape \\u"
    units L q ((← hex (r.take 4)) :: acc) (r.drop 4)
  | '\\' :: 'U' :: r => do
    unless L.escapes.contains 'U' && 8 ≤ r.length do throw "the escape \\U"
    units L q ((← hex (r.take 8)) :: acc) (r.drop 8)
  -- (a byte, which is a character only below 128)
  | '\\' :: 'x' :: a :: b :: r => do
    let n ← hex [a, b]
    unless L.escapes.contains 'x' && n < 128 do throw "the escape \\x"
    units L q (n :: acc) r
  | '\\' :: c :: r => do
    let n ← match c with
      | 'n' => pure 10 | 't' => pure 9 | '\\' => pure 92
      | 'r' => if L.escapes.contains 'r' then pure 13 else throw "the escape \\r"
      | 'b' => if L.escapes.contains 'b' then pure 8 else throw "the escape \\b"
      | 'f' => if L.escapes.contains 'f' then pure 12 else throw "the escape \\f"
      | c => if c == q || ((c == '#' || c == '/') && L.escapes.contains c) then pure c.toNat else throw s!"the escape \\{c}"
    units L q (n :: acc) r
  | c :: r =>
    if c == q then .ok (acc.reverse, r)
    else if c.toNat < 32 then .error "a bad character in a literal"
    else if L.code && c == '#' && (r.head?.any fun d => d == '{' || d == '$' || d == '@') then .error "code in a string"
    else units L q (c.toNat :: acc) r
  | [] => .error "a literal without an end"
def text : List Nat → Except String (List Char)
  | [] => .ok []
  | a :: r =>
    if 0xd800 ≤ a && a < 0xdc00 then match r with
      | b :: r => if 0xdc00 ≤ b && b < 0xe000 then return Char.ofNat (0x10000 + (a - 0xd800) * 0x400 + (b - 0xdc00)) :: (← text r) else .error "half a character"
      | [] => .error "half a character"
    else if a.isValidChar then return Char.ofNat a :: (← text r) else .error "no character"

partial def comment : List Char → Except String (List Char)
  | '*' :: '/' :: r => .ok r
  -- (these end lines too, for some languages)
  | '\n' :: _ | '\r' :: _ | '\u2028' :: _ | '\u2029' :: _ => .error "a comment of several lines"
  | _ :: r => comment r
  | [] => .error "a comment without an end"
partial def words (L : Lang) (acc : Array Tok) (space first : Bool) (col : Nat) : List Char → Except String (Array Tok)
  | [] => .ok acc
  | '\n' :: r => words L acc true true 0 r
  | ' ' :: r | '\t' :: r => words L acc true first (col + 1) r
  | c :: r => do
    if L.comments && c == '/' && r.head? == some '*' then return ← words L acc true first (col + 1) (← comment (r.drop 1))
    let all := c :: r
    let put (w : Word) (n : Nat) : Except String (Array Tok) := words L (acc.push ⟨w, space, first, col⟩) false false (col + n) (all.drop n)
    if c == '"' then
      let (us, r') ← units L '"' [] r
      return ← put (.str (String.ofList (← text us))) (all.length - r'.length)
    if c == '\'' then
      unless L.chars do throw "the character '"
      let (us, r') ← units L '\'' [] r
      match ← text us with | [x] => return ← put (.chr x.toNat) (all.length - r'.length) | _ => throw "not one character"
    if c.isDigit then
      let ds := all.takeWhile L.inWord
      let (n, sfx) ← if c == '0' && r.head? == some 'x' then do
          let body := (ds.drop 2).filter (· != '_')
          let last := String.ofList (body.drop (body.length - 1))
          let (body, sfx) := if L.suffixes.contains last then (body.dropLast, last) else (body, "")
          pure (← hex body, sfx)
        else do
          let num := ds.takeWhile fun c => c.isDigit || c == '_'
          if c == '0' && num.length > 1 then throw "a number that starts with 0"
          pure (num.foldl (fun n d => if d == '_' then n else n * 10 + (d.toNat - 48)) 0, String.ofList (ds.drop num.length))
      unless sfx == "" || L.suffixes.contains sfx do throw s!"a number that ends with {sfx}"
      -- (`5.` is a number too, but in Ruby)
      if sfx == "" && (all.drop ds.length).head? == some '.' && (!L.ruby || (all.drop (ds.length + 1)).head?.any Char.isDigit) then throw "a number with a point"
      return ← put (.int n sfx) ds.length
    if L.inWord c then
      let w := all.takeWhile L.inWord
      let s := String.ofList w
      if L.ruby && L.asks.contains s && (all.drop w.length).head? == some '?' then return ← put (.word (s ++ "?")) (w.length + 1)
      -- (in Ruby `if!` is a name)
      if L.ruby && ((all.drop w.length).head?.any fun d => d == '!' || d == '?') then throw s!"a word that goes on: {s}"
      return ← put (.word s) w.length
    if L.ruby && c == ':' && (r.head?.any fun d => d.isAlpha || d == '_') then
      unless space || (acc.back?.any fun t => t.w == .sym "(" || t.w == .sym "[") do throw "a : next to a word"
      let w := r.takeWhile L.inWord
      return ← put (.sym (":" ++ String.ofList w)) (w.length + 1)
    let some s := L.syms.find? (·.toList.isPrefixOf all) | throw s!"the character {c}"
    if L.unused.contains s then throw s!"the operator {s}"
    put (.sym s) s.length

/-! ## Expressions -/

structure Pos where
  toks : Array Tok
  at_ : Nat := 0
  /-- In brackets a line's end says nothing. -/
  deep : Nat := 0
  /-- the word that a line may start with here -/
  free : Nat := 0
  /-- a block is due, which `{` starts -/
  bare : Bool := false
abbrev R := StateT Pos (Except String)
def tok (k : Nat := 0) : R Tok := do let s ← get; return s.toks[s.at_ + k]?.getD ⟨.eof, true, true, 0⟩
/-- The next word; the end of the line, if it is on another one and that matters. -/
def peek (k : Nat := 0) : R Word := do
  let t ← tok k; let s ← get
  return if t.first && s.deep == 0 && s.free != s.at_ + k then .sym "\n" else t.w
def skip1 : R Unit := modify fun s => { s with at_ := s.at_ + 1 }
def isSym (s : String) (k : Nat := 0) : R Bool := do return (← peek k) == .sym s
def isWord (s : String) (k : Nat := 0) : R Bool := do return (← peek k) == .word s
def fail {α} (want : String) : R α := do
  let s ← get
  throw s!"{want}, not {(← peek).show} (near: {" ".intercalate (((s.toks.toList.drop (s.at_ - 4)).take 9).map (·.w.show))})"
def eat (s : String) : R Unit := do if ← isSym s then skip1 else fail s!"expected {s}"
def eatWord (s : String) : R Unit := do if ← isWord s then skip1 else fail s!"expected {s}"
/-- A new line has to start here. -/
def line : R Unit := do
  unless (← tok).first do fail "expected a new line"
  modify fun s => { s with free := s.at_ }
def inside {α} (p : R α) : R α := do
  modify fun s => { s with deep := s.deep + 1 }
  let a ← p
  modify fun s => { s with deep := s.deep - 1 }
  return a
partial def between {α} (p : R α) (close : String) (acc : List α := []) : R (List α) := do
  if ← isSym close then return acc.reverse
  let x ← p
  if ← isSym "," then skip1; between p close (x :: acc)
  else if ← isSym close then return (x :: acc).reverse
  else fail s!"expected {close}"
/-- `open a, b close`; the first bracket is next. -/
def parts {α} (p : R α) (close : String) : R (List α) := do
  let l ← inside (do skip1; between p close)
  -- (the last bracket may start a line)
  modify fun s => { s with free := if ((s.toks[s.at_]?.map (·.first)).getD true) then s.at_ else s.free }
  eat close
  return l

/-- How a language groups what it writes; `X`'s reader is given to the parts that need it. -/
structure Grammar where
  keywords : List String
  /-- An operator's name in the tree, and how tightly it binds; those of the levels in `once` can't follow each other. -/
  level : Word → Option (String × Nat)
  once : List Nat
  /-- words that `more` reads as operators of those levels -/
  onceToo : Word → Bool := fun _ => false
  /-- what comes before a value, and how tightly what follows it binds -/
  prefixes : Word → Option (String × Nat)
  /-- other forms that go on from a value; the number: how tightly what is due binds -/
  more : (Nat → R X) → Nat → X → R (Option X) := fun _ _ _ => return none
  primary : (Nat → R X) → R X
  /-- after `.`, `(`, `[`, … -/
  suffix : (Nat → R X) → X → R (Option X)
  choice : (Nat → R X) → X → R X := fun _ x => return x

mutual
partial def expr (G : Grammar) (p : Nat := 0) : R X := do
  let a ← rest G p (← unary G p)
  if p == 0 then G.choice (expr G ·) a else return a
partial def rest (G : Grammar) (p : Nat) (a : X) : R X := do
  if let some a ← G.more (expr G ·) p a then return ← rest G p a
  let some (o, q) := G.level (← peek) | return a
  if q < p then return a
  skip1
  let b ← expr G (q + 1)
  if G.once.contains q then
    if let some (_, q') := G.level (← peek) then if q' == q then fail "expected no other comparison"
    if G.onceToo (← peek) then fail "expected no other comparison"
  rest G p (.bin o a b)
partial def unary (G : Grammar) (p : Nat) : R X := do
  match G.prefixes (← peek) with
  | some (o, q) =>
    -- (Python's `not` is no part of what binds tighter)
    if q < p then fail "expected a value"
    skip1; return .un o (← expr G q)
  | none => suffixes G (← G.primary (expr G ·))
partial def suffixes (G : Grammar) (a : X) : R X := do
  match ← G.suffix (expr G ·) a with | some a => suffixes G a | none => return a
end
def ident (G : Grammar) : R String := do
  match ← peek with
  | .word x => if G.keywords.contains x then fail "expected a name" else skip1; return x
  | _ => fail "expected a name"
def anyName : R String := do match ← peek with | .word x => skip1; return x | _ => fail "expected a name"
/-- `a.b.c` -/
partial def dotted (G : Grammar) : R String := do
  let x ← ident G
  if ← isSym "." then skip1; return x ++ "." ++ (← dotted G) else return x

/-- The text of a type, without spaces, up to one of `stops`. (What is compared is without it, but in Rust.) -/
partial def typeText (stops : List String) (depth : Nat := 0) (acc : String := "") : R String := do
  let t ← peek
  match t with
  | .word w => if depth == 0 && stops.contains w then return acc else skip1; typeText stops depth (acc ++ w)
  | .str s => skip1; typeText stops depth (acc ++ s.quote)
  | .sym s =>
    if depth == 0 && stops.contains s then return acc
    if s == "\n" then fail "expected the end of a type"
    skip1
    let d := if ["(", "[", "{", "<"].contains s then depth + 1 else if [")", "]", "}", ">"].contains s then depth - 1
      else if s == ">>" then depth - 2 else if s == ">>>" then depth - 3 else depth
    typeText stops d (acc ++ s)
  | _ => fail "expected a type"

def run {α} (L : Lang) (p : R α) (text : String) : Except String α := do
  let toks ← words L #[] true true 0 text.toList
  p.run' { toks }

end Leanto.Backend.Check.Read
