import Lean
import Leanto.Backend.Rust.RustAst
/-!
# Reading generated Rust

The Rust that function bodies are written in (RustPrint.lean), as a tree. `readFn` accepts only the syntax it knows, grouped
as rustc groups it; anything else is an error, and never a guess.
-/
namespace Leanto.Backend.Rust.Read

inductive Pat where
  | wild
  /-- `K`, `T::K`, `None` -/
  | path (p : List String)
  /-- `T::K { f: x, .. }`: fields and the names they get; `more`: with `..` -/
  | struct (p : List String) (fs : List (String × String)) (more : Bool)
  /-- `Some(x)`; `_` is no name -/
  | tuple (p : List String) (x : Option String)
  deriving BEq, Repr, Inhabited

/-- What makes a shared pointer to a value. It is read as an operator, as `&` is. -/
abbrev arcNew : String := "std::sync::Arc::new"

mutual
inductive RE where
  | path (p : List String)
  | int (n : Nat) (suffix : Option Nat)
  | chr (n : Nat)
  | str (s : String)
  /-- `&` `*` `!` `-`, and `arcNew` -/
  | un (o : String) (e : RE)
  | bin (o : String) (a b : RE)
  | cast (e : RE) (ty : String)
  | call (f : RE) (es : List RE)
  | method (e : RE) (m : String) (es : List RE)
  | field (e : RE) (f : String)
  | index (e i : RE)
  | tuple (es : List RE)
  | struct (p : List String) (fs : List (String × RE)) (base : Option RE)
  | isMatch (e : RE) (ps : List Pat)
  | unreachable
  | ifE (q : RE) (a : B) (b : Option B)
  | ifLet (p : Pat) (e : RE) (a : B) (b : Option B)
  | matchE (e : RE) (arms : List (List Pat × RE))
  | block (b : B)
  | ret (e : RE)
  | cont
inductive St where
  /-- `let x: T = e;` -/
  | letS (x : String) (ty : Option Ast.Ty) (e : Option RE)
  | letElse (p : Pat) (e : RE) (b : B)
  | assign (x : String) (e : RE)
  | run (e : RE)
/-- Statements, and the value they end with. -/
inductive B where
  | mk (ss : List St) (last : Option RE)
end
instance : Inhabited RE := ⟨.cont⟩
instance : Inhabited B := ⟨.mk [] none⟩
instance : Inhabited St := ⟨.run .cont⟩

structure Fn where
  name : String
  params : List String
  loop : Bool
  body : B
  deriving Inhabited

/-! ## Words -/

inductive Tok where
  | word (s : String) | int (n : Nat) (suffix : Option Nat) | chr (n : Nat) | str (s : String) | sym (s : String) | eof
  deriving BEq, Repr, Inhabited
def Tok.show : Tok → String
  | .word s | .sym s => s | .int n _ => toString n | .chr n => s!"character {n}" | .str s => s!"{repr s}" | .eof => "the end"

/-- Longest first; those in `unused` are here so that they aren't read as two others. -/
def syms : List String :=
  ["<<=", ">>=", "...", "..=", "=>", "->", "::", "==", "!=", "<=", ">=", "&&", "||", ">>", "<<", "..", "+=", "-=", "*=", "/=", "%=", "^=", "&=", "|=",
   "{", "}", "(", ")", "[", "]", ";", ",", "<", ">", "+", "-", "*", "/", "%", "^", "&", "|", "!", "=", ":", "."]
def unused : List String := ["<<=", ">>=", "...", "..=", "<<", "+=", "-=", "*=", "/=", "%=", "^=", "&=", "|="]

def inWord (c : Char) : Bool := c.isAlphanum || c == '_' || c.toNat > 0x7f
/-- One character of a literal that `q` ends, and what follows. -/
def oneChar (q : Char) : List Char → Except String (Char × List Char)
  | '\\' :: 'u' :: '{' :: r => do
    let ds := r.takeWhile (· != '}')
    if ds.isEmpty || ds.length > 6 then throw "a bad \\u escape"
    let n ← ds.foldlM (init := 0) fun n c =>
      if c.isDigit then .ok (n * 16 + (c.toNat - 48)) else if 'a' ≤ c && c ≤ 'f' then .ok (n * 16 + (c.toNat - 87)) else throw "a bad \\u escape"
    if h : n.isValidChar then return (⟨n.toUInt32, by simp [UInt32.isValidChar, Nat.toUInt32]; rcases h with h | h <;> (unfold Nat.isValidChar; omega)⟩, r.drop (ds.length + 1))
    throw "no character"
  | '\\' :: c :: r => match c with
    | 'n' => .ok ('\n', r) | 'r' => .ok ('\r', r) | 't' => .ok ('\t', r) | '\\' => .ok ('\\', r)
    | c => if c == q then .ok (q, r) else .error s!"the escape \\{c}"
  | c :: r => if c == q || c.toNat < 32 then .error "a bad character in a literal" else .ok (c, r)
  | [] => .error "a literal without an end"
partial def string (acc : List Char) : List Char → Except String (String × List Char)
  | '"' :: r => .ok (String.ofList acc.reverse, r)
  | cs => do let (c, r) ← oneChar '"' cs; string (c :: acc) r

partial def words (acc : Array Tok) : List Char → Except String (Array Tok)
  | [] => .ok acc
  | '\n' :: r | ' ' :: r => words acc r
  | '/' :: '/' :: _ | '/' :: '*' :: _ => .error "a comment"
  | '"' :: r => do let (s, r) ← string [] r; words (acc.push (.str s)) r
  | '\'' :: r => do
    match ← oneChar '\'' r with
    | (c, '\'' :: r) => words (acc.push (.chr c.toNat)) r
    | _ => throw "a character without an end"
  | c :: r => do
    if c.isDigit then
      let ds := (c :: r).takeWhile Char.isDigit
      let rest := (c :: r).drop ds.length
      let n := ds.foldl (fun n d => n * 10 + (d.toNat - 48)) 0
      let sfx := rest.takeWhile inWord
      let suffix ← match String.ofList sfx with
        | "" => pure none | "u8" => pure (some 8) | "u16" => pure (some 16) | "u32" => pure (some 32) | "u64" => pure (some 64)
        | s => throw s!"a number that ends with {s}"
      return ← words (acc.push (.int n suffix)) (rest.drop sfx.length)
    if inWord c then
      let w := (c :: r).takeWhile inWord
      return ← words (acc.push (.word (String.ofList w))) ((c :: r).drop w.length)
    let some s := syms.find? (·.toList.isPrefixOf (c :: r)) | throw s!"the character {c}"
    if unused.contains s then throw s!"the operator {s}"
    words (acc.push (.sym s)) ((c :: r).drop s.length)

/-! ## Expressions -/

structure Pos where
  toks : Array Tok
  at_ : Nat := 0
abbrev R := StateT Pos (Except String)
def peek (k : Nat := 0) : R Tok := do let s ← get; return s.toks[s.at_ + k]?.getD .eof
def next : R Tok := do let t ← peek; modify fun s => { s with at_ := s.at_ + 1 }; return t
def skip1 : R Unit := discard next
def isSym (s : String) (k : Nat := 0) : R Bool := do return (← peek k) == .sym s
def isWord (s : String) (k : Nat := 0) : R Bool := do return (← peek k) == .word s
def fail {α} (want : String) : R α := do
  let s ← get
  throw s!"{want}, not {(← peek).show} (near: {" ".intercalate (((s.toks.toList.drop (s.at_ - 4)).take 9).map Tok.show)})"
def eat (s : String) : R Unit := do if ← isSym s then skip1 else fail s!"expected {s}"
def eatWord (s : String) : R Unit := do if ← isWord s then skip1 else fail s!"expected {s}"

def keywords : List String :=
  ["as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern", "false", "fn", "for", "gen", "if", "impl", "in", "let",
   "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "static", "struct", "super", "trait", "true", "type", "unsafe", "use", "where", "while",
   "abstract", "become", "box", "do", "final", "macro", "override", "priv", "try", "typeof", "unsized", "virtual", "yield", "Self"]
def ident : R String := do
  match ← peek with
  | .word x => if keywords.contains x then fail "expected a name" else skip1; return x
  | _ => fail "expected a name"
partial def segments : R (List String) := do
  let x ← ident
  -- (`_` is a pattern, and no name of anything)
  if x == "_" then fail "expected a name"
  if ← isSym "::" then skip1; return x :: (← segments)
  return [x]
/-- A path; one from the crate's root starts with `crate`. -/
def path : R (List String) := do
  if ← isWord "crate" then skip1; eat "::"; return "crate" :: (← segments)
  segments

partial def between {α} (p : R α) (close : String) (acc : List α := []) : R (List α) := do
  if ← isSym close then skip1; return acc.reverse
  let x ← p
  if ← isSym "," then skip1; between p close (x :: acc)
  else eat close; return (x :: acc).reverse

/-- A type's words, up to what can't be in one: only where it ends matters, and whether it is a number's. -/
partial def type (depth : Nat := 0) (acc : List String := []) : R (List String) := do
  let t ← peek
  let go (d : Nat) : R (List String) := do skip1; type d (t.show :: acc)
  match t with
  | .word _ => go depth
  | .sym s =>
    if ["<", "(", "["].contains s then go (depth + 1)
    else if [">", ")", "]"].contains s then if depth == 0 then return acc.reverse else go (depth - 1)
    else if s == ">>" then if depth < 2 then fail "a type" else go (depth - 2)
    else if ["::", "&", "->"].contains s || (s == "," && depth > 0) then go depth
    else if depth == 0 then return acc.reverse else fail "expected a type"
  | _ => fail "expected a type"

def level : String → Option Nat
  | "||" => some 1 | "&&" => some 2 | "==" | "!=" | "<" | "<=" | ">" | ">=" => some 3 | "|" => some 4 | "^" => some 5 | "&" => some 6
  | ">>" => some 7 | "+" | "-" => some 8 | "*" | "/" | "%" => some 9 | _ => none

partial def pat : R Pat := do
  if ← isWord "_" then skip1; return .wild
  let p ← path
  if ← isSym "(" then
    skip1
    let x ← ident
    eat ")"
    return .tuple p (if x == "_" then none else some x)
  if ← isSym "{" then
    skip1
    let fs ← between (do
      if ← isSym ".." then
        skip1
        unless ← isSym "}" do fail "expected }"
        return none
      let f ← ident
      if ← isSym ":" then skip1; return some (f, ← ident)
      return some (f, f)) "}"
    return .struct p (fs.filterMap id) (fs.any (·.isNone))
  return .path p
partial def pats : R (List Pat) := do
  let p ← pat
  if ← isSym "|" then skip1; return p :: (← pats)
  return [p]

def called : RE → List RE → RE
  | .path ["std", "sync", "Arc", "new"], [a] => .un arcNew a
  | f, es => .call f es

def blockLike : RE → Bool | .ifE .. | .ifLet .. | .matchE .. | .block _ => true | _ => false

mutual
/-- `bare`: where `T { .. }` can't be a value, as what follows is a block. -/
partial def expr (bare : Bool := false) (p : Nat := 1) : R RE := do rest bare p (← castE bare)
partial def rest (bare : Bool) (p : Nat) (a : RE) : R RE := do
  let .sym o ← peek | return a
  let some q := level o | return a
  if q < p then return a
  skip1
  let b ← expr bare (q + 1)
  -- one comparison can't follow another
  if q == 3 then
    if let .sym o ← peek then if level o == some 3 then fail "expected no other comparison"
  rest bare p (.bin o a b)
partial def castE (bare : Bool) : R RE := do
  let rec go (e : RE) : R RE := do
    if ← isWord "as" then
      skip1
      let t ← ident
      if ← isSym "<" then fail "expected no < after a type"
      go (.cast e t)
    else return e
  go (← unary bare)
partial def unary (bare : Bool) : R RE := do
  match ← peek with
  | .sym o => if ["&", "*", "!", "-"].contains o then skip1; return .un o (← unary bare) else suffixes bare (← primary bare)
  | _ => suffixes bare (← primary bare)
partial def suffixes (bare : Bool) (e : RE) : R RE := do
  match ← peek with
  | .sym "." =>
    skip1
    match ← next with
    | .int n none => suffixes bare (.field e (toString n))
    | .word f =>
      if keywords.contains f then fail "expected a field"
      if ← isSym "(" then skip1; suffixes bare (.method e f (← between expr ")"))
      else suffixes bare (.field e f)
    | _ => fail "expected a field"
  | .sym "(" => skip1; suffixes bare (called e (← between expr ")"))
  | .sym "[" => skip1; let i ← expr; eat "]"; suffixes bare (.index e i)
  | _ => return e
partial def primary (bare : Bool) : R RE := do
  match ← peek with
  | .int n s => skip1; return .int n s
  | .chr n => skip1; return .chr n
  | .str s => skip1; return .str s
  | .word "true" => skip1; return .path ["true"]
  | .word "false" => skip1; return .path ["false"]
  | .word "if" => ifE
  | .word "match" =>
    skip1
    let e ← expr true
    eat "{"
    return .matchE e (← arms)
  | .word "return" =>
    skip1
    return .ret (← expr bare)
  | .word "continue" => skip1; return .cont
  | .sym "{" => return .block (← block)
  | .sym "(" =>
    skip1
    let e ← expr
    if ← isSym ")" then skip1; return e
    eat ","
    return .tuple (e :: (← between expr ")"))
  | .word _ =>
    let p ← path
    if ← isSym "!" then
      skip1; eat "("
      if p == ["unreachable"] then eat ")"; return .unreachable
      if p != ["matches"] then fail "expected matches!"
      let e ← expr
      eat ","
      let ps ← pats
      eat ")"
      return .isMatch e ps
    if !bare && (← isSym "{") then
      skip1
      let fs ← between (do
        if ← isSym ".." then
          skip1
          let e ← expr
          unless ← isSym "}" do fail "expected }"
          return ("", e)
        let f ← ident
        if ← isSym ":" then skip1; return (f, ← expr)
        return (f, .path [f])) "}"
      return .struct p (fs.filter (·.1 != "")) ((fs.find? (·.1 == "")).map (·.2))
    return .path p
  | _ => fail "expected an expression"
partial def ifE : R RE := do
  eatWord "if"
  let elseB : R (Option B) := do
    unless ← isWord "else" do return none
    skip1
    if ← isWord "if" then return some (.mk [] (some (← ifE)))
    return some (← block)
  if ← isWord "let" then
    skip1
    let p ← pat
    eat "="
    let e ← expr true 3
    let a ← block
    return .ifLet p e a (← elseB)
  let q ← expr true
  let a ← block
  return .ifE q a (← elseB)
partial def arms : R (List (List Pat × RE)) := do
  if ← isSym "}" then skip1; return []
  let ps ← pats
  eat "=>"
  -- what ends with a block needs no comma, and nothing can follow it
  let e ← if (← isSym "{") || (← isWord "if") || (← isWord "match") then primary false else expr
  if ← isSym "," then skip1 else unless blockLike e || (← isSym "}") do fail "expected ,"
  return (ps, e) :: (← arms)
partial def block : R B := do eat "{"; stmts []
partial def stmts (acc : List St) : R B := do
  if ← isSym "}" then skip1; return .mk acc.reverse none
  if ← isWord "let" then
    skip1
    if ← isWord "mut" then skip1
    let p ← pat
    match p with
    | .path [x] =>
      -- (of a type of several words it only matters that there is one)
      let ty ← if ← isSym ":" then (do skip1; return some (.path (← type))) else pure none
      let e ← if ← isSym "=" then (do skip1; return some (← expr)) else pure none
      eat ";"
      return ← stmts (.letS x ty e :: acc)
    | p =>
      eat "="
      let e ← expr
      eatWord "else"
      let b ← block
      eat ";"
      return ← stmts (.letElse p e b :: acc)
  if (← isSym "{") || (← isWord "if") || (← isWord "match") then
    -- a statement that starts with a block ends with it, and what follows is another, unless it is a method
    let e ← primary false
    if ← isSym "}" then skip1; return .mk acc.reverse (some e)
    if ← isSym ";" then skip1
    else if ← isSym "." then fail "expected a statement"
    return ← stmts (.run e :: acc)
  let e ← expr
  if ← isSym "}" then skip1; return .mk acc.reverse (some e)
  if ← isSym "=" then
    skip1
    let .path [x] := e | fail "expected a variable before ="
    let e ← expr
    eat ";"
    return ← stmts (.assign x e :: acc)
  eat ";"
  stmts (.run e :: acc)
end

def fn : R Fn := do
  if ← isWord "pub" then skip1
  eatWord "fn"
  let name ← ident
  eat "("
  let params ← between (do
    if ← isWord "mut" then skip1
    let x ← ident
    eat ":"; discard type; return x) ")"
  eat "->"; discard type
  let b ← if (← isSym "{") && (← isWord "loop" 1) then do
      skip1; skip1
      let b ← block
      eat "}"
      pure (true, b)
    else pure (false, ← block)
  unless (← peek) == .eof do fail "expected the end"
  return ⟨name, params, b.1, b.2⟩
def readToks (toks : Array Tok) : Except String Fn := fn.run' { toks }
def readFn (text : String) : Except String Fn := do readToks (← words #[] text.toList)

end Leanto.Backend.Rust.Read
