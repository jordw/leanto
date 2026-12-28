import Std.Data.HashMap
/-!
# A file's names, pointed at another file's

What a model's file says of another model's functions and types is written by their plain names first, and then each is replaced by
the way to it. The Rust reader does the same to the lines that it expects (RustText.lean), so both are this one function.
-/
namespace Leanto.Backend

/-- The characters of an identifier. -/
def identChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- `cs` up to and including the end of the string, character or template
literal that `close` ends (`cs` starts just after its opening quote), with
backslash escapes; the rest after it. -/
partial def skipQuoted (close : Char) (escapes : Bool) : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '\\' :: c :: rest, acc => if escapes then skipQuoted close escapes rest (c :: '\\' :: acc)
      else if '\\' == close then (('\\' :: acc).reverse, c :: rest)
      else skipQuoted close escapes (c :: rest) ('\\' :: acc)
  | c :: rest, acc => if c == close then ((c :: acc).reverse, rest) else skipQuoted close escapes rest (c :: acc)

/-- `cs` up to the end of the line (not included), and the rest. -/
def skipLine (cs : List Char) : List Char × List Char :=
  (cs.takeWhile (· != '\n'), cs.dropWhile (· != '\n'))

/-- `cs` through the closing `*/`, and the rest (`cs` starts after `/*`). -/
partial def skipBlock : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '*' :: '/' :: rest, acc => (('/' :: '*' :: acc).reverse, rest)
  | c :: rest, acc => skipBlock rest (c :: acc)

/-- Types of a language's own whose names a function can have too: before a `(` they are the function. -/
def ownTypes : List String := ["number", "string", "boolean", "bigint", "symbol", "object", "any", "unknown", "never",
  "int", "str", "bool", "tuple", "char", "u8", "u16", "u32", "u64", "i64", "usize", "byte", "rune", "uint8", "uint16", "uint32", "uint64"]

/-- Rewrite the identifiers of generated `code` text that `reps` names (an
identifier token equal to a key, not right after `.` or `:`, so neither a
member nor a path segment), in one pass. `own` is what this file can write before a name of its own
(`Api.`, `::A::Api::`): with that before it a key is no member, and both are replaced; alone, those of
`hide` are left as they are. Strings, character and template
literals and comments are copied unchanged: a Lean string that spells a
dependency's name is data, and must reach the output as Lean has it. -/
partial def rewriteIdents (code : String) (reps : Std.HashMap String String) (own : List Char) (hide : List String) :
    List Char → Option Char → List Char → List Char
  | [], _, acc => acc.reverse
  | cs@(c :: rest), prev, acc =>
    let slashComments := ["ts", "go", "rs", "java"].contains code
    let hashComments := ["py", "rb"].contains code
    let emit (lit rest' : List Char) : List Char :=
      rewriteIdents code reps own hide rest' (lit.getLast?.orElse fun _ => prev) (lit.reverse ++ acc)
    match cs with
    | '/' :: '/' :: _ => if slashComments then let (l, r) := skipLine cs; emit l r else rewriteIdents code reps own hide rest (some c) (c :: acc)
    | '/' :: '*' :: more => if slashComments then let (l, r) := skipBlock more ['*', '/']; emit l r else rewriteIdents code reps own hide rest (some c) (c :: acc)
    | '#' :: _ => if hashComments then let (l, r) := skipLine cs; emit l r else rewriteIdents code reps own hide rest (some c) (c :: acc)
    | '"' :: '"' :: '"' :: more =>
      if code == "py" then
        -- a triple-quoted string (a docstring): through the next `"""`
        let rec go : List Char → List Char → List Char × List Char
          | [], a => (a.reverse, [])
          | '"' :: '"' :: '"' :: r, a => (('"' :: '"' :: '"' :: a).reverse, r)
          | x :: r, a => go r (x :: a)
        let (l, r) := go more ['"', '"', '"']; emit l r
      else let (l, r) := skipQuoted '"' true rest ['"']; emit l r
    | '"' :: _ => let (l, r) := skipQuoted '"' true rest ['"']; emit l r
    | '`' :: _ =>
      if code == "ts" || code == "go" then let (l, r) := skipQuoted '`' (code == "ts") rest ['`']; emit l r
      else rewriteIdents code reps own hide rest (some c) (c :: acc)
    | '\'' :: _ =>
      -- py/rb/ts strings; a Rust, Java or Go character literal (`'a'`,
      -- `'\n'`); otherwise (a Rust lifetime) the quote alone
      let isLit := ["py", "rb", "ts"].contains code || (match rest with
        | '\\' :: _ => true
        | _ :: '\'' :: _ => true
        | _ => false)
      if isLit then let (l, r) := skipQuoted '\'' true rest ['\'']; emit l r
      else rewriteIdents code reps own hide rest (some c) (c :: acc)
    | _ =>
      if identChar c && !(prev.map identChar).getD false then
        let w := cs.takeWhile identChar
        let after := cs.drop w.length
        let word := String.ofList w
        let before := own.reverse
        let whole := !own.isEmpty && before.isPrefixOf acc &&
          !((acc.drop own.length).head?.any fun c => identChar c || c == '.' || c == ':')
        -- (`Item: x` in Go and TypeScript names a field; after `case` it is a type)
        let field := ["go", "ts"].contains code && after.head? == some ':' && after[1]? != some '=' && reps.contains word &&
          !((String.ofList (acc.takeWhile (· != '\n')).reverse).trimAsciiStart.toString.startsWith "case ")
        let member := field || !whole && (prev == some '.' || prev == some ':')
        let acc := if whole && reps.contains word then acc.drop own.length else acc
        match (if member || c.isDigit || (after.head? != some '(' && ownTypes.contains word) || (!whole && hide.contains word) then none else reps[word]?) with
        | some r => rewriteIdents code reps own hide after (r.toList.getLast?) (r.toList.reverse ++ acc)
        | none => rewriteIdents code reps own hide after (w.getLast?) (w.reverse ++ acc)
      else rewriteIdents code reps own hide rest (some c) (c :: acc)

/-- `lines` in parts, each with the constructors that are declared in it: a part is a type that has its constructors inside of it, in
Ruby a `module`, in Java a sealed interface, or what is between two of them (which has none). -/
partial def blocks (code : String) (lines : List String) : List (List String × List String) :=
  let pad (l : String) : String := (l.takeWhile (· == ' ')).toString
  let word (s : String) : String := (s.takeWhile identChar).toString
  let rec go (before : List String) : List String → List (List String × List String)
    | [] => [(before.reverse, [])]
    | l :: ls =>
      let p := pad l
      let line := (l.drop p.length).toString
      let (starts, close, item) := if code == "rb" then ("module ", "end", "class ") else ("public sealed interface ", "}", "record ")
      if line.startsWith starts then
        let inside := ls.takeWhile (· != p ++ close)
        let names := inside.filterMap fun l => if l.startsWith (p ++ "  " ++ item) then some (word (l.drop (p.length + 2 + item.length)).toString) else none
        -- (a module that the file's own are in has other modules in it, or `Rt`, first)
        if code == "rb" && !(inside.headD "").startsWith (p ++ "  class ") then go (l :: before) ls else
        (before.reverse, []) :: (l :: inside, names) :: go [] (ls.drop inside.length)
      else go (l :: before) ls
  go [] lines

/-- Apply (identifier, replacement) pairs to generated `code` text, tokens
only (`rewriteIdents`, which says what `own` is). In Ruby and Java a constructor's name is the constructor's inside of its type
(`blocks`): a type of that name is written after `own` there. In Rust, an `enum` declares a constructor at the start of each
of its lines, and in Go a `struct` a field: only what is after that is rewritten. -/
def applyReplaces (code text : String) (reps : List (String × String)) (own : String := "") : String :=
  if reps.isEmpty then text else
  let m := Std.HashMap.ofList reps
  let on (s : List Char) (hide : List String := []) : List Char := rewriteIdents code m own.toList hide s none []
  if code == "rb" || code == "java" then
    "\n".intercalate ((blocks code (text.splitOn "\n")).filterMap fun (ls, names) =>
      if ls.isEmpty then none else some (String.ofList (on ("\n".intercalate ls).toList names)))
  else
  if code != "rs" && code != "go" then String.ofList (on text.toList) else
  -- `rest`: the lines before the next `enum` or `struct`, last first
  let flush (rest : List String) : List String := if rest.isEmpty then [] else [String.ofList (on ("\n".intercalate rest.reverse).toList)]
  let rec go (rest : List String) (inside : Bool) : List String → List String
    | [] => flush rest
    | l :: ls =>
      if inside then
        if l == "}" then go [l] false ls else
        let (pad, line) := l.toList.span fun c => c == ' ' || c == '\t'
        let (name, line) := line.span identChar
        String.ofList (pad ++ name ++ on line) :: go [] true ls
      else if (if code == "go" then l.startsWith "type " && l.endsWith " struct {" else (l.startsWith "pub enum " || l.startsWith "enum ") && l.endsWith "{") then flush rest ++ l :: go [] true ls
      else go (l :: rest) false ls
  "\n".intercalate (go [] false (text.splitOn "\n"))

end Leanto.Backend
