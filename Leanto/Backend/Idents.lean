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

/-- Rewrite the identifiers of generated `code` text that `reps` names (an
identifier token equal to a key, not right after `.` or `:`, so neither a
member nor a path segment), in one pass. Strings, character and template
literals and comments are copied unchanged: a Lean string that spells a
dependency's name is data, and must reach the output as Lean has it. -/
partial def rewriteIdents (code : String) (reps : Std.HashMap String String) :
    List Char → Option Char → List Char → List Char
  | [], _, acc => acc.reverse
  | cs@(c :: rest), prev, acc =>
    let slashComments := ["ts", "go", "rs", "java"].contains code
    let hashComments := ["py", "rb"].contains code
    let emit (lit rest' : List Char) : List Char :=
      rewriteIdents code reps rest' (lit.getLast?.orElse fun _ => prev) (lit.reverse ++ acc)
    match cs with
    | '/' :: '/' :: _ => if slashComments then let (l, r) := skipLine cs; emit l r else rewriteIdents code reps rest (some c) (c :: acc)
    | '/' :: '*' :: more => if slashComments then let (l, r) := skipBlock more ['*', '/']; emit l r else rewriteIdents code reps rest (some c) (c :: acc)
    | '#' :: _ => if hashComments then let (l, r) := skipLine cs; emit l r else rewriteIdents code reps rest (some c) (c :: acc)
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
      else rewriteIdents code reps rest (some c) (c :: acc)
    | '\'' :: _ =>
      -- py/rb/ts strings; a Rust, Java or Go character literal (`'a'`,
      -- `'\n'`); otherwise (a Rust lifetime) the quote alone
      let isLit := ["py", "rb", "ts"].contains code || (match rest with
        | '\\' :: _ => true
        | _ :: '\'' :: _ => true
        | _ => false)
      if isLit then let (l, r) := skipQuoted '\'' true rest ['\'']; emit l r
      else rewriteIdents code reps rest (some c) (c :: acc)
    | _ =>
      if identChar c && !(prev.map identChar).getD false then
        let w := cs.takeWhile identChar
        let after := cs.drop w.length
        let word := String.ofList w
        let member := prev == some '.' || prev == some ':'
        match (if member || c.isDigit then none else reps[word]?) with
        | some r => rewriteIdents code reps after (r.toList.getLast?) (r.toList.reverse ++ acc)
        | none => rewriteIdents code reps after (w.getLast?) (w.reverse ++ acc)
      else rewriteIdents code reps rest (some c) (c :: acc)

/-- Apply (identifier, replacement) pairs to generated `code` text, tokens
only (`rewriteIdents`). In Rust, an `enum` declares a constructor at the start of each
of its lines, and only what is after that is rewritten. -/
def applyReplaces (code text : String) (reps : List (String × String)) : String :=
  if reps.isEmpty then text else
  let m := Std.HashMap.ofList reps
  let on (s : List Char) : List Char := rewriteIdents code m s none []
  if code != "rs" then String.ofList (on text.toList) else
  -- `rest`: the lines before the next `enum`, last first
  let flush (rest : List String) : List String := if rest.isEmpty then [] else [String.ofList (on ("\n".intercalate rest.reverse).toList)]
  let rec go (rest : List String) (inside : Bool) : List String → List String
    | [] => flush rest
    | l :: ls =>
      if inside then
        if l == "}" then go [l] false ls else
        let (pad, line) := l.toList.span (· == ' ')
        let (name, line) := line.span identChar
        String.ofList (pad ++ name ++ on line) :: go [] true ls
      else if (l.startsWith "pub enum " || l.startsWith "enum ") && l.endsWith "{" then flush rest ++ l :: go [] true ls
      else go (l :: rest) false ls
  "\n".intercalate (go [] false (text.splitOn "\n"))

end Leanto.Backend
