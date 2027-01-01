/-!
# When a file on disk is the code that gen writes

A model's proof covers the code of the models that it uses, whose files are there already. Such a file may have other comments than
this run gives it (one generated with `--proofs` says there what is proved), and nothing else. `key code text` is the text without
what is surely a comment, and no more: a line that the language could read as anything else stays as it is, so that a file with it
differs from what gen writes. gen starts each comment on a line of its own, where no other token is open, and so do the texts whose
keys are the same: up to there both are the same code.
-/
namespace Leanto.Cli.SameCode

/-- A character that ends a line for some language, and isn't `\n`. -/
def oddEnd (c : Char) : Bool := ['\r', '\u000b', '\u000c', '\u001c', '\u001d', '\u001e', '\u0085', '\u2028', '\u2029'].contains c
/-- What is after the first `*/`. -/
def afterBlock : List Char → Option (List Char)
  | '*' :: '/' :: r => some r
  | _ :: r => afterBlock r
  | [] => none
/-- What is after the first `"""` that no `\` escapes. -/
def afterDoc : List Char → Option (List Char)
  | '\\' :: _ :: r => afterDoc r
  | '"' :: '"' :: '"' :: r => some r
  | _ :: r => afterDoc r
  | [] => none
/-- The lines after a comment that `l` and `ls` go on with, if the line that it ends in has nothing more. -/
def skip (after : List Char → Option (List Char)) (ok : String → Bool) (l : String) (ls : List String) : Option (List String) :=
  if !ok l then none else match after l.toList with
    | some r => if r.all (· == ' ') then some ls else none
    | none => match ls with | l :: ls => skip after ok l ls | [] => none
termination_by ls.length
/-- A line that is a comment, and none that a compiler or an interpreter reads. `n`: which line it is. -/
def lineComment (code : String) (n : Nat) (l : String) : Bool :=
  let l := l.dropWhile (· == ' ') |>.toString
  let starts (m : String) : Bool := l == m || l.startsWith (m ++ " ")
  !l.any oddEnd && match code with
    -- (Java reads `\u000a` in a comment as the end of a line)
    | "ts" => starts "//"
    | "java" => starts "//" && !l.contains '\\'
    -- (what is a list or indented has a tab after the slashes; and Go reads `+build` after any space there)
    | "go" => (starts "//" || l.startsWith "//\t") && !(l.drop 2).trimAscii.toString.startsWith "+build"
    | "rs" => starts "//" || starts "///"
    -- (what a file's first two lines say of its encoding counts; and Ruby's comments that change what a literal is)
    | "py" => starts "#" && 2 ≤ n
    | "rb" => starts "#" && 2 ≤ n && !["frozen_string_literal", "frozen-string-literal", "shareable_constant_value", "warn_indent"].any (fun w => (l.toLower.splitOn w).length > 1)
    | _ => false

/-- A line that ends what is before the body of a Python function, as gen writes it: `def f(x: int) -> int:`, or `) -> int:` where
the parameters are on lines of their own. -/
def pyHead (l : String) : Bool := (l.startsWith "def " || l.startsWith ") -> ") && l.endsWith ":"

/-- The code of a file: its lines without comments. gen writes a comment for a function without a docstring only with `--proofs`, so a
comment leaves nothing. To Python a docstring is a statement, and between brackets a string joins the one after it: it leaves nothing
only as the first in a function's body, and a mark elsewhere, which no line is. `before`: the line before these. -/
partial def lines (code : String) (n : Nat) (ls : List String) (before : String := "") : List String := match ls with
  | [] => []
  | l :: ls =>
    let t := (l.dropWhile (· == ' ')).toString
    let body := (t.drop (if t.startsWith "/*" then 2 else 3)).toString
    let rest := if (code == "ts" || code == "java") && t.startsWith "/*" then skip afterBlock (fun l => code == "ts" || !l.contains '\\') body ls
      else if code == "py" && t.startsWith "\"\"\"" then skip afterDoc (fun _ => true) body ls
      else none
    match rest with
    | some rest =>
      let after := lines code (n + 1 + ls.length - rest.length) rest
      if code != "py" || (pyHead before && l.startsWith "    \"\"\"") then after else "/*\n*/" :: after
    | none => if lineComment code n l then lines code (n + 1) ls else l :: lines code (n + 1) ls l
def key (code text : String) : String := "\n".intercalate (lines code 0 (text.splitOn "\n"))

end Leanto.Cli.SameCode
