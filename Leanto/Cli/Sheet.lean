/-!
# What a host's code sees of a generated file (`leanto api --lang`)

Cut out of the file's own text, so that it says what the file says: the public functions' signatures, and the types that these
name, and those that those name. Not the functions' bodies, nor the core's forms of the types (`BallotCore`), which no host needs.
For Ruby the text is the `.rbs` file's.
-/
namespace Leanto.Cli.Sheet

/-- A declaration at the file's outermost level (in Java, in the class; in Ruby, in the module). -/
structure Decl where
  name : String
  fn : Bool
  lines : List String

def isWord (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The names in a piece of code. -/
def words (s : String) : List String := (s.splitToList (!isWord ·)).filter (· != "")

def indent (l : String) : Nat := (l.toList.takeWhile fun c => c == ' ' || c == '\t').length

/-- The word after the first of `marks` that the line starts with, and whether that is a function's mark. -/
def declared (marks : List (String × Bool)) (l : String) : Option (String × Bool) :=
  marks.findSome? fun (m, fn) => if l.startsWith m then (words (l.drop m.length).toString).head?.map (·, fn) else none

/-- What starts a declaration that a host can use: a type's, or (`true`) a function's. -/
def marks : String → List (String × Bool)
  | "ts" => [("export interface ", false), ("export type ", false), ("export class ", false), ("export function ", true), ("export const ", true)]
  | "py" => [("class ", false), ("type ", false), ("def ", true)]
  | "rb" => [("class ", false), ("module ", false), ("type ", false), ("def self.", true)]
  | "go" => [("type ", false), ("func ", true)]
  | "java" => [("public record ", false), ("public sealed interface ", false), ("public enum ", false), ("public final class ", false), ("public static ", true)]
  | "rs" => [("pub struct ", false), ("pub enum ", false), ("pub type ", false), ("pub fn ", true)]
  | _ => []

def isComment (lang l : String) : Bool :=
  let l := l.trimAsciiStart.toString
  if lang == "py" || lang == "rb" then l.startsWith "#" else l.startsWith "//" || l.startsWith "/*" || l.startsWith "* " || l == "*" || l.startsWith "*/"

/-- The name of a method: the word before its first `(` (a generic one's type parameters are between, or before). -/
def fnName (lang l : String) : String :=
  let head := (l.splitOn "(").headD l
  if lang == "java" then (words head).getLast?.getD "" else ""

/-- The declarations of a file, whose outermost level is `depth` deep. -/
def decls (lang : String) (depth : Nat) (text : String) : List Decl := Id.run do
  let mut out : List Decl := []
  let mut cur : Option Decl := none
  for l in text.splitOn "\n" do
    let bare := (l.drop depth).toString
    let top := !l.isEmpty && indent l == depth
    -- (a closing bracket is the end of what is above it)
    let closes := bare == "}" || bare == ")" || bare == "end" || bare.startsWith ") " || bare.startsWith "} "
    if top && !closes || indent l < depth && !l.isEmpty then
      if let some d := cur then out := d :: out
      cur := none
      if top then
        if let some (n, fn) := declared (marks lang) bare then
          cur := some { name := if fn && lang == "java" then fnName lang bare else n, fn, lines := [bare] }
        else if lang == "go" && bare == "const (" then
          -- (an enumeration's values, after its type)
          if let d :: ds := out then
            unless d.fn do out := ds; cur := some { d with lines := d.lines ++ [bare] }
    else if let some d := cur then cur := some { d with lines := d.lines ++ [bare] }
  if let some d := cur then out := d :: out
  return out.reverse

/-- Before `mark`, where the code starts. -/
def before (mark l : String) : String := (l.splitOn mark).headD l

/-- A function's signature: up to its body. -/
def signature (lang : String) (ls : List String) : List String := Id.run do
  let ends := if lang == "py" then ":" else " {"
  let mut out := []
  for l in ls do
    if l.endsWith ends then return out ++ [(l.dropEnd ends.length).toString]
    -- (a body on the signature's line)
    if lang == "go" || lang == "ts" || lang == "java" || lang == "rs" then
      if (l.splitOn " { ").length > 1 && l.endsWith "}" then return out ++ [before " { " l]
    if l.isEmpty then return out
    out := out ++ [l]
    if lang == "rb" then return out
  return out

/-- A type's declaration, without what its constructors check. -/
def shape (lang : String) (ls : List String) : List String := Id.run do
  let ls := ls.filter fun l => !(l.trimAscii.isEmpty) && !isComment lang l
  match lang with
  | "py" => return ls.takeWhile fun l => !(l.startsWith "    def ")
  | "rb" => return ls.filter fun l =>
      let l := l.trimAsciiStart.toString
      !(l.startsWith "include ")
  | "java" =>
    -- a compact constructor (`public View {`) and what is in it goes; a record that had nothing else has an empty body
    let mut out : List String := []
    let mut skip : Option Nat := none
    for l in ls do
      if let some k := skip then
        if indent l == k && l.trimAscii == "}" then skip := none
        continue
      let t := l.trimAscii.toString
      if t.startsWith "public " && t.endsWith " {" && (t.splitOn "(").length == 1 && !t.startsWith "public sealed" && !t.startsWith "public enum" && !t.startsWith "public final" then
        skip := some (indent l); continue
      if t == "}" then
        if let some p := out.getLast? then
          if p.endsWith " {" && indent p == indent l then out := out.dropLast ++ [p ++ "}"]; continue
      out := out ++ [l]
    return out
  | _ => return ls

/-- What is written of a declaration. -/
def Decl.show (lang : String) (d : Decl) : List String := if d.fn then signature lang d.lines else shape lang d.lines

/-- The names of types that a shown declaration has: not those of its parameters and fields, which can be a type's too in no language
but by chance, and cost a line more then. -/
def reach (lang : String) (all : List Decl) (from_ : List Decl) : List Decl := Id.run do
  let types := all.filter (!·.fn)
  let mut seen := from_
  let mut todo := from_
  -- (each round adds a type, or it is the last)
  for _ in [0:types.length + 1] do
    let ws := (todo.flatMap fun d => (d.show lang).flatMap words).eraseDups
    let new := types.filter fun t => ws.contains t.name && !seen.any (·.name == t.name)
    if new.isEmpty then break
    seen := seen ++ new
    todo := new
  -- (Go and Python write a type's variants beside it, each by its name: a Go one's starts with the type's)
  return seen

/-- The public functions `fns` (their names in the language) and their types, as the file has them: in the file's order, the types first. -/
def sheet (lang : String) (depth : Nat) (text : String) (fns : List String) : List (List String) × List (String × List String) :=
  let all := decls lang depth text
  let mine := all.filter fun d => d.fn && fns.contains d.name
  let got := reach lang all mine
  -- a Go union's variants are structures that no signature names
  let variants := if lang != "go" then [] else
    all.filter fun d => !d.fn && !got.any (·.name == d.name) &&
      got.any fun t => !t.fn && d.name.startsWith t.name && (t.lines.headD "").contains "interface{" &&
        (text.splitOn s!"func ({d.name}").any fun s => (s.splitOn "\n").headD "" |>.contains s!" is{t.name}("
  let got := got ++ reach lang all variants
  let types := all.filter fun d => !d.fn && got.any (·.name == d.name)
  (types.map (·.show lang), mine.map fun d => (d.name, d.show lang))

/-- How deep a file's declarations are: in Ruby by the module's, which its name has. -/
def depthOf (lang text : String) (fns : List String) : Nat :=
  match lang with
  | "java" => 2
  | "rb" => (((text.splitOn "\n").find? fun l => fns.any fun f => l.trimAsciiStart.toString.startsWith s!"def self.{f}:").map indent).getD 0
  | _ => 0

end Leanto.Cli.Sheet
