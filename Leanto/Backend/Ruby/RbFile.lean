import Leanto.Backend.Ruby.RbReal
import Leanto.Backend.Ruby.RbPrint
import Leanto.Backend.Ruby.RbRead
import Leanto.Backend.Dyn.Text
/-!
# Reading a generated Ruby file

`parse` takes a file apart as RbPrint.lean writes it, line by line, and gives up at any line that isn't so: what a file does when it is
loaded is only what is read here. `readFile` then says which class, module or method each name in it stands for, as Ruby finds it: in
the module of the class first, then in the file's module.
-/
namespace Leanto.Backend.Ruby
open Leanto.Backend.Text
open Leanto.Backend.Dyn (Cls)
open Leanto.Backend.Dyn.Layout (lines)
open Check.Read (X S Fun mapX mapS)
namespace File

/-! ## The parts of a file -/

/-- A class: its name in the file's module, the module that it is of, its fields, what each is set to, and whether it has `with`. -/
structure Class where
  name : String
  of : Option String := none
  fields : List String := []
  inits : List X := []
  copies : Bool := false
structure Parts where
  /-- `::A::B` -/
  module_ : String
  requires : List String
  classes : List Class := []
  /-- the modules whose classes are the constructors of a type -/
  unions : List String := []
  enums : List (String × List String) := []
  fns : List Fun := []
  /-- the methods that only this file can call -/
  hidden : List String := []

/-- The lines that are left. -/
abbrev L := StateT (List String) (Except String)
def peek : L String := do return (← get).headD ""
/-- The next line. -/
def next : L String := do match ← get with | l :: ls => set ls; return l | [] => throw "the file ends"
/-- What comes before something else, and says nothing to Ruby. -/
def skip : L Unit := modify (·.dropWhile fun l => (l.trimAsciiStart.toString.isEmpty || l.trimAsciiStart.toString.startsWith "#"))
def stray {α} (l : String) : L α := throw s!"the line: {l}"
def expect (l : String) : L Unit := do let l' ← next; unless l' == l do stray l'
def pad (n : Nat) (l : String) : String := "".pushn ' ' n ++ l
def isName (s : String) : Bool := !s.isEmpty && nameOf s == s && !s.front.isDigit
/-- `s`, between `a` and `b`. -/
def within (a b s : String) : Option String := if s.startsWith a && s.endsWith b && a.length + b.length ≤ s.length then some ((s.drop a.length).dropEnd b.length).toString else none
/-- A constant that the line has between `a` and `b`. -/
def const (a b l : String) : Option String := (within a b l).filter fun x => isName x && x.front.isUpper
def names (l : String) : List String := if l.isEmpty then [] else l.splitOn ", "

/-- What is in a class, `n` spaces in, and its end. -/
def class_ (n : Nat) (short : String) (of : Option String) : L Class := do
  let name := match of with | some m => m ++ "::" ++ short | none => short
  if let some m := of then expect (pad (n + 2) s!"include {m}")
  skip
  if (← peek) == pad n "end" then discard next; return { name, of }
  let l ← next
  let some fs := within (pad (n + 2) "attr_reader :") "" l | stray l
  let fields := fs.splitOn ", :"
  unless fields.all (fun f => isName f && !f.front.isUpper && !reserved.contains f) && (twice fields).isEmpty do stray l
  skip
  expect (pad (n + 2) s!"def initialize({", ".intercalate fields})")
  let inits ← fields.mapM fun f => do
    let l ← next
    let some e := within (pad (n + 4) s!"@{f} = ") "" l | stray l
    match Read.readX e with | .ok e => return e | .error e => throw s!"{name}: {e}"
  expect (pad (n + 2) "end")
  skip
  -- a copy: these lines, as they are
  let copy := lines (call "def with" (fields.map fun f => s!"{f}: @{f}")) ++ inner (lines (call s!"{short}.new" fields)) ++ ["end"]
  let copies := (← get).take copy.length == copy.map (pad (n + 2))
  if copies then modify (·.drop copy.length)
  skip
  expect (pad n "end")
  return { name, of, fields, inits, copies }
/-- The classes of a module, `n` spaces in, and its end. -/
partial def classes (n : Nat) (m : String) (acc : List Class := []) : L (List Class) := do
  skip
  let l ← next
  if l == pad n "end" then return acc.reverse
  let some c := const (pad (n + 2) "class ") " < Rt::Record" l | stray l
  classes n m ((← class_ (n + 2) c (some m)) :: acc)
/-- The methods, `n` spaces in, and the end of what they are in. -/
partial def methods (n : Nat) (hidden : Bool) (p : Parts) : L Parts := do
  skip
  let l ← next
  if l == pad (n - 2) "end" then return p
  if l == pad n "private" then return ← methods n true p
  unless l.startsWith (pad n "def ") do stray l
  -- (one that is a line alone has no end)
  let inside := (← peek).startsWith (pad (n + 1) "")
  let rest ← get
  let body := if inside then rest.takeWhile (· != pad n "end") else []
  modify (·.drop body.length)
  if inside then expect (pad n "end")
  match Read.readFn ("\n".intercalate (l :: body ++ if inside then ["end"] else [])) with
  | .ok f => methods n hidden { p with fns := p.fns ++ [f], hidden := if hidden then f.name :: p.hidden else p.hidden }
  | .error e => throw s!"{l.trimAscii}: {e}"
/-- What is in the file's module, `n` spaces in: the types, then the methods, if it has any. -/
partial def items (n : Nat) (p : Parts) : L Parts := do
  skip
  -- (a file of types alone has no methods)
  if (← peek) == pad (n - 2) "end" then return p
  let l ← next
  if l == pad n "class << self" then return ← methods (n + 2) false p
  if let some c := const (pad n "class ") " < Rt::Record" l then return ← items n { p with classes := p.classes ++ [← class_ n c none] }
  let some m := const (pad n "module ") "" l | stray l
  if let some vs := within (pad (n + 2) "VALUES = %i[") "].freeze" (← peek) then
    let vs := vs.splitOn " "
    unless vs.all isName do stray l
    discard next
    expect (pad n "end")
    items n { p with enums := p.enums ++ [(m, vs)] }
  else items n { p with classes := p.classes ++ (← classes n m), unions := p.unions ++ [m] }
/-- `module A`, and what is in it. -/
partial def modules (n : Nat) (p : Parts) : L Parts := do
  let l ← next
  if l == pad n "Rt = Leanto::Rt" then if n == 0 then stray l else return ← items n p
  let some m := const (pad n "module ") "" l | stray l
  let p ← modules (n + 2) { p with module_ := p.module_ ++ "::" ++ m }
  -- (the end of what the methods are in is read; that of each module is due)
  skip
  expect (pad n "end")
  return p
partial def requires (acc : List String := []) : L (List String) := do
  skip
  match within "require_relative \"" "\"" (← peek) with
  | some r => if r.toList.all fun c => c.isAlphanum || c == '_' || c == '.' || c == '/' then discard next; requires (acc ++ [r]) else stray (← peek)
  | none => return acc
def parse (text : String) : Except String Parts := do
  let ls := text.splitOn "\n"
  if let some l := ls.find? fun l => l.toList.any fun c => c.toNat < 32 || c.toNat == 127 then throw s!"the line: {l}"
  -- (what is after this is no part of the program)
  if ls.contains "__END__" then throw "the line: __END__"
  -- (a comment there can say how to read the file)
  if let some l := (ls.take 2).find? fun l => (l.splitOn "coding").length > 1 then throw s!"the line: {l}"
  let (p, rest) ← (do let rs ← requires; modules 0 { module_ := "", requires := rs } : L Parts).run ls
  if let some l := rest.find? (!·.isEmpty) then throw s!"the line: {l}"
  let names := p.classes.map (·.name) ++ p.unions ++ p.enums.map (·.1)
  if let some n := (twice (names ++ p.requires)).head? <|> (twice (p.fns.map (·.name))).head? then throw n
  -- (each of these would be another `Rt`, or another `Leanto`, to what is in it)
  if let some n := names.find? fun n => (n.splitOn "::").getLast? == some "Rt" then throw s!"the name {n}"
  if ((p.module_.splitOn "::").drop 2).contains "Leanto" || ((p.module_.splitOn "::").drop 1).contains "Rt" then throw s!"the name {p.module_}"
  return p
def Parts.types (p : Parts) : List String := p.classes.map (·.name) ++ p.unions ++ p.enums.map (·.1)

/-! ## What the names are -/

/-- `m::x`; of the file that is proved the names are as they are written. -/
def pathed (m x : String) : String := if m.isEmpty then x else m ++ "::" ++ x
/-- A file: how the names of what it has begin, and what it has. -/
structure At where
  as : String
  has : Parts
/-- What the class or module `c` is, where it is asked for in the module `of` of the file `f`, which has loaded `others`. -/
def resolve (f : At) (others : List At) (of : Option String) (c : String) : String :=
  let unknown := "? " ++ c
  if c.startsWith "::" then
    if ["::Integer", "::String", "::Array", "::Proc"].contains c then c else
    let found := (f :: others).filterMap fun g => (within (g.has.module_ ++ "::") "" c).bind fun x => if g.has.types.contains x then some (pathed g.as x) else none
    match found with | [x] => x | _ => unknown
  else if ["Rt::Cons", "Rt::Some", "Rt::Node", "Rt::Set"].contains c then c else
  let head := (c.splitOn "::").headD ""
  let c := match of with | some m => if f.has.types.contains (m ++ "::" ++ head) then m ++ "::" ++ c else c | none => c
  if f.has.types.contains c then pathed f.as c else unknown
/-- A method of another file. -/
def method (others : List At) (x : String) : String :=
  match others.filterMap fun g => (within (g.has.module_ ++ "::") "" x).bind fun y => if (g.has.fns.any (·.name == y)) && !g.has.hidden.contains y then some (pathed g.as y) else none with
  | [y] => y | _ => "? " ++ x
def expr (f : At) (others : List At) (of : Option String) : X → X :=
  let r := resolve f others of
  let enums := (f :: others).flatMap fun g => g.has.enums.map fun (n, vs) => (pathed g.as n, vs)
  mapX fun
  | .cls c => match within "" "::VALUES" c with
    | some m => match enums.lookup (r m) with | some vs => .arr (vs.map .sym) | none => .cls ("? " ++ c)
    | none => .cls (r c)
  | .new c es => .new (r c) es
  | .isA e cs y => .isA e (cs.map r) y
  | .id x => if x.startsWith "::" then .id (method others x) else if f.has.fns.any (·.name == x) then .id (pathed f.as x) else .id x
  -- (a variable's function isn't called so: Ruby looks for a method of that name)
  | .call (.id x) es => .call (.id (if x.startsWith "Rt." || x == ".tap" || (x.splitOn "::").length > 1 || f.has.fns.any (pathed f.as ·.name == x) then x else "? " ++ x)) es
  | e => e
/-- What a file is: its functions and classes, and what isn't as gen writes it. -/
abbrev FileOf := Dyn.Text.Part
/-- `runtime`: how it names rt.rb; `files`: the others, as it names them. -/
def read (f : At) (runtime : String) (files : List (String × At)) : FileOf :=
  let others := f.has.requires.filterMap (files.lookup ·)
  let own := f.has.fns.map (·.name)
  { fns := f.has.fns.map fun g => { g with name := pathed f.as g.name, body := g.body.map (mapS (expr f others none)) }
    classes := f.has.classes.map fun c =>
      -- (in a constructor a field's name is what it is given, and no method's)
      let f := { f with has.fns := f.has.fns.filter (!c.fields.contains ·.name) }
      { name := pathed f.as c.name, kinds := (c.of.map (pathed f.as)).toList, params := c.fields, inits := c.fields.zip (c.inits.map (expr f others c.of)), copies := c.copies }
    not := (f.has.requires.filter fun r => r != runtime && (files.lookup r).isNone).map (s!"require_relative {·}") ++ (if f.has.requires.contains runtime then [] else ["no rt.rb"]) ++
      -- (a variable of a method's name hides it)
      (f.has.fns.filter fun g => (g.params.map (·.1) ++ declaredIn g.body).any own.contains).map (·.name) }
end File
end Leanto.Backend.Ruby
