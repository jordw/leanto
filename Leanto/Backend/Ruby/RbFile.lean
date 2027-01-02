import Leanto.Backend.Ruby.RbReal
import Leanto.Backend.Ruby.RbPrint
import Leanto.Backend.Dyn.Text
/-!
# What a generated Ruby file is to the proofs

`File.read` has the methods and classes of a file's tree (RbSyntax.lean) under the names that they have when it is loaded: it says which class,
module or method each name in it stands for, as Ruby finds it: in the module of the class first, then in the file's module.
-/
namespace Leanto.Backend.Ruby
open Leanto.Backend.Text
open Leanto.Backend.Dyn (Cls)
open Check.Code (X S Fun mapX mapS)
namespace File

/-! ## What the names are -/

/-- `s`, between `a` and `b`. -/
def within (a b s : String) : Option String := if s.startsWith a && s.endsWith b && a.length + b.length ≤ s.length then some ((s.drop a.length).dropEnd b.length).toString else none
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
  mapX fun
  | .cls c => .cls (r c)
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
