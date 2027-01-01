import Leanto.Verification.ToJS
/-!
# What the printers and the checks of what they write know of a type
-/
namespace Leanto.Backend.Go
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS

def cap (s : String) : String := match s.toList with | c :: r => String.ofList (c.toUpper :: r) | [] => s
def uncap (s : String) : String := match s.toList with | c :: r => String.ofList (c.toLower :: r) | [] => s
/-- What is between the `_`s. (`splitOn` isn't by structural recursion, so the kernel couldn't work it out.) -/
def between : List Char → List Char → List String
  | acc, [] => [String.ofList acc.reverse]
  | acc, c :: cs => if c = '_' then String.ofList acc.reverse :: between [] cs else between (c :: acc) cs
/-- `a_bc` as `aBc`. -/
def camel (s : String) : String :=
  match (between [] s.toList).filter (· ≠ "") with
  | a :: r => a ++ String.join (r.map cap)
  | [] => "x"
/-- A field's or a constructor's name: one other packages can use. -/
def exported (s : String) : String := let s := cap (camel s); if s.front.isUpper then s else "X" ++ s

/-- `chars`: a list of characters. -/
inductive Kind where | bool | list | chars | opt | map | pair | set | user deriving BEq, Inhabited
/-- A type with constructors: `text`, its Go name with its arguments `args`. -/
structure Data where
  kind : Kind
  shape : Shape
  base : String
  args : String
  ctors : List (String × List (String × Ty))
  /-- The fields that a function looks at in one that it is given: no constructor has checked what they hold (Dyn/Inside.lean). -/
  inside : List String := []
  /-- Those that a constructor looks at in one that a field of its own holds: not what a field of the type's parameter holds, if it can't tell
  which type that is. -/
  made : List String := []
  /-- What a map that was gone through and found to be of this type is remembered by (`bad_map`, in Python, Ruby and Java). -/
  mark : String := ""
  /-- The fields, by constructor, that Rust has behind a pointer. -/
  boxed : List (String × String) := []
  deriving Inhabited
def Data.text (d : Data) : String := if d.kind == .bool then "bool" else if d.kind == .chars then "rt.Chars" else if d.shape == .nul then s!"*{d.base}{d.args}" else d.base ++ d.args
/-- The struct of a constructor. -/
def Data.ctor (d : Data) (c : String) : String := d.base ++ exported c ++ d.args

end Leanto.Backend.Go
