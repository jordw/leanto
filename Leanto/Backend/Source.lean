import Leanto.Backend.TypeScript.TSFile
import Leanto.Backend.Python.PySyntax
import Leanto.Backend.Rust.RustSyntax
import Leanto.Backend.Go.GoSyntax
import Leanto.Backend.Ruby.RbSyntax
/-! What a generated file is printed from. -/
namespace Leanto.Backend

/-- A file as the tree that its text is written from, in the languages that have one. -/
inductive Source where
  | text
  | ts (f : TypeScript.TsFile)
  | py (f : Python.PyFile)
  | rs (f : Rust.RsFile)
  | go (f : Go.GoFile)
  | rb (f : Ruby.RbFile)
  deriving Inhabited
/-- What it imports: how the file calls it, and its path. -/
def Source.imports : Source → List (String × String)
  | .text => []
  | .ts f => f.imports
  | .py f => f.imports.map fun (g, p, m) => (g, if p.endsWith "." then p ++ m else p ++ "." ++ m)
  | .rs f => f.imports.map fun p => (p, p)
  | .go f => f.imports
  | .rb f => f.requires
/-- Its text. -/
def Source.print : Source → Option String
  | .text => none
  | .ts f => some f.text
  | .py f => some f.text
  | .rs f => some f.text
  | .go f => some f.text
  | .rb f => some f.text

end Leanto.Backend
