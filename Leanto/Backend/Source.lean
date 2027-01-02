import Leanto.Backend.TypeScript.TSFile
import Leanto.Backend.Python.PySyntax
import Leanto.Backend.Rust.RustSyntax
import Leanto.Backend.Go.GoSyntax
import Leanto.Backend.Ruby.RbSyntax
import Leanto.Backend.Java.JavaAst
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
  | java (f : Java.Ast.File)
  deriving Inhabited
/-- What it imports: how the file calls it, and its path. -/
def Source.imports : Source → List (String × String)
  | .text => []
  | .ts f => f.imports
  | .py f => f.imports.map fun (g, p, m) => (g, if p.endsWith "." then p ++ m else p ++ "." ++ m)
  | .rs f => f.imports.map fun p => (p, p)
  | .go f => f.imports
  | .rb f => f.requires
  | .java f => f.classes.map fun c => (c, c)
/-- Its text. -/
def Source.print : Source → Option String
  | .text => none
  | .ts f => some f.text
  | .py f => some f.text
  | .rs f => some f.text
  | .go f => some f.text
  | .rb f => some f.text
  | .java f => some f.text

end Leanto.Backend
