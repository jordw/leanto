import Leanto.Backend.TypeScript.TSFile
/-! What a generated file is printed from. -/
namespace Leanto.Backend

/-- A file as the tree that its text is written from, in the languages that have one. -/
inductive Source where
  | text
  | ts (f : TypeScript.TsFile)
  deriving Inhabited
/-- Its text. -/
def Source.print : Source → Option String
  | .text => none
  | .ts f => some f.text

end Leanto.Backend
