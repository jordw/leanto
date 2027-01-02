import Leanto.Frontend.Translate
import Leanto.Backend.Letters
/-! The doc comments of generated files. -/
namespace Leanto.Backend
open Lean Meta Leanto.Frontend

/-- The lines of the doc comment of `n`, a type or function in Lean. -/
def docOf (n : Name) : MetaM (List String) := do
  let some d ← findDocString? (← getEnv) n | return []
  return (d.trimAscii.toString.splitOn "\n").map fun l => commentLine l.trimAsciiEnd.toString
/-- That of the function that `f` is the code of, if others can call it. -/
def fnDoc (st : St) (roots : List Name) (f : Fn) : MetaM (List String) := do
  let some (l, _) := st.plain.toList.find? fun (l, n) => n == f.name && roots.contains l | return []
  let doc ← docOf l
  let notes := st.notes.lookup l |>.getD []
  return doc ++ (if doc.isEmpty || notes.isEmpty then [] else [""]) ++ notes
/-- `/** … */`, where a line may hold neither end of it. -/
def starDoc (ls : List String) : List String :=
  match ls.map (·.replace "*/" "*\u200b/") with
  | [] => []
  | [l] => [s!"/** {l} */"]
  | ls => ["/**"] ++ ls.map (fun l => if l.isEmpty then " *" else s!" * {l}") ++ [" */"]
def above (ls : List String) : String := String.join (ls.map (· ++ "\n"))

end Leanto.Backend
