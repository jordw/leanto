import Leanto.Backend.TypeScript.TextProof
/-!
# Functions that TypeScript has no room for by their name

`rt` is what a generated file calls the runtime, `Math` is the language's, and `delete` is a word of it. Each is refused before
a file is written. (Written, `rt` would be named twice in its file, which no engine loads.)
-/
open Lean Meta Elab Command Leanto.Frontend Leanto.Backend.TypeScript

namespace Small.NamesTS
def rt (n : Nat) : Nat := n - 1
def Math (n : Nat) : Nat := n - 1
def delete (n : Nat) : Nat := n - 1

elab "#file_of " i:ident : command => liftTermElabM do
  let roots := [← realizeGlobalConstNoOverloadWithInfo i.raw]
  let (st, _) ← HostTwin.translateWith (roots.head! ++ `module) roots true
  discard <| moduleText st roots "./rt.ts"

/-- error: rt: a function can't have this name in a TypeScript file, where it means something else; rename it -/
#guard_msgs in #file_of rt
/-- error: Math: a function can't have this name in a TypeScript file, where it means something else; rename it -/
#guard_msgs in #file_of Math
/-- error: delete: a function can't have this name in a TypeScript file, where it means something else; rename it -/
#guard_msgs in #file_of delete

/-- The check of the file refuses a function of that name by itself, too. -/
example (own) (h : (find own "rt").isSome = true) : ("rt" :: globals).all (fun g => (find own g).isNone) = false := by
  cases e : find own "rt" <;> simp_all
end Small.NamesTS
