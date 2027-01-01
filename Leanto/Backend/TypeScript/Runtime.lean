import LeantoFiles.TypeScript
import Leanto.Backend.TypeScript.Model
import Leanto.Backend.Check.Quote
import Leanto.Backend.TypeScript.TSRead
import Leanto.Backend.TypeScript.TS
import Leanto.Backend.TypeScript.RtTree
/-!
# rt.ts

`rtText` is the runtime that gen writes beside generated code: the text of `rtFile` (RtTree.lean), and after it marks.ts. `rt` is that
tree's functions, and the theorems (RuntimeProof.lean) are about it: a change to a function of the tree is a change to what they say. marks.ts is
by hand, and trusted: what it does with an object's mark, and the message of an error, are no part of the trees, and the model gives its
functions their meaning (`eval`).
-/
namespace Leanto.Backend.TypeScript
open Check.Read (Fun)
open Lean

/-- The runtime, as gen writes it. -/
def rtText : String := rtFile.text ++ "\n" ++ LeantoFiles.TypeScript.marks

/-- What the text of a file is made of. -/
inductive Part where
  | function (text : String) | import_ (line : String) | type (text : String) | comment (text : String)
  /-- anything else, which is code outside of a function -/
  | stray (line : String)
/-- The parts, in order. gen writes each at the start of a line, and what is after it on its last line is a stray. -/
partial def parts (text : String) : List Part :=
  let rec go : List String → List Part
    | [] => []
    | l :: ls =>
      -- the lines to the first that `p` holds of; without one, `l` is a stray
      let to (p : String → Bool) (ls : List String) (k : String → Part) : List Part := match ls.findIdx? p with
        | some i => k ("\n".intercalate (ls.take (i + 1))) :: go (ls.drop (i + 1))
        | none => .stray l :: go (ls.drop 1)
      if l.isEmpty then go ls
      -- after these characters JavaScript begins a line, and the comment is over
      else if l.startsWith "//" then (if l.any (['\r', '\u2028', '\u2029'].contains ·) then .stray l else .comment l) :: go ls
      else if l.startsWith "/*" then
        -- (the `/*` itself doesn't begin its end: `/*/`)
        match ((l.drop 2).toString :: ls).findIdx? fun l => (l.splitOn "*/").length > 1 with
        | some i =>
          let c := (l.drop 2).toString :: ls.take i
          (if ((c.getLastD "").splitOn "*/").drop 1 == [""] then .comment ("\n".intercalate (l :: ls.take i)) else .stray (c.getLastD l)) :: go (ls.drop i)
        | none => [.stray l]
      else if l.startsWith "import " then .import_ l :: go ls
      else if l.startsWith "export function " || l.startsWith "function " then
        if l.endsWith "}" then .function l :: go ls else to (· == "}") (l :: ls) .function
      else
        let ws := (l.splitOn " ").filter (· != "export")
        -- (JavaScript ends a statement after `type` at the end of a line)
        let isT t := (match ws with | k :: x :: _ :: _ => (k == "type" || k == "interface") && !x.isEmpty | _ => false) && (t.splitOn "//").length == 1 && isType (t.replace "\n" " ")
        match (l :: ls).findIdx? (if ws.head? == some "interface" then (· == "}") else (·.endsWith ";")) with
        | some i => let t := "\n".intercalate ((l :: ls).take (i + 1)); if isT t then .type t :: go (ls.drop i) else .stray l :: go ls
        | none => .stray l :: go ls
  go (text.splitOn "\n")
def functionTexts (text : String) : List String := (parts text).filterMap fun | .function t => some t | _ => none
def strays (text : String) : List String := (parts text).filterMap fun | .stray t => some t | _ => none
def nameIn (text : String) : String :=
  let r := (text.splitOn "function ")[1]?.getD ""
  String.ofList (r.toList.takeWhile inWord)


/-- The functions of a text that `read` can read, and the names of the others. -/
def readFunctions (text : String) : List Fun × List String :=
  (functionTexts text).foldr (fun t (fs, no) => match read t with | .ok f => (f :: fs, no) | .error _ => (fs, nameIn t :: no)) ([], [])

elab "rt_functions" : term => do
  unless rtFile.odd.isEmpty do throwError "rt.ts can't be written: {rtFile.odd}"
  return toExpr rtFile.functions

/-- The functions of rt.ts. -/
def rt : List Fun := rt_functions

end Leanto.Backend.TypeScript
