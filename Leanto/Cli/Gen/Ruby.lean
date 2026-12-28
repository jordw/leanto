import LeantoFiles.Ruby
import Leanto.Cli.Gen.Target
import Leanto.Backend.Ruby.RbText
import Leanto.Backend.Ruby.RbSig

/-! `leanto gen --to rb` -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- The Ruby files that a file loads, by their paths. -/
def rbPath (m : List String) : String := "/".intercalate (m.map Ruby.snake)
/-- The Ruby module that the file of the module `m` defines, as others name it. -/
def rbModule (o : Opts) (m : List String) : String := "::" ++ "::".intercalate (o.rbNamespace ++ m.map Ruby.constant) ++ "::"

/-- `text` with each occurrence of `path` that ends an identifier (the next
character is not an identifier character) replaced by `repl`. -/
partial def replacePath (text path repl : String) : String :=
  let p := path.toList
  let rec go : List Char → List Char → List Char
    | [], acc => acc.reverse
    | cs@(c :: rest), acc =>
      if cs.take p.length == p && !((cs.drop p.length).head?.map identChar).getD false then
        go (cs.drop p.length) (repl.toList.reverse ++ acc)
      else go rest (c :: acc)
  if p.isEmpty then text else String.ofList (go text.toList [])

def rb : Target where
  code := "rb"; name := "Ruby"; imports := `Leanto.Backend.Ruby.RbText; lang := ``Leanto.Backend.Ruby.rbLang; ok := ``Leanto.Backend.Ruby.rbOK; suffix := `ruby
  files o m st roots := do
    let mod := "::".intercalate (o.rbNamespace ++ m.map Ruby.constant)
    let (text, pub) ← Ruby.moduleTexts st roots mod (up m ++ "rt")
    let depImports : List String := st.deps.map fun (_, dm) =>
      let rel := relParts (m.map Ruby.snake).dropLast ((dm.components.map toString).map Ruby.snake)
      s!"require_relative \"{rel}\""
    let text := if depImports.isEmpty then text else
      "\n".intercalate ((text.splitOn "\n").take 1 ++ depImports ++ (text.splitOn "\n").drop 1)
    let p := path (m.map Ruby.snake)
    return ([(p ++ ".rb", text), ("rt.rb", LeantoFiles.Ruby.rt),
      ("sig/" ++ p ++ ".rbs", ← Ruby.moduleSig st roots mod pub), ("sig/rt.rbs", LeantoFiles.Ruby.sig)],
      pub.map fun (f, name) => { fn := f.name, name, passes := List.replicate f.sig.1.length "value" })
  prove f := Ruby.proveText f.text f.cfg f.base f.st f.roots f.pubRoots f.pub (key := f.key) (deps := f.deps) (at_ := rbPath f.m) (look := f.look)
  names _ _ st roots pub := return namesOf (← Ruby.worldOf st roots) (Ruby.usedIn · (pub.map ("", ·)))
  refer _ _ dm := rbPath dm
  qualifier o dep := rbModule o (dep.module.components.map toString)
  ownPath := rbModule
  coreName pub text := if has text s!"def unchecked_{pub}(" then "unchecked_" ++ pub else pub
  callNames plain := [Ruby.fieldName plain, plain]
  -- RBS names every type by its full path under this model's own
  -- namespace (`::…::A::Api::Decision`): a dependency's type is that
  -- path with its own namespace instead. A signature file holds types
  -- only, so the whole path is the token.
  repoint o m reps path text := if path.endsWith ".rbs" then
      let last (r : String) : String := ((r.splitOn "::").getLast?).getD ""
      -- (an enumeration's type is its name in small letters)
      let small (s : String) : String := Ruby.snake (if s.endsWith "_" then (s.dropEnd 1).toString else s)
      reps.foldl (fun acc (w, r) => if r.startsWith "::" then
          let acc := replacePath acc (rbModule o m ++ w) r
          if w.front.isUpper then replacePath acc (rbModule o m ++ small w) ((r.dropEnd (last r).length).toString ++ small (last r)) else acc
        else acc) text
    else text
  publicName := Ruby.fieldName
  typeName c := Ruby.typeName c.getString!
  usage := "[--rb-namespace <A::B>]"
  compile := { run := fun ps =>
    [{ cmds := [("ruby", ["-w", "-e", "ARGV.each { |f| require File.expand_path(f) }"] ++ ps.filter (·.endsWith ".rb"))] },
      { cmds := [("rbs", ["-I", "sig", "validate"])], optional := true }] }
  option
    | "--rb-namespace" :: n :: r, o => some ({ o with rbNamespace := n.splitOn "::" }, r)
    | _, _ => none

end Leanto.Cli.Gen
