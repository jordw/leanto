import Leanto.Lang
import Leanto.Backend.Java
import Leanto.EndToEnd.Java

/-! # `leanto gen --to java` (Leanto/Lang.lean) -/

namespace Leanto.Langs

open Lean (Name)
open Leanto.Backend

/-- The runtime as a package (`--runtime package`): `f` drops the files
the package provides. -/
private def pkg (o : GenOptions) (f : Array (String × String) → Array (String × String))
    (files : Array (String × String)) : Array (String × String) :=
  if o.runtime.getD .file == .package then f files else files

/-- A Java package name: dot-separated identifiers (`com.acme.billing`). -/
def javaPackageName (p : String) : Bool :=
  (p.splitOn ".").all fun c =>
    match c.toList with
    | h :: t => (h.isAlpha || h == '_') && t.all (fun ch => ch.isAlphanum || ch == '_') &&
        !Java.keywords.contains c
    | [] => false

def java : Lang where
  code := "java"
  name := "Java"
  moduleFile := Java.modulePath
  optionsOk o := o.javaPackage.all javaPackageName
  emit _ o mods := do
    if let some err := Java.pathClash? mods then
      IO.eprintln s!"error: {err}"
      return .error 1
    let runtime := o.runtime.getD .file
    -- the runtime jar has no API JSON helpers (the file is `Codecs.java`'s, after its marker)
    if o.jsonApi && runtime == .package then
      IO.eprintln "error: Java: --json api needs the runtime as a file (--runtime file): the runtime jar has no API JSON helpers (Codecs.apiDecode and the API codecs)"
      return .error 1
    let (files, errors, trees) := Java.generateLog mods (!o.noCodecs) (o.javaPackage.getD "") (runtime == .file) o.jsonApi
    -- a body the tree (Leanto/Backend/JavaAst.lean) cannot carry is refused, located
    unless errors.isEmpty do
      for e in errors do IO.eprintln e
      return .error 1
    -- `LEANTO_JAVA_AST_LOG=<file>`: append each body as printed and fully parenthesised
    -- (tests/java-ast); no effect on the output
    if let some path := (← IO.getEnv "LEANTO_JAVA_AST_LOG") then
      let esc (t : String) : String := ((t.replace "\\" "\\\\").replace "\n" "\\n").replace "\t" "\\t"
      let h ← IO.FS.Handle.mk path .append
      for jf in trees do
        h.putStrLn s!"{jf.name}\t{esc (Java.Ast.blockText jf.body 2)}\t{esc (Java.Ast.canonText jf.body 2)}"
    return .ok <| pkg o Runtime.java files
  endToEnd := some fun _ o mods plain fns =>
    let (_, _, trees) := Java.generateLog mods (!o.noCodecs) (o.javaPackage.getD "") true o.jsonApi
    Leanto.EndToEnd.jvGaps trees plain fns

end Leanto.Langs
