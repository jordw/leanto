import Leanto.Lang
import Leanto.Backend.Go
import Leanto.Backend.GoCheck
import Leanto.EndToEnd.Go

/-! # `leanto gen --to go` (Leanto/Lang.lean) -/

namespace Leanto.Langs

open Lean (Name)
open Leanto.Backend

/-- The runtime as a package (`--runtime package`): `f` drops the files
the package provides. -/
private def pkg (o : GenOptions) (f : Array (String × String) → Array (String × String))
    (files : Array (String × String)) : Array (String × String) :=
  if o.runtime.getD .file == .package then f files else files

def go : Lang where
  code := "go"
  name := "Go"
  moduleFile m := s!"{Go.pkgDir m}/{Go.pkgName m}.go"
  emit _ o mods := do
    -- the installed runtime module (`--runtime package`) has no API JSON helpers
    if o.jsonApi && o.runtime.getD .file == .package then
      IO.eprintln "error: Go: --json api needs the runtime as a file (--runtime file): the installed runtime module has no API JSON helpers (rt.ApiDecode and the Api codecs)"
      return .error 1
    let (errs, warns) := Go.nameDiagnostics mods (!o.noCodecs) o.jsonApi
    for w in warns do IO.eprintln w
    for e in errs do IO.eprintln e
    if !errs.isEmpty then return .error 1
    let (files, trees, refusals) :=
      Go.generateAll mods (o.goModule.getD "leanto.gen") (!o.noCodecs) (o.runtime.getD .file) o.jsonApi
    -- every body is printed from its tree (Leanto/Backend/GoAst.lean): a form the
    -- tree cannot express refuses the function, and nothing is written
    let decls : Std.HashMap Name IR.FnDecl := mods.foldl (init := {}) fun m md =>
      md.fns.foldl (init := m) fun m f => m.insert f.name f
    for r in refusals do
      match r.splitOn "\t" with
      | f :: why :: _ =>
        let loc := match (decls[f.toName]?).bind (·.source) with
          | some l => s!"{l.file}:{l.line}: "
          | none => ""
        IO.eprintln s!"{loc}error: Go: {f}: {why}"
      | _ => IO.eprintln s!"error: Go: {r}"
    if !refusals.isEmpty then return .error 1
    -- `LEANTO_GO_AST_LOG=<file>`: append each tree, whether `chkFn` accepts it
    -- against the IR it was built from, where it is printed and its canonical
    -- form (tests/go-ast); no effect on the output
    if let some path := (← IO.getEnv "LEANTO_GO_AST_LOG") then
      let h ← IO.FS.Handle.mk path .append
      for (gf, file, fn) in trees do
        let ok := match decls[gf.name]? with
          | some d => Go.Ast.chkFn gf d
          | none => false
        h.putStrLn s!"{gf.name}\t{if ok then "accepted" else "rejected"}\t{file}\t{fn}\t{Go.Ast.canonFn gf.body}"
    -- `--no-go-mod`: the packages belong to the host's own Go module, whose
    -- path `--module` extends (no nested module)
    return .ok <| files.filter fun (p, _) => !(o.noGoMod && p == "go.mod")
  endToEnd := some fun _ o mods plain fns =>
    let (_, trees, _) :=
      Go.generateAll mods (o.goModule.getD "leanto.gen") (!o.noCodecs) (o.runtime.getD .file) o.jsonApi
    Leanto.EndToEnd.goGaps (trees.map (·.1)) plain fns

end Leanto.Langs
