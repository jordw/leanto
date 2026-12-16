import Leanto.Lang
import Leanto.Backend.Python
import Leanto.Backend.PyCheck
import Leanto.EndToEnd.Python

/-! # `leanto gen --to py` (Leanto/Lang.lean) -/

namespace Leanto.Langs

open Lean (Name)
open Leanto.Backend

/-- The runtime as a package (`--runtime package`): `f` drops the files
the package provides. -/
private def pkg (o : GenOptions) (f : Array (String × String) → Array (String × String))
    (files : Array (String × String)) : Array (String × String) :=
  if o.runtime.getD .file == .package then f files else files

def py : Lang where
  code := "py"
  name := "Python"
  moduleFile m := "/".intercalate (Python.moduleParts m) ++ ".py"
  emit _ o mods := do
    -- the installed runtime package (`--runtime package`) has no API JSON helpers
    if o.jsonApi && o.runtime.getD .file == .package then
      IO.eprintln "error: Python: --json api needs the runtime as a file (--runtime file): the installed runtime package has no API JSON helpers (api_parse_json and the API codecs)"
      return .error 1
    let (files, trees, refusals) := Python.generateAll mods (!o.noCodecs) o.jsonApi
    -- every body is printed from its tree (Leanto/Backend/PyAst.lean): a form the
    -- tree cannot express refuses the function, and nothing is written
    let decls : Std.HashMap Name IR.FnDecl := mods.foldl (init := {}) fun m md =>
      md.fns.foldl (init := m) fun m f => m.insert f.name f
    for r in refusals do
      match r.splitOn "\t" with
      | f :: why :: _ =>
        let loc := match (decls[f.toName]?).bind (·.source) with
          | some l => s!"{l.file}:{l.line}: "
          | none => ""
        IO.eprintln s!"{loc}error: Python: {f}: {why}"
      | _ => IO.eprintln s!"error: Python: {r}"
    if !refusals.isEmpty then return .error 1
    -- `LEANTO_PY_AST_LOG=<file>`: append each tree, where it is printed, its
    -- canonical form and whether `chkFn` accepts it against the IR it was built
    -- from (tests/py-ast, one JSON object per line); no effect on the output
    if let some path := (← IO.getEnv "LEANTO_PY_AST_LOG") then
      let h ← IO.FS.Handle.mk path .append
      let sig := Python.Ast.sigsOf decls
      for (pf, file, fn, canon) in trees do
        -- whether `chkFn` accepts the tree against the IR it was built from
        let ok := match decls[pf.name]? with
          | some d => Python.Ast.chkFn sig pf d && Python.Ast.capturesOk pf d
          | none => false
        h.putStrLn (Lean.Json.mkObj [("name", pf.name.toString), ("file", file), ("fn", fn),
          ("canon", canon), ("verdict", if ok then "accepted" else "rejected")]).compress
    return .ok <| pkg o Runtime.python files
  endToEnd := some fun _ o mods plain fns =>
    let (_, trees, _) := Python.generateAll mods (!o.noCodecs) o.jsonApi
    Leanto.EndToEnd.pyGaps (trees.map (·.1)) plain fns

end Leanto.Langs
