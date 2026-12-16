import Leanto.Lang
import Leanto.Backend.Ruby
import Leanto.EndToEnd.Ruby

/-! # `leanto gen --to rb` (Leanto/Lang.lean) -/

namespace Leanto.Langs

open Lean (Name)
open Leanto.Backend

/-- The runtime as a package (`--runtime package`): `f` drops the files
the package provides. -/
private def pkg (o : GenOptions) (f : Array (String × String) → Array (String × String))
    (files : Array (String × String)) : Array (String × String) :=
  if o.runtime.getD .file == .package then f files else files

private def rbNamespace (o : GenOptions) : Except String (List String) :=
  match o.rbNamespace with
  | some ns => Ruby.parseNamespace ns
  | none => .ok []

def rb : Lang where
  code := "rb"
  name := "Ruby"
  moduleFile m := "/".intercalate (m.components.map (Common.snake ∘ Common.sanitize ∘ (·.toString))) ++ ".rb"
  prepare o := do
    match rbNamespace o with
    | .error e => IO.eprintln e; return some 2
    | .ok _ => return none
  emit mod o mods := do
    -- the runtime gem (`--runtime package`) has no API JSON helpers
    if o.jsonApi && o.runtime.getD .file == .package then
      IO.eprintln "error: Ruby: --json api needs the runtime as a file (--runtime file): the installed runtime gem has no API JSON helpers (Rt.api_parse_json and the API codecs)"
      return .error 1
    let ns := (rbNamespace o).toOption.getD []
    let errs := Ruby.rootClashes mods ns
    for e in errs do IO.eprintln e
    if !errs.isEmpty then return .error 1
    for c in Ruby.fnClashes mods do IO.eprintln c
    let (files, errors, trees) := Ruby.generateLog mods (!o.noCodecs) mod ns o.jsonApi
    -- a body the tree (Leanto/Backend/RubyAst.lean) cannot carry is refused, located
    unless errors.isEmpty do
      for e in errors do IO.eprintln e
      return .error 1
    -- `LEANTO_RB_AST_LOG=<file>`: append each body as printed and fully parenthesised
    -- (tests/rb-ast); no effect on the output
    if let some path := (← IO.getEnv "LEANTO_RB_AST_LOG") then
      let esc (t : String) : String := ((t.replace "\\" "\\\\").replace "\n" "\\n").replace "\t" "\\t"
      let h ← IO.FS.Handle.mk path .append
      for rf in trees do
        h.putStrLn s!"{rf.name}\t{esc (Ruby.Ast.blockText rf.body 2)}\t{esc (Ruby.Ast.canonText rf.body 2)}"
    return .ok <| pkg o Runtime.ruby files
  endToEnd := some fun mod o mods plain fns =>
    let ns := (rbNamespace o).toOption.getD []
    let (_, _, trees) := Ruby.generateLog mods (!o.noCodecs) mod ns o.jsonApi
    Leanto.EndToEnd.rbGaps trees plain fns

end Leanto.Langs
