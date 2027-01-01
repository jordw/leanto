import LeantoFiles.Python
import Leanto.Cli.Gen.Target
import Leanto.Backend.Python.PyText
import Leanto.Backend.Ruby.RbText

/-! `leanto gen --to py` -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- The modules that a Python file names, by their paths. -/
def pyPath (m : List String) : String := ".".intercalate (m.map fun s => Python.safe (Ruby.snake s))

def py : Target where
  code := "py"; name := "Python"; imports := `Leanto.Backend.Python.PyText; lang := ``Leanto.Backend.Python.pyLang; ok := ``Leanto.Backend.Python.pyOK; suffix := `python
  trusted := [`Leanto.Backend.Check.Read, `Leanto.Backend.Python.PyRead, `Leanto.Backend.Dyn.Model, `Leanto.Backend.Python.PyModel, `Leanto.Backend.Python.PyRt]
  files _ m st roots := do
    let m := m.map (Python.safe ∘ Ruby.snake)
    let packages := (List.range m.length).map fun n => (path (m.take n ++ ["__init__.py"]), "")
    let (text, pub) ← Python.moduleText st roots (String.join (m.map fun _ => "."))
    let depImports : List String := st.deps.map fun (model, dm) =>
      let bm := (dm.components.map toString).map (Python.safe ∘ Ruby.snake)
      let fromPkg := m.dropLast
      let toPkg := bm.dropLast
      let common := ((fromPkg.zip toPkg).takeWhile fun p => p.1 == p.2).length
      let dots := String.ofList (List.replicate (fromPkg.length - common + 1) '.')
      let alias := "_" ++ Ruby.snake ((model.components.map toString).getLastD "B")
      let pkgpath := ".".intercalate (toPkg.drop common)
      s!"from {dots}{if pkgpath.isEmpty then "" else pkgpath} import {bm.getLastD "x"} as {alias}\n"
    let text := if depImports.isEmpty then text else
      let ls := text.splitOn "\n"
      let pos := (ls.findIdx? (fun l => l.startsWith "from __future__")).getD 0
      "\n".intercalate (ls.take pos ++ ["# The functions of other generated files are called behind those checks.", "# pyright: reportPrivateUsage=false"] ++
        (ls.drop pos).take 1 ++ depImports ++ ls.drop (pos + 1))
    return .of ([(path m ++ ".py", text), ("rt.py", LeantoFiles.Python.rt), ("py.typed", "")] ++ packages, pub.map fun (fn, name, passes) => { fn, name, passes })
  prove f := Python.proveText f.text f.cfg f.base f.st f.roots f.pubRoots f.pub (key := f.key) (deps := f.deps) (at_ := pyPath f.m) (look := f.look)
  names _ _ st roots pub := return namesOf (← Python.worldOf st roots) (Python.usedIn · (pub.map ("", ·)))
  refer _ _ dm := pyPath dm
  qualifier _ dep := "_" ++ Ruby.snake ((dep.model.components.map toString).getLastD "B") ++ "."
  coreName pub text := if has text s!"def _{Ruby.snake pub}_core(" then "_" ++ Ruby.snake pub ++ "_core"
    else if has text s!"def _{Ruby.snake pub}_unchecked(" then "_" ++ Ruby.snake pub ++ "_unchecked" else pub
  callNames plain := ["_" ++ Ruby.snake plain, plain]
  variantsNamed := true
  enumsNamed := false
  publicName := Python.safe
  typeName c := Python.typeName c.getString!
  -- (as a package: a module of its own called `enum` would be taken for Python's)
  compile := { outside := true, run := fun _ => [{ cmds := [("mypy", ["--strict", "generated"]), ("pyright", ["generated"])] }] }

end Leanto.Cli.Gen
