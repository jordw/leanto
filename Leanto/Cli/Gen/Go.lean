import LeantoFiles.Go
import Leanto.Cli.Gen.Target
import Leanto.Backend.Go.GoText
import Leanto.Backend.Ruby.RbText

/-! `leanto gen --to go` -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- The package that the file of the module `m` is. -/
def goPackage (o : Opts) (m : List String) : String := s!"{o.goModule}/{path (m.map fun s => s.toLower.replace "_" "")}"

def go : Target where
  code := "go"; name := "Go"; imports := `Leanto.Backend.Go.GoText; forms := false; boxesOptions := false; lang := ``Leanto.Backend.Go.goLang; ok := ``Leanto.Backend.Go.goOK; suffix := `golang; cfg := Go.cfgOf; cfgKey := `go
  trusted := [`Leanto.Backend.Check.Read, `Leanto.Backend.Go.GoRead, `Leanto.Backend.Go.GoModel, `Leanto.Backend.Go.GoRt]; params := .unused
  noModule o m :=
    let parts := o.goModule.splitOn "/"
    if parts.any fun p => p.isEmpty || !(p.all fun (c : Char) => c.isAlphanum || ['-', '.', '_', '~'].contains c) then
      some s!"--module {o.goModule}: a Go module's path is of ASCII letters, digits and - . _ ~, between single slashes, as in example.com/shop/logic"
    else if m.map (fun s => s.toLower.replace "_" "") == ["rt"] then some "its Go package would be rt, which is leanto's own: rename the module" else none
  files o m st roots := do
    let m := m.map fun s => s.toLower.replace "_" ""
    let p := m.getLastD "x"
    let p := if Go.reserved.contains p || p == "main" || p == "rt" then p ++ "_" else p
    let (text, pub) ← Go.moduleText st roots p o.goModule
    let depImports : List String := st.deps.map fun (model, dm) =>
      let alias := Ruby.snake ((model.components.map toString).getLastD "B") ++ "api"
      s!"import {alias} \"{goPackage o (dm.components.map toString)}\""
    let text := if depImports.isEmpty then text else
      let ls := text.splitOn "\n"
      let idx := (ls.findIdx? fun l => l.startsWith "package ").getD 0
      "\n".intercalate (ls.take (idx + 1) ++ [""] ++ depImports ++ ls.drop (idx + 1))
    return .of ([(path (m ++ [p]) ++ ".go", text), ("rt/rt.go", LeantoFiles.Go.rt),
      ("rt/num.go", LeantoFiles.Go.num), ("rt/chars.go", LeantoFiles.Go.chars)] ++
      if o.noGoMod then [] else [("go.mod", s!"module {o.goModule}\n\ngo 1.24\n")], pub.map fun (fn, name, passes) => { fn, name, passes })
  prove f := Go.proveText f.text f.cfg f.base f.st f.roots f.pubRoots f.pub (key := f.key) (deps := f.deps) (runtime := f.o.goModule ++ "/rt") (look := f.look)
  leavesOutTwins := true
  stack := { checks := fun _ => pure true, endsProcess := true }
  names _ _ st roots _ := return namesOf (← Go.worldOf st roots) (·.used)
  refer o _ dm := goPackage o dm
  qualifier _ dep := Ruby.snake ((dep.model.components.map toString).getLastD "B") ++ "api."
  coreName pub text := if has text s!"func {pub}Core(" then pub ++ "Core" else pub
  callNames plain := [Go.uncap (Go.camel plain), plain]
  variantsNamed := true
  publicName := Go.exported
  typeName c := Go.exported c.getString!
  usage := "[--module <path>] [--no-go-mod]"
  compile :=
    { run := fun _ => [{ cmds := [("go", ["vet", "./..."])] }]
      beside := fun o => if o.noGoMod then [("go.mod", s!"module {o.goModule}\n\ngo 1.24\n")] else [] }
  option
    | "--module" :: m :: r, o => some ({ o with goModule := m }, r)
    | "--no-go-mod" :: r, o => some ({ o with noGoMod := true }, r)
    | _, _ => none

end Leanto.Cli.Gen
