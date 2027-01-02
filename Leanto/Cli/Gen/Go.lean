import Leanto.Cli.Gen.Linked
import Leanto.Backend.Go.GoText
import Leanto.Backend.Ruby.RbText

/-! `leanto gen --to go` -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- The package that the file of the module `m` is. -/
def goPackage (o : Opts) (m : List String) : String := s!"{o.goModule}/{path (m.map fun s => s.toLower.replace "_" "")}"

/-- How a file names what is in those of other models. -/
def goLinks (o : Opts) (st : St) : MetaM Links := linksOf "go" (fun s => Ruby.snake s ++ "api") (goPackage o) o st

def go : Target where
  code := "go"; name := "Go"; imports := `Leanto.Backend.Go.GoText; forms := false; boxesOptions := false; lang := ``Leanto.Backend.Go.goLang; ok := ``Leanto.Backend.Go.goOK; suffix := `golang; cfg := Go.cfgOf; cfgKey := `go
  trusted := [`Leanto.Backend.Check.Code, `Leanto.Backend.Go.GoSyntax, `Leanto.Backend.Go.GoAst, `Leanto.Backend.Go.GoModel, `Leanto.Backend.Go.GoRtTree, `Leanto.Backend.Go.GoRt]; params := .unused
  noModule o m :=
    let parts := o.goModule.splitOn "/"
    if parts.any fun p => p.isEmpty || !(p.all fun (c : Char) => c.isAlphanum || ['-', '.', '_', '~'].contains c) then
      some s!"--module {o.goModule}: a Go module's path is of ASCII letters, digits and - . _ ~, between single slashes, as in example.com/shop/logic"
    else if let some x := beyondAscii m then some s!"its Go package's path would have «{x}» in it, and Go imports only paths of ASCII: rename the module"
    else if m.map (fun s => s.toLower.replace "_" "") == ["rt"] then some "its Go package would be rt, which is leanto's own: rename the module" else none
  files o m st roots := do
    let m := m.map fun s => s.toLower.replace "_" ""
    let p := m.getLastD "x"
    let p := if Go.reserved.contains p || p == "main" || p == "rt" then p ++ "_" else p
    let (file, pub) ← Go.moduleText st roots p o.goModule (L := ← goLinks o st)
    return { files := (path (m ++ [p]) ++ ".go", file.text) :: Go.rtFiles.map (fun (n, t) => ("rt/" ++ n, t)) ++
      if o.noGoMod then [] else [("go.mod", s!"module {o.goModule}\n\ngo 1.24\n")], pub := pub.map fun (fn, name, passes) => { fn, name, passes }, source := .go file }
  prove f := do
    let .go file := f.source | throwError "no tree of the file"
    Go.proveFile file f.cfg f.base f.st f.roots f.pubRoots f.pub (key := f.key) (deps := f.deps) (runtime := f.o.goModule ++ "/rt") (look := f.look) (L := ← goLinks f.o f.st)
  leavesOutTwins := true
  stack := { checks := fun _ => pure true, endsProcess := true }
  names o _ st roots _ := return namesOf (← Go.worldOf st roots (← goLinks o st)) (·.used)
  refer o _ dm := goPackage o dm
  imported o _ dm := goPackage o dm
  qualifier _ dep := Ruby.snake ((dep.model.components.map toString).getLastD "B") ++ "api."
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
