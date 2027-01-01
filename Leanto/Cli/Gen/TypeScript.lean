import Leanto.Cli.Gen.Files
import Leanto.Backend.TypeScript.TextProof
import Leanto.Backend.TypeScript.Runtime

/-! `leanto gen --to ts` -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

def tsExt (o : Opts) : String := match o.tsImports with | "js" => ".js" | "bare" => "" | _ => ".ts"
/-- How the TypeScript file of the module `m` names the runtime. -/
def tsRt (o : Opts) (m : List String) : String := (if m.length > 1 then up m else "./") ++ "rt" ++ tsExt o
/-- How the TypeScript file of the module `m` names that of `dm`. -/
def tsImport (o : Opts) (m dm : List String) : String := relParts m.dropLast (dm.dropLast ++ [dm.getLastD "x" ++ tsExt o])

/-- How the file of the module `m` names what is in those of other models. -/
def tsLinks (o : Opts) (m : List String) (st : St) : MetaM TypeScript.Links := do
  let files := (o.deps.map fun d => (d.model, d.module)) ++ (closure o.cross).map (fun b => (b.model, b.module))
  let files := (files.eraseDups.foldl (init := []) fun (out : List (Name × String × String)) (model, dm) =>
    let base := cleanModelAlias ((model.components.map toString).getLastD "B")
    -- (two models can have the same last name)
    let used := out.map (·.2.1)
    let alias := ((base :: (List.range (used.length + 1)).map fun i => s!"{base}{i + 2}").find? (!used.contains ·)).getD base
    if out.any (·.1 == dm) then out else out ++ [(dm, alias, tsImport o m (dm.components.map toString))])
  let mut fns := []
  for d in o.deps do
    let some (_, alias, _) := files.find? (·.1 == d.module) | continue
    for op in d.ops do
      let some f := st.plain.find? op | continue
      let some n := ((closure o.cross).find? (·.module == d.module)).bind fun b => (b.namesIn "ts").fns.lookup op |
        throwError "{op}: {d.module}'s file has no function for it"
      fns := fns ++ [(f, s!"{alias}.{n}")]
  let types ← st.omitTypes.filterMapM fun c => do
    let some (_, alias, _) := (st.homes.lookup c).bind fun m => files.find? (·.1 == m) | return none
    return some (c, alias)
  return { fns, types, imports := files.map (·.2) }

def ts : Target where
  links := true
  words := "rt" :: TypeScript.globals ++ TypeScript.reservedWords
  code := "ts"; oneExcept := false; name := "TypeScript"; imports := `Leanto.Backend.TypeScript.TextProof; lang := ``Leanto.Verification.jsLang; ok := ``Leanto.Verification.ToJS.jsOK; suffix := `typescript
  trusted := [`Leanto.Backend.Check.Read, `Leanto.Backend.TypeScript.TSRead, `Leanto.Backend.TypeScript.Model]
  files o m st roots := do
    let rt := tsRt o m
    let (file, pub) ← TypeScript.moduleText st roots rt (L := ← tsLinks o m st)
    return { files := [(path m ++ ".ts", file.text), ("rt.ts", TypeScript.rtText)], pub := pub.map fun (fn, name, passes) => { fn, name, passes }, source := .ts file }
  prove f := do
    let .ts file := f.source | throwError "no tree of the file"
    TypeScript.proveFile file f.cfg f.base f.st f.roots f.pubRoots (key := f.key) (deps := f.deps) (rt := tsRt f.o f.m) (look := f.look)
  names _ _ st roots _ := return (TypeScript.fileNames st roots, [])
  refer := tsImport
  qualifier _ dep := cleanModelAlias ((dep.model.components.map toString).getLastD "B") ++ "."
  coreName pub text := if has text s!"function {pub}Core(" then pub ++ "Core" else pub
  publicName := id
  stack := { checks := (·.anyM Deep.inOthers) }
  typeName := TypeScript.dataTypeName
  compile :=
    { run := fun _ => [{ cmds := [("tsc", ["-p", "."])] }]
      beside := fun o =>
        let how := if o.tsImports == "bare" then ("esnext", "bundler") else ("nodenext", "nodenext")
        [("package.json", "{\"type\": \"module\"}\n"), ("tsconfig.json", "{\"compilerOptions\": {\"target\": \"es2022\", " ++
          s!"\"module\": \"{how.1}\", \"moduleResolution\": \"{how.2}\", \"strict\": true, \"noEmit\": true, \"allowImportingTsExtensions\": true, \"types\": []" ++ "}, \"include\": [\"**/*.ts\"]}\n")] }
  usage := "[--ts-imports ts|js|bare]"
  option
    | "--ts-imports" :: v :: r, o => if ["ts", "js", "bare"].contains v then some ({ o with tsImports := v }, r) else none
    | _, _ => none

end Leanto.Cli.Gen
