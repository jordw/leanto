import Leanto.Cli.Gen.Linked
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
def tsLinks (o : Opts) (m : List String) (st : St) : MetaM Links := linksOf "ts" cleanModelAlias (tsImport o m) o st

def ts : Target where
  words := "rt" :: TypeScript.globals ++ TypeScript.reservedWords
  code := "ts"; oneExcept := false; name := "TypeScript"; imports := `Leanto.Backend.TypeScript.TextProof; lang := ``Leanto.Verification.jsLang; ok := ``Leanto.Verification.ToJS.jsOK; suffix := `typescript
  trusted := [`Leanto.Backend.Check.Code, `Leanto.Backend.TypeScript.TSSyntax, `Leanto.Backend.TypeScript.TSFile, `Leanto.Backend.TypeScript.Model,
    `Leanto.Backend.TypeScript.RtTree, `Leanto.Backend.TypeScript.Runtime, `LeantoFiles.TypeScript]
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
