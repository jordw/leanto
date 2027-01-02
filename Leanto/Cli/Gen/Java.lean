import Leanto.Cli.Gen.Linked
import Leanto.Backend.Java.JavaText

/-! `leanto gen --to java` -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- A Java file's package and its class. What all models share is beside the runtime, whatever `--package` says. -/
def javaPath (o : Opts) (m : List String) : List String × String :=
  if m == ["Leanto", "Result"] then (["leanto"], "Result") else
  let package := o.javaPackage ++ m.dropLast.map fun s => Java.safe s.toLower
  (if package.isEmpty then ["gen"] else package, Java.typeName (m.getLastD "Generated"))
def javaClass (o : Opts) (m : List String) : String := let (p, c) := javaPath o m; ".".intercalate (p ++ [c])

/-- How the file of the module `m` names what is in those of other models: by their classes. -/
def javaLinks (o : Opts) (st : St) : MetaM Links := linksOf "java" id (javaClass o) o st (whole := some ".")

def java : Target where
  links := true
  code := "java"; name := "Java"; imports := `Leanto.Backend.Java.JavaText; lang := ``Leanto.Backend.Java.javaLang; ok := ``Leanto.Backend.Java.javaOK; suffix := `java
  trusted := [`Leanto.Backend.Check.Read, `Leanto.Backend.Java.JavaAst, `Leanto.Backend.Java.JavaFile, `Leanto.Backend.Java.JavaRead, `Leanto.Backend.Dyn.Model, `Leanto.Backend.Java.JavaModel, `Leanto.Backend.Java.JavaRtTree, `Leanto.Backend.Java.JavaRt]; params := .plain
  noModule o _ :=
    if o.javaPackage.any fun p => p.isEmpty || p.front.isDigit || !(p.all fun c => c.isAlphanum || c == '_') || Java.safe p == p ++ "_" then
      some s!"--package {".".intercalate o.javaPackage}: a Java package's name is of names between single dots, none of them a word of Java's, as in com.example.logic" else none
  files o m st roots := do
    let (package, outer) := javaPath o m
    let (file, pub) ← Java.moduleText st roots outer (".".intercalate package) (L := ← javaLinks o st)
    return {
      files := [(path (package ++ [outer]) ++ ".java", file.text), ("leanto/Rt.java", Java.Rt.rtText)]
      pub := pub.map fun (fn, name, passes) => { fn, name, passes }, source := .java file }
  prove f := do
    let .java file := f.source | throwError "no tree of the file"
    Java.proveFile file f.cfg f.base f.st f.roots f.pubRoots f.pub (key := f.key) (deps := f.deps) (at_ := javaClass f.o f.m) (look := f.look) (L := ← javaLinks f.o f.st)
  names o m st roots pub := return namesOf (← Java.worldOf st roots (javaPath o m).2 (← javaLinks o st)) (Java.usedIn · (pub.map ("", ·)))
  refer o _ dm := javaClass o dm
  qualifier o dep := javaClass o (dep.module.components.map toString) ++ "."
  coreName pub text := if has text s!"{pub}Unchecked(" then pub ++ "Unchecked" else pub
  publicName := Java.safe
  typeName c := Java.typeName c.getString!
  compile := { run := fun ps => [{ cmds := [("javac", ["--release", "21", "-d", "classes"] ++ ps.filter (·.endsWith ".java"))] }] }
  usage := "[--package <a.b>]"
  option
    | "--package" :: p :: r, o => some ({ o with javaPackage := p.splitOn "." }, r)
    | _, _ => none

end Leanto.Cli.Gen
