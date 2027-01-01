import LeantoFiles.Java
import Leanto.Cli.Gen.Target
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

def java : Target where
  code := "java"; name := "Java"; imports := `Leanto.Backend.Java.JavaText; lang := ``Leanto.Backend.Java.javaLang; ok := ``Leanto.Backend.Java.javaOK; suffix := `java
  trusted := [`Leanto.Backend.Check.Read, `Leanto.Backend.Java.JavaRead, `Leanto.Backend.Dyn.Model, `Leanto.Backend.Java.JavaModel, `Leanto.Backend.Java.JavaRt]; params := .plain
  noModule o _ :=
    if o.javaPackage.any fun p => p.isEmpty || p.front.isDigit || !(p.all fun c => c.isAlphanum || c == '_') || Java.safe p == p ++ "_" then
      some s!"--package {".".intercalate o.javaPackage}: a Java package's name is of names between single dots, none of them a word of Java's, as in com.example.logic" else none
  files o m st roots := do
    let (package, outer) := javaPath o m
    let (text, pub) ← Java.moduleText st roots outer (".".intercalate package)
    return .of ([(path (package ++ [outer]) ++ ".java", text), ("leanto/Rt.java", LeantoFiles.Java.rt)], pub.map fun (fn, name, passes) => { fn, name, passes })
  prove f := Java.proveText f.text f.cfg f.base f.st f.roots f.pubRoots f.pub (key := f.key) (deps := f.deps) (at_ := javaClass f.o f.m) (look := f.look)
  names o m st roots pub := return namesOf (← Java.worldOf st roots (javaPath o m).2) (Java.usedIn · (pub.map ("", ·)))
  refer o _ dm := javaClass o dm
  qualifier o dep := javaClass o (dep.module.components.map toString) ++ "."
  ownPath o m := (javaPath o m).2 ++ "."
  coreName pub text := if has text s!"{pub}Unchecked(" then pub ++ "Unchecked" else pub
  publicName := Java.safe
  typeName c := Java.typeName c.getString!
  compile := { run := fun ps => [{ cmds := [("javac", ["--release", "21", "-d", "classes"] ++ ps.filter (·.endsWith ".java"))] }] }
  usage := "[--package <a.b>]"
  option
    | "--package" :: p :: r, o => some ({ o with javaPackage := p.splitOn "." }, r)
    | _, _ => none

end Leanto.Cli.Gen
