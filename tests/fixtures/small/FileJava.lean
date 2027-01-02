import Leanto.Backend.Java.JavaText
import Leanto.Frontend.TwinRun
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.Unions
import Examples.Cart
import Examples.Consent
import Examples.Money
import tests.fixtures.small.MutateJava
/-!
# Theorems about whole Java files

As FileGo.lean: the kernel proves of the file that has `f` and `g` that a call of each, under the name that the host calls, gives what Lean
gives. And a file that was changed is refused.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Java

namespace Small.FileJava
open Ast (Item Ty S E)

/-- Without the checks that refuse what the host passes in. -/
partial def bare : Item → Item
  | .method m => .method { m with body := javaBare m.body }
  | .ctor _ mods n ps b => .ctor [] mods n ps (javaBare b)
  | .record doc mods n gs fs of has => .record doc mods n gs fs of (has.map bare)
  | .union doc n gs has => .union doc n gs (has.map bare)
  | i => i
/-- With one thing changed. -/
partial def changed : Item → List (String × Item)
  | .method m => (javaMutants m).map fun (w, h) => (s!"{m.name}: {w}", .method h)
  | .field doc mods t x e => (x, .field doc mods t (x ++ "_x") e) :: e.toList.flatMap fun e => (javaE e).map fun (w, e) => (s!"{x}: {w}", .field doc mods t x (some e))
  | .ctor notes mods n ps b => (javaBody b).map fun (w, b) => (s!"{n}: {w}", .ctor notes mods n ps b)
  -- (a constant that the code has and the enum doesn't is javac's to refuse)
  | .enum .. => []
  | .record doc mods n gs fs of has => (n, .record doc mods (n ++ "X") gs fs of has) :: (oneOf changed has).map (fun (w, has) => (w, .record doc mods n gs fs of has)) ++
      (fewer "component" fs).map fun (w, fs) => (s!"{n}: {w}", .record doc mods n gs fs of has)
  | .union doc n gs has => (n, .union doc (n ++ "X") gs has) :: (oneOf changed has ++ (List.range has.length).map fun i => (s!"record {i} left out", has.eraseIdx i)).map fun (w, has) => (w, .union doc n gs has)
  | .cls .. => []

elab "#file_java " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let base := roots.head! ++ `javaFile
  let (st, all) ← HostTwin.translateWith base roots true
  let (file, pub) ← moduleText st roots "Api" (package := "shop")
  let pub := pub.map fun (f, n, _) => (f, n)
  proveAll base st false
  let cfg := Leanto.Backend.cfgOf st
  let (thms, bad) ← proveFile file cfg base st all roots pub (at_ := "shop.Api")
  unless bad.isEmpty && thms.length == all.length do throwError "{thms.length} of {all.length}; not covered: {bad}\n{file.text}"
  let taken (f : Ast.File) : TermElabM Bool := return (← proveFile f cfg (base ++ `changed) st all roots pub (at_ := "shop.Api") (look := true)).2.isEmpty
  let refused (what : String) (f : Ast.File) : TermElabM Unit := do if ← taken f then throwError "taken: {what}\n{f.text}"
  let more (i : Item) : Ast.File := { file with has := file.has ++ [i] }
  let bool : Ty := .name "boolean"
  let fn (n : String) (b : List S) : Ast.Method := { mods := "private static", gives := bool, name := n, params := [("x", bool)], body := b }
  -- what is no part of the program, names that are Java's or none, another runtime, and no method
  refused "a field" (more (.field [] "private static" (.name "int") "x" (some (.int 1))))
  refused "a field that is no number" (more (.field [] "private static final" (.name "BigInteger") "X" (some (.call (.id "other") []))))
  refused "a class" (more (.cls [] "public static final class" "Other" [] none [] []))
  refused "a constructor" (more (.ctor [] "public" "Api" (some []) []))
  refused "another package" { file with package := "other" }
  refused "a package that is code" { file with package := "shop; import other.Rt" }
  refused "another class's name" { file with name := "Other" }
  refused "another runtime" { file with imports := file.imports.map fun i => if i == "leanto.Rt" then "other.Rt" else i }
  refused "no runtime" { file with imports := file.imports.filter (· != "leanto.Rt") }
  refused "one import more" { file with imports := file.imports ++ ["other.Other"] }
  refused "no method" { file with has := [] }
  refused "a method that isn't the program's" (more (.method (fn "other" [.ret (.id "x")])))
  refused "a method with a form that the model has no word for" (more (.method (fn "other" [.forS bool "y" (.id "x") []])))
  refused "a method with types of its own" (more (.method { fn "other" [.ret (.id "x")] with generics := ["A"] }))
  refused "a method twice" { file with has := file.has ++ file.has.filter (· matches .method _) }
  refused "a private method" { file with has := file.has.map fun | .method m => .method { m with mods := "private static" } | i => i }
  refused "a type of a known name" (more (.record [] "public record" "Rt" [] [("x", bool)] [] []))
  refused "a type twice" { file with has := file.has ++ [.enum [] "Same" ["A"], .enum [] "Same" ["B"]] }
  refused "a name that is code" (more (.enum [] "T { A } class X" ["A"]))
  refused "a name of Java's" (more (.enum [] "T" ["class"]))
  refused "a comment that ends" (more (.enum ["a\nb"] "T" ["A"]))
  if (Ast.File.text { file with doc := ["*/ class X {} /*", "\\u002a/"] }).splitOn "*/" |>.length |> (· != (file.text.splitOn "*/").length + 1) then throwError "a comment that ends in its words"
  -- one thing for another, wherever there is one; but what a refused argument is told isn't what the theorems are about, nor is a check that
  -- is left out
  let text (f : Ast.File) : String := Ast.File.text { f with has := f.has.map bare }
  let mut n : Nat := 0
  for (x, i) in file.has.zipIdx do
    for (w, y) in changed x do
      let f := { file with has := file.has.set i y }
      if ← taken f then (unless text f == text file do refused w f) else n := n + 1
  if n < 20 then throwError m!"only {n} refused"

#file_java Examples.Cart.subtotal Examples.Cart.tierPct
#file_java Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.ifOrder
#file_java Examples.Money.splitCharge
#file_java Small.Fixtures.Unions.cmdSize Small.Fixtures.Unions.cmdTotal

end Small.FileJava
