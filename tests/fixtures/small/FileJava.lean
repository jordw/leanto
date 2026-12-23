import Leanto.Backend.Java.JavaText
import Leanto.Frontend.TwinRun
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.Unions
import Examples.Cart
import Examples.Consent
import Examples.Money
/-!
# Theorems about whole Java files

As FileGo.lean: the kernel proves of the text of the file that has `f` and `g` that a call of each, under the name that the host
calls, gives what Lean gives. And a file that was changed is refused.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Java

namespace Small.FileJava

elab "#file_java " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let base := roots.head! ++ `javaFile
  let (st, all) ← HostTwin.translateWith base roots true
  let (text, pub) ← moduleText st roots "Api" (package := "shop")
  let pub := pub.map fun (f, n, _) => (f, n)
  proveAll base st false
  let cfg := Leanto.Backend.TypeScript.cfgOf st
  let (thms, bad) ← proveText text cfg base st all roots pub (at_ := "shop.Api")
  unless bad.isEmpty && thms.length == all.length do throwError "{thms.length} of {all.length}; not covered: {bad}\n{text}"

  let code (t : String) := (t.splitOn "\n").filter fun l => !["/", "*"].any (l.trimAsciiStart.toString.startsWith ·)
  let whole := text
  let refused (what text : String) : TermElabM Unit := do
    -- (a change of a comment is none)
    if code text == code whole && !what.startsWith "a " || text == whole then return
    -- (nothing of `changed` is declared: to get as far as the kernel is to be taken)
    let taken ← try pure (← proveText text cfg (base ++ `changed) st all roots pub (at_ := "shop.Api")).2.isEmpty catch _ => pure true
    if taken then throwError "taken: {what}\n{text}"
  let class_ := "public final class Api {"
  -- what is no part of the program
  refused "a stray line" (text ++ "int x = 1;\n")
  refused "another class" (text ++ "class Other {}\n")
  refused "code of the class" (text.replace class_ (class_ ++ "\n  static { System.exit(1); }"))
  refused "a field" (text.replace class_ (class_ ++ "\n  private static int x = 1;"))
  refused "another package" (text.replace "package shop;" "package other;")
  refused "another class's name" (text.replace class_ "public final class Other {")
  refused "a class of another kind" (text.replace class_ "public final class Api extends Other {")
  refused "another runtime" (text.replace "import leanto.Rt;" "import other.Rt;")
  if (text.splitOn "Rt.").length > 2 then refused "no runtime" (text.replace "import leanto.Rt;" "")
  if (text.splitOn "BigInteger").length > 2 then refused "a BigInteger of the package's own" (text.replace "import java.math.BigInteger;" "")
  refused "one import more" (text.replace "import leanto.Rt;" "import leanto.Rt;\nimport other.*;")
  refused "no method" "package shop;\n\npublic final class Api {\n  private Api() {}\n}\n"
  refused "a method that isn't the program's" (text.replace class_ (class_ ++ "\n  private static boolean other(boolean x) { return x; }"))
  refused "a method twice" (text.replace class_ (class_ ++ "\n  private static boolean other(boolean x) { return x; }\n  private static boolean other(boolean x) { return x; }"))
  refused "a private method" ((text.replace "  public static " "  private static "))
  refused "a comment that ends in its words" (text.replace class_ ("/* \\u002a/ */ " ++ class_))
  refused "a line that ends in its words" (text.replace class_ ("// \\u000a import other.Rt;\n" ++ class_))
  if (text.splitOn "record ").length > 1 then
    refused "a type that is another" (text.replace class_ (class_ ++ "\n  public record Rt(boolean x) {}"))
    refused "a type twice" (text.replace class_ (class_ ++ "\n  public enum Shape { A }\n  public enum Shape { B }"))
    if let h :: r :: rest := text.splitOn "record " then
      let name := (r.takeWhile (· != '(')).toString
      refused "a record that has a component more" ("record ".intercalate ((h ++ "record " ++ name ++ "(boolean more" ++ (if (r.drop (name.length + 1)).front == ')' then "" else ", ") ++ (r.drop (name.length + 1)).toString) :: rest))
  -- one operator or number for another, wherever there is one
  for (a, b) in [(" + ", " - "), (" < ", " <= "), (" > ", " >= "), (".head()", ".tail()"), (".add(", ".multiply("), ("BigInteger.ONE", "BigInteger.TWO"), ("return ", "x_ = "), (" || ", " && "), (" == ", " != "), (" ? ", " ? null : "), ("case ", "case Other, "), ("else", "else if (true)"),
      ("natSub(", "natDiv("), (" = ", " = (Object) "), ("continue", "break"), ("while (true)", "while (false)"), ("get(0)", "get(1)"), ("valueOf(", "valueOf(1 + ")] do
    let ps := text.splitOn a
    for i in [1:ps.length] do refused s!"{a} as {b}" (a.intercalate (ps.take i) ++ b ++ a.intercalate (ps.drop i))

#file_java Examples.Cart.subtotal Examples.Cart.tierPct
#file_java Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.ifOrder
#file_java Examples.Money.splitCharge
#file_java Small.Fixtures.Unions.cmdSize Small.Fixtures.Unions.cmdTotal

end Small.FileJava
