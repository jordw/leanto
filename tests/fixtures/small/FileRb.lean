import Leanto.Backend.Ruby.RbText
import Leanto.Frontend.TwinRun
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.Unions
import Examples.Cart
import Examples.Consent
import Examples.Money
/-!
# Theorems about whole Ruby files

As FileGo.lean: the kernel proves of the text of the file that has `f` and `g` that a call of each, under the name that the host
calls, gives what Lean gives. And a file that was changed is refused.
-/
open Lean Meta Elab Command Term Leanto.Frontend Leanto.Backend.Ruby

namespace Small.FileRb

elab "#file_rb " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let base := roots.head! ++ `rbFile
  let (st, all) ← HostTwin.translateWith base roots true
  let (text, pub) ← moduleTexts st roots "Shop::Api"
  let pub := pub.map fun (f, n) => (f.name, n)
  proveAll base st false
  let cfg := Leanto.Backend.TypeScript.cfgOf st
  let (thms, bad) ← proveText text cfg base st all roots pub
  unless bad.isEmpty && thms.length == all.length do throwError "{thms.length} of {all.length}; not covered: {bad}\n{text}"

  let code (t : String) := (t.splitOn "\n").filter fun l => !l.trimAsciiStart.toString.startsWith "#"
  let whole := text
  let refused (what text : String) : TermElabM Unit := do
    -- (a change of a comment is none)
    if code text == code whole && !what.startsWith "a " || text == whole then return
    -- (nothing of `changed` is declared: to get as far as the kernel is to be taken)
    let taken ← try pure (← proveText text cfg (base ++ `changed) st all roots pub).2.isEmpty catch _ => pure true
    if taken then throwError "taken: {what}\n{text}"
  let ls := text.splitOn "\n"
  let before (l : String) (more : List String) : String := "\n".intercalate ((ls.takeWhile (· != l)) ++ more ++ ls.dropWhile (· != l))
  -- code that runs when the file is loaded, wherever it is
  refused "a stray line" (text ++ "x = 1\n")
  refused "code first" ("puts 1\n" ++ text)
  refused "code at the file's end" (text ++ "at_exit { exit }\n")
  refused "code in the module" (before "    class << self" ["    puts 1"])
  refused "code among the methods" (before "  end" ["    puts 1"])
  refused "another constant" (before "    class << self" ["    Integer = 1"])
  refused "a word to the reader of the file" ("# coding: latin-1\n" ++ text)
  refused "a carriage return" (text ++ "# \rx = 1\n")
  refused "the file's end first" (before "    class << self" ["__END__"])
  refused "a comment of many lines" (before "    class << self" ["=begin"])
  refused "another runtime" (text.replace "require_relative \"rt\"" "require_relative \"../rt\"")
  refused "one file more" (text.replace "require_relative \"rt\"" "require_relative \"rt\"\nrequire_relative \"other\"")
  refused "no runtime" (text.replace "require_relative \"rt\"" "")
  refused "another Rt" (text.replace "Rt = Leanto::Rt" "Rt = Other::Rt")
  refused "no method" "require_relative \"rt\"\n"
  refused "a method that isn't the program's" (text.replace "    class << self\n" "    class << self\n      def other(x) = x\n\n")
  refused "a private method" (text.replace "    class << self\n" "    class << self\n      private\n\n")
  refused "the methods twice" (before "    class << self" ((ls.dropWhile (· != "    class << self")).takeWhile (· != "    end") ++ ["    end"]))
  if (text.splitOn "    class ").length > 2 then
    refused "a field more" (text.replace "attr_reader :" "attr_reader :more, :")
    refused "a field that is another" (text.replace "        @" "        @x")
    refused "a class of another kind" (text.replace "< Rt::Record" "< Record")
    refused "a class of another module" (text.replace "        include " "        extend ")
    refused "a class that changes what it is given" (text.replace "      def initialize(" "      def self.new(")
    refused "a class called Rt" (text.replace "    class << self\n" "    class Rt < Rt::Record\n    end\n\n    class << self\n")
  -- one operator or number for another, wherever there is one
  for (a, b) in [(" + ", " - "), (" < ", " <= "), (" > ", " >= "), ("[0]", "[1]"), (".nil?", ".is_a?(Rt::Cons)"), ("return ", "x_ = "), (" || ", " && "), (" == ", " != "), (" ? ", " ? 1 : "), (".call(", ".("), ("when ", "when 1, "), ("else", "when 1"),
      (" unless ", " if "), ("Rt.nat(", "Rt.int("), (" = Rt.", " = 1 + Rt."), (".with(", ".dup.with("), ("next", "break")] do
    let ps := text.splitOn a
    for i in [1:ps.length] do refused s!"{a} as {b}" (a.intercalate (ps.take i) ++ b ++ a.intercalate (ps.drop i))

#file_rb Examples.Cart.subtotal Examples.Cart.tierPct
#file_rb Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.ifOrder
#file_rb Examples.Money.splitCharge
#file_rb Small.Fixtures.Unions.cmdSize Small.Fixtures.Unions.cmdTotal

end Small.FileRb
