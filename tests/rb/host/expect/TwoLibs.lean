import Shelf
import Other
open Shelf.Rb

-- Two generated libraries in one process (finding #3 of audit/rb/REPORT.md):
-- each ships its own runtime.rb; values made before the second one loads
-- keep working, and each library has its own Lean helpers (`X::LeanLib`).
def checks : List String := [
  loadTree "other",
  raw "$early = Other.parse(\"42\")",
  raw "$early_some = Other.deep(0)",
  chk "isOk before" "Other.is_ok($early)" (Other.isOk (Other.parse "42")),
  loadTree "shelf",
  chk "isOk after" "Other.is_ok($early)" (Other.isOk (Other.parse "42")),
  chk "early" "$early" (Other.parse "42"),
  chk "deep" "$early_some" (Other.deep 0),
  chk "parse" "Other.parse(\"x\")" (Other.parse "x"),
  chk "firstWord" "Other.first_word(\"ab cd\")" (Other.firstWord "ab cd"),
  chk "maybe" "Shelf::Consts.maybe(1)" (Shelf.Consts.maybe 1),
  chk "strBuild" "Shelf::Consts.str_build(4)" (Shelf.Consts.strBuild 4),
  chk "except codec" "Leanto::Rt.except_codec(Leanto::Rt.string_codec, Leanto::Rt.nat_codec).encode($early)"
    (Leanto.EncodeJson.encodeJson (Other.parse "42")),
  chk "lean helpers apart" "Shelf::LeanLib.equal?(Other::LeanLib)" false,
  -- a runtime.rb that differs from the one loaded is refused
  raw "require \"tmpdir\"",
  raises "another runtime" "LoadError" ("Dir.mktmpdir { |d| f = File.join(d, \"runtime.rb\"); " ++
    "File.write(f, File.read(File.join(__dir__, \"../../../gen/other/runtime.rb\")) + \"# changed\\n\"); load f }")]

#eval emit checks
