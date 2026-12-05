import Shelf
open Shelf.Rb Shelf.Consts

-- Lean names that are Ruby constants (finding #2 of audit/rb/REPORT.md)
def checks : List String := [
  loadTree "shelf",
  chk "useBoth" "Shelf::Consts.use_both(Shelf::Consts::Leanto.new(n: 5), Shelf::Consts::Shelf.new(v: 2))"
    (useBoth ⟨5⟩ ⟨2⟩),
  chk "strBuild" "Shelf::Consts.str_build(12)" (strBuild 12),
  chk "maybe 0" "Shelf::Consts.maybe(0)" (maybe 0),
  chk "maybe 1" "Shelf::Consts.maybe(1)" (maybe 1),
  chk "letters" "Shelf::Consts.letters(3)" (letters 3),
  chk "leanto codec" "Shelf::Consts.leanto_codec.encode(Shelf::Consts::Leanto.new(n: 3))"
    (_root_.Leanto.EncodeJson.encodeJson (⟨3⟩ : Leanto)),
  chk "String.build" "Shelf::String.build(30)" (Shelf.String.build 30),
  chk "String.reps" "Shelf::String.reps(3)" (Shelf.String.reps 3),
  chk "Array.one" "Shelf::Array.one" Shelf.Array.one]

#eval emit checks
