import Shelf
open Shelf.Rb Shelf.Clash

def checks : List String := [
  -- the entry file alone loads every module
  raw "require_relative \"../../../gen/shelf/shelf\"",
  raw "C = Shelf::Clash",
  chk "countBelow" "C.count_below([1, 5, -2], 3)" (countBelow [1, 5, -2] 3),
  chk "CountBelow" "C.CountBelow([1, 5, -2], 3)" (CountBelow [1, 5, -2] 3),
  chk "count_below?" "C.count_below?([])" (count_below? []),
  chk "doubled" "C.doubled(4)" (doubled 4),
  chk "another module, loaded by the entry" "Shelf::Loops.for_adders(3)" (Shelf.Loops.forAdders 3),
  -- the module's methods are its @[leanto] functions (and codecs); the
  -- others are in LeanImpl
  raw "chk(\"public methods\", -> { C.singleton_methods.sort }, %i[CountBelow count_below count_below? doubled])",
  raw "chk(\"helper is internal\", -> { C::LeanImpl.respond_to?(:helper, true) && !C.respond_to?(:helper, true) }, true)"]

#eval emit checks
