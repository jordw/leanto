import Shelf
open Shelf.Rb Shelf.Loops

def checks : List String := [loadTree "shelf",
  raw "L = Shelf::Loops",
  chk "forAdders 5" "L.for_adders(5)" (forAdders 5),
  chk "adderSum 100,000" "L.adder_sum(100_000)" (adderSum 100000),
  chk "mulsAt 5" "L.muls_at(5, 3)" (mulsAt 5 3),
  chk "mulSum 100,000" "L.mul_sum(100_000, 3)" (mulSum 100000 3)]

#eval emit checks
