import Shelf
open Shelf.Rb Shelf.Names

def checks : List String := [loadTree "shelf",
  raw "N = Shelf::Names",
  chk "get" "N.get([5], 3)" (get [5] 3),
  chk "get?" "N.get?([5], 3)" (get? [5] 3),
  chk "get? hit" "N.get?([5], 0)" (get? [5] 0),
  chk "get!" "N.get!([5], 0)" (get! [5] 0),
  chk "get'" "N.get_prime([5], 3)" (get' [5] 3),
  chk "get_" "N.get_([5], 3)" (get_ [5] 3),
  chk "isValid?" "N.is_valid?(4)" (isValid? 4),
  chk "even" "N.even(4)" (even 4)]

#eval emit checks
