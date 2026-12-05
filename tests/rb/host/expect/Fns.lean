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
  chk "even" "N.even(4)" (even 4),
  chk "singletonMethodAdded" "N.singleton_method_added_(1)" (singletonMethodAdded 1),
  chk "privateClassMethod" "N.private_class_method_(1)" (privateClassMethod 1),
  chk "methodMissing" "N.method_missing_(1)" (methodMissing 1),
  chk "constMissing" "N.const_missing_(1)" (constMissing 1),
  chk "respondToMissing?" "N.respond_to_missing_?(10)" (respondToMissing? 10),
  chk "included" "N.included_(1)" (included 1),
  raises "a missing method is still NoMethodError" "NoMethodError" "N.nope(1)"]

#eval emit checks
