import Shelf
open Shelf.Rb Shelf.Table

instance : ToRb Log := ⟨fun l => s!"Shelf::Table::Log.new(items: {rb l.items}, n: {l.n})"⟩

def checks : List String := [loadTree "shelf"] ++
  ([0, 1, 150, 299, 300].map fun i => chk s!"lookup {i}" s!"Shelf::Table.lookup({i})" (lookup i)) ++
  [chk "lstSum" "Shelf::Table.lst_sum(30)" (lstSum 30),
   chk "orNothing" "Shelf::Table.or_nothing(4)" (orNothing 4),
   chk "grow 3" "Shelf::Table.grow(3)" (grow 3),
   chk "grow 2 (after grow 3)" "Shelf::Table.grow(2)" (grow 2),
   chk "logPush 9" "Shelf::Table.log_push(9)" (logPush 9),
   chk "logPush 8 (after 9)" "Shelf::Table.log_push(8)" (logPush 8),
   chk "prefixed" "Shelf::Table.prefixed([7, 8])" (prefixed [7, 8]),
   chk "lookup after grows" "Shelf::Table.lookup(299)" (lookup 299)]

#eval emit checks
