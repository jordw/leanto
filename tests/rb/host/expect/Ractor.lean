import Shelf
open Shelf.Rb Shelf.Host Shelf.Table

-- Generated code in a non-main Ractor (finding #17 of audit/rb/REPORT.md):
-- constants and codecs are kept per Ractor
def item : Item := { qty := 5, delta := -1 }

def checks : List String := [loadTree "shelf",
  raw "Warning[:experimental] = false",
  raw "def in_ractor(&) = Ractor.new(&).take",
  chk "lookup" "in_ractor { Shelf::Table.lookup(150) }" (lookup 150),
  chk "lookup again" "in_ractor { [Shelf::Table.lookup(1), Shelf::Table.lookup(2)] }" [lookup 1, lookup 2],
  chk "item codec" "in_ractor { Shelf::Host.item_codec.encode(Shelf::Host::Item.new(qty: 5, delta: -1)) }"
    (Leanto.EncodeJson.encodeJson item),
  chk "nat codec" "in_ractor { Leanto::Rt.nat_codec.decode('\"12\"') }" 12,
  chk "level codec" "in_ractor { Shelf::Host.level_codec.encode(:mid) }" (Leanto.EncodeJson.encodeJson Level.mid),
  chk "main after" "Shelf::Table.lookup(150)" (lookup 150)]

#eval emit checks
