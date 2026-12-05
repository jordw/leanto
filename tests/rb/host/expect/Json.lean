import Shelf
open Shelf.Rb Shelf.Host

-- Decoders are strict (finding #15 of audit/rb/REPORT.md)
def item : Item := { qty := 1, delta := -2 }
def ok : Except String Nat := .ok 4

def checks : List String := [loadTree "shelf",
  raw "H = Shelf::Host",
  raw "R = Leanto::Rt",
  raw "E = R.except_codec(R.string_codec, R.nat_codec)",
  raw "def item_rb(i) = [i.qty, i.delta]",
  chk "item" "item_rb(H.item_codec.decode('{\"qty\":\"1\",\"delta\":\"-2\"}'))" [(item.qty : Int), item.delta],
  chk "a slash in a string" "R.string_codec.decode('\"a/b\"')" "a/b",
  chk "except ok" "E.decode('{\"ok\":\"4\"}')" ok,
  raises "duplicate key" "Leanto::Rt::DecodeError" "H.item_codec.decode('{\"qty\":\"1\",\"qty\":\"999\",\"delta\":\"0\"}')",
  raises "duplicate tag" "Leanto::Rt::DecodeError" "H.shape_codec.decode('{\"tag\":\"dot\",\"tag\":\"circle\",\"r\":\"1\"}')",
  raises "block comment" "Leanto::Rt::DecodeError" "H.item_codec.decode('{\"qty\":\"1\", /* c */ \"delta\":\"0\"}')",
  raises "line comment" "Leanto::Rt::DecodeError" "H.item_codec.decode(\"{\\\"qty\\\":\\\"1\\\", // c\\n \\\"delta\\\":\\\"0\\\"}\")",
  raises "both ok and error" "Leanto::Rt::DecodeError" "E.decode('{\"ok\":\"4\",\"error\":\"x\"}')"]

#eval emit checks
