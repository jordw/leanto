import Probe
open Probe.Rb Probe.Json Leanto

deriving instance Leanto.EncodeJson for Kind, Item, Ev, Doc

def strs : List String := ["", "a\"b\\c", "\x00\x01\x08\x09\x0a\x0b\x0c\x0d\x1f\x7f", "é😀", "  ", "</script>", "￿", "", "😀", "z", "Z", "~", "\u0080"]

def checks : List String := Id.run do
  let mut out := []
  for s in strs do
    out := out ++ [chk s!"encode item {repr s}" s!"Probe::Json.item_codec.encode(Probe::Json.mk_item({rb s}, 3))" (encodeJson (mkItem s 3))]
  out := out ++ [chk "encode doc" s!"Probe::Json.doc_codec.encode(Probe::Json.mk_doc({rb strs}))" (encodeJson (mkDoc strs)),
    chk "roundtrip doc" s!"c = Probe::Json.doc_codec; c.encode(c.decode(c.encode(Probe::Json.mk_doc({rb strs}))))" (encodeJson (mkDoc strs)),
    chk "encode ev depth 50" s!"Probe::Json.ev_codec.encode(Probe::Json.ev_depth(50))" (encodeJson (evDepth 50))]
  return out

#eval emit checks
