import Shelf
open Shelf.Rb Shelf.Host

def checks : List String := [loadTree "shelf",
  raw "H = Shelf::Host",
  chk "levelRank" "H.level_rank(:mid)" (levelRank .mid),
  chk "area circle" "H.area(H::Shape::Circle.new(r: 2))" (area (.circle 2)),
  chk "area dot" "H.area(H::Shape::Dot.new)" (area .dot),
  chk "scale" "H.scale(3, -4, 255)" (scale 3 (-4) 255),
  chk "union marker" "[H::Shape::Circle.new(r: 1), H::Shape::Dot.new].all? { |s| s.is_a?(H::Shape) }" true,
  chk "encode shape" "H.shape_codec.encode(H::Shape::Rect.new(w: 2, h: 3))"
    (Leanto.EncodeJson.encodeJson (Shape.rect 2 3)),
  chk "encode item" "H.item_codec.encode(H::Item.new(qty: 5, delta: -1))"
    (Leanto.EncodeJson.encodeJson ({ qty := 5, delta := -1 } : Item)),
  raises "levelRank typo" "ArgumentError" "H.level_rank(:hihg)",
  raises "area of a struct" "ArgumentError" "H.area(H::Item.new(qty: 1, delta: 1))",
  raises "scale negative Nat" "ArgumentError" "H.scale(-1, 0, 0)",
  raises "scale Float Nat" "ArgumentError" "H.scale(1.5, 0, 0)",
  raises "scale nil Int" "ArgumentError" "H.scale(1, nil, 0)",
  raises "scale UInt8 256" "ArgumentError" "H.scale(1, 0, 256)",
  raises "encode a negative Nat" "ArgumentError" "H.item_codec.encode(H::Item.new(qty: -5, delta: 0))",
  raises "encode a Float Int" "ArgumentError" "H.item_codec.encode(H::Item.new(qty: 5, delta: 1.5))",
  raises "encode a non-shape" "ArgumentError" "H.shape_codec.encode(H::Item.new(qty: 5, delta: 1))",
  raises "encode a bad level" "ArgumentError" "H.level_codec.encode(:hihg)"]

#eval emit checks
