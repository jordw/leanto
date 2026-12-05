import Shelf
open Shelf.Rb Shelf.Generic

def checks : List String := [loadTree "shelf",
  raw "G = Shelf::Generic",
  chk "unbox" "G.unbox(G::Box.new(v: 2, a: G::A.new(n: 3)))" (unbox { v := 2, a := { n := 3 } }),
  chk "rebox" "G.rebox(G::Box.new(v: G::A.new(n: 1), a: G::A.new(n: 3))).v.n" (rebox { v := { n := 1 }, a := { n := 3 } }).v.n,
  chk "size" "G.size(G::Tree::Node.new(l: G::Tree::Leaf.new(x: G::A.new(n: 1)), r: G::Tree::Leaf.new(x: G::A.new(n: 2))))"
    (size (.node (.leaf ⟨1⟩) (.leaf ⟨2⟩))),
  chk "box codec" "G.box_codec(Leanto::Rt.nat_codec).encode(G::Box.new(v: 2, a: G::A.new(n: 3)))"
    (Leanto.EncodeJson.encodeJson ({ v := 2, a := { n := 3 } } : Box Nat))]

#eval emit checks
