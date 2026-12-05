import Probe
open Probe.Rb Probe.Coll

def M := "Probe::Coll"
instance : ToRb Color := ⟨fun | .red => ":red" | .green => ":green" | .blue => ":blue"⟩
instance : ToRb Pt := ⟨fun p => s!"{M}::Pt.new(x: {rb p.x}, y: {rb p.y}, tag: {rb p.tag})"⟩
instance : ToRb Shape := ⟨fun
  | .circle r => s!"{M}::Shape::Circle.new(r: {r})"
  | .rect w h => s!"{M}::Shape::Rect.new(w: {w}, h: {h})"
  | .poly ps => s!"{M}::Shape::Poly.new(pts: {rb ps})"⟩

def lists : List (List Nat) := [[], [0], [1, 2, 3], [5, 1, 5, 2, 1], [4, 4, 4, 9]]
def ilists : List (List Int) := [[], [-1], [3, -2, 3, 0, -7], [1, 1]]
def pts : List Pt := [⟨1, 2, "a"⟩, ⟨1, 2, "a"⟩, ⟨-1, 2, "a"⟩, ⟨1, 2, "é"⟩, ⟨1, 2, "é"⟩, ⟨2^70, 0, ""⟩]
def shapes : List Shape := [.circle 1, .circle 1, .rect 1 2, .rect 2 1, .poly [], .poly [⟨1, 2, "a"⟩], .poly [⟨1, 2, "a"⟩]]

def checks : List String := Id.run do
  let mut out := []
  for xs in lists do
    out := out ++ [chk s!"headBang {xs}" s!"{M}.head_bang({rb xs})" (headBang xs),
      chk s!"dedup {xs}" s!"{M}.dedup({rb xs})" (dedup xs),
      chk s!"findIdx {xs}" s!"{M}.find_idx({rb xs})" (findIdx xs),
      chk s!"span {xs}" s!"{M}.span({rb xs})" (span xs),
      chk s!"interleave {xs}" s!"{M}.interleave({rb xs})" (interleave xs),
      chk s!"foldr {xs}" s!"{M}.foldr({rb xs})" (foldr xs),
      chk s!"takeBig {xs}" s!"{M}.take_big({rb xs})" (takeBig xs),
      chk s!"flat {xs}" s!"{M}.flat({rb [xs, xs]})" (flat [xs, xs]),
      chk s!"eraseAll {xs}" s!"{M}.erase_all({rb xs}, [1, 5])" (eraseAll xs [1, 5]),
      chk s!"zipped {xs}" s!"{M}.zipped({rb xs}, [\"a\", \"b\"])" (zipped xs ["a", "b"])]
    for i in [0, 1, 2, 7] do
      out := out ++ [chk s!"getBang {xs} {i}" s!"{M}.get_bang({rb (xs.map toString).toArray}, {i})" (getBang (xs.map toString).toArray i),
        chk s!"getBangL {xs} {i}" s!"{M}.get_bang_l({rb (xs.map ([·]))}, {i})" (getBangL (xs.map ([·])) i),
        chk s!"getD {xs} {i}" s!"{M}.get_d({rb xs.toArray}, {i})" (getD xs.toArray i),
        chk s!"rot {xs} {i}" s!"{M}.rot({rb xs}, {i})" (rot xs i)]
      for j in [0, 2, 9] do
        out := out ++ [chk s!"extract {xs} {i} {j}" s!"{M}.extract({rb xs.toArray}, {i}, {j})" (extract xs.toArray i j)]
  for xs in ilists do
    out := out ++ [chk s!"maxL {xs}" s!"{M}.max_l({rb xs})" (maxL xs),
      chk s!"sortL {xs}" s!"{M}.sort_l({rb xs})" (sortL xs)]
  for n in [0, 3, 6] do
    out := out ++ [chk s!"panicky {n}" s!"{M}.panicky({n})" (panicky n),
      chk s!"replicate {n}" s!"{M}.replicate({n})" (replicate n),
      chk s!"setNested {n}" s!"{M}.set_nested({n})" (setNested n)]
  for o in [none, some 0, some 5] do
    out := out ++ [chk s!"optGet {o}" s!"{M}.opt_get({rb o})" (optGet o)]
  out := out ++ [chk "lookup" s!"{M}.lookup(\"b\", {rb [("a", 1), ("b", 2), ("b", 3)]})" (lookup "b" [("a", 1), ("b", 2), ("b", 3)]),
    chk "unzipped" s!"{M}.unzipped({rb [(1, "a"), (2, "b")]})" (unzipped [(1, "a"), (2, "b")]),
    chk "countPairs" s!"{M}.count_pairs({rb [(1, "a"), (1, "a"), (1, "b"), (2, "a")]})" (countPairs [(1, "a"), (1, "a"), (1, "b"), (2, "a")]),
    chk "countPts" s!"{M}.count_pts({rb pts})" (countPts pts),
    chk "countColors" s!"{M}.count_colors({rb [Color.red, .blue, .red]})" (countColors [.red, .blue, .red]),
    chk "setSize" s!"{M}.set_size({rb ["a", "b", "a", "é", "é"]})" (setSize ["a", "b", "a", "é", "é"]),
    chk "mapOfList" s!"{M}.map_of_list({rb [("a", 1), ("a", 2)]}, \"a\")" (mapOfList [("a", 1), ("a", 2)] "a"),
    chk "alterTwice" s!"{M}.alter_twice({rb ["a", "a", "b", "a", "a"]})" (alterTwice ["a", "a", "b", "a", "a"]),
    chk "versions" s!"{M}.versions([1, 2, 3, 4])" (versions [1, 2, 3, 4])]
  for a in pts do
    for b in pts do
      out := out ++ [chk s!"ptEq" s!"{M}.pt_eq({rb a}, {rb b})" (ptEq a b)]
  for a in shapes do
    out := out ++ [chk s!"area" s!"{M}.area({rb a})" (area a)]
    for b in shapes do
      out := out ++ [chk s!"shapeEq" s!"{M}.shape_eq({rb a}, {rb b})" (shapeEq a b)]
  for c in [Color.red, .green, .blue] do
    out := out ++ [chk s!"colorIdx" s!"{M}.color_idx({rb c})" (colorIdx c)]
  for n in [0, 1, 2, 3, 5] do
    out := out ++ [chk s!"oo {n}" s!"{M}.oo({n})" (oo n), chk s!"ooFlat {n}" s!"{M}.oo_flat({rb (oo n)})" (ooFlat (oo n)),
      chk s!"exOpt {n}" s!"{M}.ex_opt({n})" (exOpt n)]
  let oos : List (Option (Option Nat)) := [none, some none, some (some 1), some none]
  out := out ++ [chk "ooLen" s!"{M}.oo_len({rb oos})" (ooLen oos),
    chk "ooHead" s!"{M}.oo_head([nil, 1])" (ooHead [none, some 1]),
    chk "ooHead2" s!"{M}.oo_head([])" (ooHead []),
    chk "ooFind" s!"{M}.oo_find([1, nil])" (ooFind [some 1, none]),
    chk "ooFind2" s!"{M}.oo_find([1])" (ooFind [some 1]),
    chk "optUnit t" s!"{M}.opt_unit(true)" (optUnit true),
    chk "optUnit f" s!"{M}.opt_unit(false)" (optUnit false),
    chk "exChain" s!"{M}.ex_chain([1, 2, 13, 4])" (exChain [1, 2, 13, 4]),
    chk "exChain2" s!"{M}.ex_chain([1, 2, 4])" (exChain [1, 2, 4])]
  return out

#eval emit checks
