import Shelf
open Shelf.Rb Shelf.Maps

-- Map reads without the lock (finding #14 of audit/rb/REPORT.md): versions
-- of one map read and updated from several threads at once keep their own
-- entries; a frozen map is shareable with a Ractor, and updating it copies
def pairs : List (String × Nat) := [("a", 1), ("b", 2), ("c", 3)]
def keys : List String := (List.range 40).map (s!"k{·}")

def checks : List String := [loadTree "shelf",
  raw "Warning[:experimental] = false",
  raw "M = Shelf::Maps",
  raw "R = Leanto::Rt",
  raw "$m = M.by_name([[\"a\", 1], [\"b\", 2], [\"c\", 3]])",
  -- each thread grows its own line of versions from the shared `$m` and
  -- reads every version it made, and `$m`, while the others update theirs
  raw "$keys = %w[" ++ " ".intercalate keys ++ "]",
  raw ("$races = 4.times.map { |t| Thread.new { bad = 0; 300.times { |round| " ++
    "vs = [$m]; $keys.each_with_index { |k, i| vs << R.map_insert(vs.last, k, (t * 1000) + i) }; " ++
    "vs.each_with_index { |v, n| bad += 1 unless v.size == 3 + n && v[\"a\"] == 1 && " ++
    "(n.zero? || v[$keys[n - 1]] == (t * 1000) + n - 1) && !v.key?($keys[n]) }; " ++
    "bad += 1 unless $m.size == 3 && R.map_get_d($m, \"k0\", 7) == 7; Thread.pass if (round % 7).zero? }; bad } }.sum(&:value)"),
  raw "chk(\"versions read from 4 threads\", -> { $races }, 0)",
  chk "getOr after the threads" "M.get_or($m, \"b\")" (getOr (byName pairs) "b"),
  chk "size after the threads" "$m.size" (byName pairs).size,
  raw "$frozen = Ractor.make_shareable(M.by_name([[\"a\", 1], [\"b\", 2], [\"c\", 3]]))",
  chk "shareable" "Ractor.shareable?($frozen)" true,
  chk "read in a Ractor" "Ractor.new($frozen) { |m| M.get_or(m, \"c\") }.take" (getOr (byName pairs) "c"),
  chk "update of a frozen map" "R.map_insert($frozen, \"a\", 9)[\"a\"]" (((byName pairs).insert "a" 9).getD "a" 0),
  chk "the frozen map unchanged" "$frozen[\"a\"]" ((byName pairs).getD "a" 0)]

#eval emit checks
