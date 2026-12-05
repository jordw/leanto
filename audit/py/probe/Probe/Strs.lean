import Leanto
/-! Strings: `splitOn` on every small case, `replace`, case mapping and
classification beyond ASCII, comparisons across planes. -/
namespace Probe.Strs

def words : Nat → List String
  | 0 => [""]
  | n + 1 => [""] ++ ((words n).flatMap fun w => if w.length == n then [w ++ "a", w ++ "b"] else []) ++
      ((words n).filter (·.length < n))

@[leanto] def allWords (n : Nat) : List String := Id.run do
  let mut out : List String := [""]
  let mut layer : List String := [""]
  for _ in [0:n] do
    layer := layer.flatMap fun w => [w ++ "a", w ++ "b"]
    out := out ++ layer
  return out

@[leanto] def splits (n m : Nat) : String := Id.run do
  let mut out := ""
  for s in allWords n do
    for sep in allWords m do
      out := out ++ s!"{s}/{sep}:{s.splitOn sep}\n"
  return out

@[leanto] def rep (s p : String) : String := s.replace p "X"

@[leanto] def replaces (n m : Nat) : String := Id.run do
  let mut out := ""
  for s in allWords n do
    for p in allWords m do
      out := out ++ s!"{s}/{p}:{rep s p}\n"
  return out

@[leanto] def caseMap (s : String) : String :=
  s!"{String.ofList (s.toList.map Char.toUpper)}|{String.ofList (s.toList.map Char.toLower)}|{s.toList.map Char.isAlpha}|{s.toList.map Char.isWhitespace}|{s.trimAscii.toString}"

@[leanto] def cmp (a b : String) : String := s!"{decide (a < b)} {decide (a ≤ b)} {a == b} {(compare a b).isLT} {(compare a b).isLE}"

@[leanto] def sizes (s : String) : String := s!"{s.length} {s.utf8ByteSize} {s.toUTF8.size} {s.toList.length}"

@[leanto] def ofNats (ns : List Nat) : List Nat := ns.map fun n => (Char.ofNat n).toNat

@[leanto] def report : String := Id.run do
  let mut out := splits 4 2 ++ replaces 3 2
  for s in ["héllo wörld", "ǅungla", "İstanbul", "ß", "\t x \n", "😀a b", "ﬁ", "Σσς"] do
    out := out ++ s!"caseMap {s} = {caseMap s}\n"
  for (a, b) in [("", "😀"), ("😀", "￿"), ("a", "ab"), ("", "a"), ("é", "é")] do
    out := out ++ s!"cmp {a} {b} = {cmp a b}\n"
  for s in ["", "é", "😀", "é", "👨‍👩‍👧"] do
    out := out ++ s!"sizes {s} = {sizes s}\n"
  out := out ++ s!"ofNats = {ofNats [0, 65, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0x10FFFF, 0x110000, 2^32 + 65, 2^64 + 65]}\n"
  return out

#eval IO.print report

end Probe.Strs
