import Leanto
namespace Probe.Str

def samples : List String :=
  ["", "a", "abc", "héllo wörld", "日本語テキスト", "a😀b😀c", "  pad  ", "ababcab", "aaa", "x,y,,z,", "\u0000\u007f\t\n"]

def pats : List String := ["", "a", "ab", "abc", "😀", ",", "aa", "ö"]

@[leanto] def strOps (s p : String) : List String :=
  [toString s.length, toString (s.splitOn p), s.replace p "_", toString (s.contains 'a'),
   toString (s.startsWith p), toString (s.endsWith p), s.push 'Z', s ++ p,
   toString (s.toList.length), String.ofList s.toList.reverse, toString (decide (s < p)), toString (s == p),
   toString (s.toUTF8.size), (s.take 2).toString, (s.drop 2).toString, (s.takeEnd 2).toString, (s.dropEnd 2).toString,
   s.trimAscii.toString, toString (p.isPrefixOf s), toString (s.any (· == 'b')),
   (s.takeWhile (· != 'b')).toString, (s.dropWhile Char.isAlpha).toString,
   ((s.dropPrefix? p).map (·.toString)).getD "NONE", ((s.dropSuffix? p).map (·.toString)).getD "NONE",
   ", ".intercalate [s, p, s]]

@[leanto] def charOps (c : Char) : List String :=
  [toString c.toNat, toString c.isAlpha, toString c.isDigit, toString c.isUpper, toString c.isWhitespace,
   toString (Char.ofNat (c.toNat + 1)).toNat, toString (decide (c < 'm')), String.singleton c]

def nats : List Nat := [0, 65, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0x10FFFF, 0x110000, 2^64 + 65]

@[leanto] def report : List String :=
  (samples.flatMap fun s => pats.map fun p => s!"[{s}] [{p}]: {strOps s p}") ++
  (samples.flatMap fun s => s.toList.map fun c => s!"char {c.toNat}: {charOps c}") ++
  (nats.map fun n => s!"ofNat {n}: {(Char.ofNat n).toNat}")

end Probe.Str
