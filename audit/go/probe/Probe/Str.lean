import Leanto
/-! Differential probe of string semantics (see Probe/Num.lean). Inputs are
pseudo-random strings over a small alphabet with 1- to 4-byte characters,
built by the translated code itself from the line number. -/
namespace Probe.Str

def alpha : List Char := ['a', 'b', 'a', 'b', 'é', '€', '𝄞', ' ', ',', ' ', '￿', 'Z']

/-- a pseudo-random string of length < 9 from seed `s` -/
def gen (s : Nat) : String := Id.run do
  let mut x := s * 2654435761 + 12345
  let mut out := ""
  let len := x % 9
  for _ in [0:len] do
    x := (x * 1103515245 + 12345) % 2147483648
    out := out.push (alpha.getD (x / 65536 % alpha.length) 'a')
  return out

def ordStr : Ordering → String
  | .lt => "lt" | .eq => "eq" | .gt => "gt"

def optN : Option Nat → String
  | none => "none" | some n => s!"some {n}"

def optI : Option Int → String
  | none => "none" | some n => s!"some {n}"

def pat (s : Nat) : String :=
  ["a", "ab", "aa", "aba", "b", "é", "€𝄞", "", ",", " ", "abab", "ba"].getD (s % 12) "a"

@[leanto] def strLine (i : Nat) : String :=
  let s := gen i
  let p := pat (i / 7)
  let t := gen (i + 1000)
  let q := gen (i * 3 + 7)
  s!"{s}|{s.splitOn p}|{s.replace p "<>"}|{s.length}|{s.utf8ByteSize}|{decide (s < t)}|{s == t}|" ++
  s!"{(s.take 2)}|{s.drop 3}|{s.startsWith p}|{s.endsWith p}|{s.contains 'é'}|{String.ofList (s.toList.map Char.toUpper)}|" ++
  s!"{s.trimAscii.copy}|{s.any (· == '€')}|{s.all Char.isAlpha}|{",".intercalate [s, t, q]}|{s.push 'x'}|" ++
  s!"{s.toList.reverse}|{String.ofList (s.toList.filter (· != 'a'))}|{s.isPrefixOf t}|{(s ++ t).length}|" ++
  s!"{s.takeWhile (· != ',')}|{s.dropWhile (· == 'a')}|{s.takeEnd 2}|{s.dropEnd 1}|{ordStr (compare s t)}"

@[leanto] def posLine (i : Nat) : String :=
  let s := gen i
  let off := (i / 3) % 12
  let p : String.Pos.Raw := ⟨off⟩
  let q : String.Pos.Raw := ⟨(i / 5) % 13⟩
  s!"{s}|{p.get s}|{(p.next s).byteIdx}|{(p.prev s).byteIdx}|{p.isValid s}|{(String.Pos.Raw.extract s p q)}|" ++
  s!"{(s.find (· == 'é')).offset.byteIdx}|{s.split (· == ',') |>.toList |>.map (·.copy)}|{optN ((s.revFind? (· == 'b')).map (·.offset.byteIdx))}"

@[leanto] def numParse (i : Nat) : String :=
  let cands := ["0", "12", "-3", "+4", "007", "", "1_000", "12a", "٣", "99999999999999999999999", "-0", " 5"]
  let s := cands.getD (i % cands.length) ""
  s!"{optN s.toNat?} {optI s.toInt?} {s.isNat} {s.isInt}"

@[leanto] def charLine (i : Nat) : String :=
  let c := Char.ofNat (i * 7919 % 0x110100)
  s!"{c.toNat} {c.isUpper} {c.isLower} {c.isAlpha} {c.isDigit} {c.isWhitespace} {c.toUpper.toNat} {c.toLower.toNat} {String.singleton c |>.utf8ByteSize} {c.val}"

#eval show IO Unit from do
  IO.FS.writeFile "expected/str.txt" (String.intercalate "\n" ((List.range 3000).map strLine) ++ "\n")
  IO.FS.writeFile "expected/pos.txt" (String.intercalate "\n" ((List.range 2000).map posLine) ++ "\n")
  IO.FS.writeFile "expected/numparse.txt" (String.intercalate "\n" ((List.range 12).map numParse) ++ "\n")
  IO.FS.writeFile "expected/char.txt" (String.intercalate "\n" ((List.range 5000).map charLine) ++ "\n")
end Probe.Str
