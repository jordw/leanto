import Probe
open Probe.Rb Probe.Str

instance : ToRb Ordering := ⟨fun | .lt => ":lt" | .eq => ":eq" | .gt => ":gt"⟩

def strs : List String := ["", "a", "Abc xyz", "straße", "ǅungla", "İstanbul", "ÉCOLE é", "é", "😀a", " x ",
  "\x0b x \x0c", "a\x00b", "١٢٣", "１２", "  lead", "trail \t\n", "a,b,,c,", ",", "aaa", "abab", "ﬃ", "ΣΑΣ", "ß",
  "123", "+5", "-0", "-12", "1_000", "007", "18446744073709551616", "\r\n", "\"q\"\\", "#{x}", " ", "\x7f", "​",
  "Ａ", "ı", "ﬁ", "Ⅻ", "ǈ"]
def seps : List String := [",", "", "a", "aa", "ab", "aab", " ", "é", "😀"]
def chars : List Char := ['a', 'Z', 'é', 'É', 'ß', 'ǅ', 'ı', 'İ', '١', '５', ' ', '\t', '\n', '\x0b', '\x0c', '\r', ' ',
  ' ', '\x00', '\x7f', '😀', '​', 'Σ', 'ς', '0', '9', '_', '\u0085', '　', '\u001f', '"', '\\', '\'' ]
def nats : List Nat := [0, 1, 2, 3, 5, 100, 0x41, 0xD7FF, 0xD800, 0xDBFF, 0xDFFF, 0xE000, 0xFFFF, 0x10FFFF, 0x110000, 2^64]

def M := "Probe::Str"

def checks : List String := Id.run do
  let mut out := []
  for s in strs do
    out := out ++ [chk s!"trim {repr s}" s!"{M}.trim({rb s})" (trim s),
      chk s!"trimL {repr s}" s!"{M}.trim_l({rb s})" (trimL s), chk s!"len {repr s}" s!"{M}.len({rb s})" (len s),
      chk s!"bytes {repr s}" s!"{M}.bytes({rb s})" (bytes s),
      chk s!"toNat? {repr s}" s!"{M}.to_nat_({rb s})" (toNat? s), chk s!"toInt? {repr s}" s!"{M}.to_int_({rb s})" (toInt? s),
      chk s!"isNat {repr s}" s!"{M}.is_nat({rb s})" (isNat s), chk s!"revChars {repr s}" s!"{M}.rev_chars({rb s})" (revChars s),
      chk s!"mapUp {repr s}" s!"{M}.map_up({rb s})" (mapUp s),
      chk s!"front {repr s}" s!"{M}.front({rb s})" (front s), chk s!"back {repr s}" s!"{M}.back({rb s})" (back s),
      chk s!"words {repr s}" s!"{M}.words({rb s})" (words s), chk s!"isEmpty {repr s}" s!"{M}.is_empty({rb s})" (isEmpty s),
      chk s!"findComma {repr s}" s!"{M}.find_comma({rb s})" (findComma s),
      chk s!"interp {repr s}" s!"{M}.interp(42, {rb s})" (interp 42 s),
      chk s!"push {repr s}" s!"{M}.push({rb s}, \"é\")" (push s 'é')]
    for n in [0, 1, 2, 3, 5, 100] do
      out := out ++ [chk s!"take {repr s} {n}" s!"{M}.take({rb s}, {n})" (take s n),
        chk s!"drop {repr s} {n}" s!"{M}.drop({rb s}, {n})" (drop s n),
        chk s!"dropRight {repr s} {n}" s!"{M}.drop_right({rb s}, {n})" (dropRight s n),
        chk s!"byteAt {repr s} {n}" s!"{M}.byte_at({rb s}, {n})" (byteAt s n)]
    for t in seps do
      out := out ++ [chk s!"split {repr s} {repr t}" s!"{M}.split({rb s}, {rb t})" (split s t),
        chk s!"repl {repr s} {repr t}" s!"{M}.repl({rb s}, {rb t}, \"<\\\\0>\")" (repl s t "<\\0>"),
        chk s!"startsWith {repr s} {repr t}" s!"{M}.starts_with({rb s}, {rb t})" (startsWith s t),
        chk s!"endsWith {repr s} {repr t}" s!"{M}.ends_with({rb s}, {rb t})" (endsWith s t)]
    for t in strs.take 12 do
      out := out ++ [chk s!"lt {repr s} {repr t}" s!"{M}.lt({rb s}, {rb t})" (lt s t),
        chk s!"le {repr s} {repr t}" s!"{M}.le({rb s}, {rb t})" (le s t),
        chk s!"cmp {repr s} {repr t}" s!"{M}.cmp({rb s}, {rb t})" (cmp s t)]
  out := out ++ [chk "intercalate" s!"{M}.intercalate({rb ", "}, {rb strs})" (intercalate ", " strs)]
  for c in chars do
    out := out ++ [chk s!"cUp {repr c}" s!"{M}.c_up({rb c})" (cUp c), chk s!"cLow {repr c}" s!"{M}.c_low({rb c})" (cLow c),
      chk s!"cAlpha {repr c}" s!"{M}.c_alpha({rb c})" (cAlpha c), chk s!"cDigit {repr c}" s!"{M}.c_digit({rb c})" (cDigit c),
      chk s!"cSpace {repr c}" s!"{M}.c_space({rb c})" (cSpace c), chk s!"cUpper {repr c}" s!"{M}.c_upper({rb c})" (cUpper c),
      chk s!"cAlnum {repr c}" s!"{M}.c_alnum({rb c})" (cAlnum c), chk s!"cNat {repr c}" s!"{M}.c_nat({rb c})" (cNat c),
      chk s!"cRepr {repr c}" s!"{M}.c_repr({rb c})" (cRepr c), chk s!"cToString {repr c}" s!"{M}.c_to_string({rb c})" (cToString c),
      chk s!"cUtf8 {repr c}" s!"{M}.c_utf8({rb c})" (cUtf8 c),
      chk s!"contains {repr c}" s!"{M}.contains(\"a\\u00a0é😀\", {rb c})" (contains "a é😀" c)]
    for d in chars.take 8 do
      out := out ++ [chk s!"cLt {repr c} {repr d}" s!"{M}.c_lt({rb c}, {rb d})" (cLt c d)]
  for n in nats do
    out := out ++ [chk s!"cOfNat {n}" s!"{M}.c_of_nat({n})" (cOfNat n)]
  return out

#eval emit checks
