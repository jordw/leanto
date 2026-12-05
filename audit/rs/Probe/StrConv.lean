import Leanto
namespace Probe.StrConv

def inputs : List String := ["12", "-3", " 1", "1_000", "", "٣", "+5", "007", "18446744073709551616", "é", "ß", "ǅ", "İ", "Ab"]

@[leanto] def conv (s : String) : String :=
  s!"[{s}] upper={String.ofList (s.toList.map Char.toUpper)} lower={String.ofList (s.toList.map Char.toLower)} chars={s.toList.map fun c => c.toUpper.toNat}"

@[leanto] def report : List String := inputs.map conv

end Probe.StrConv
