import Leanto
/-! A function's optional number beside another way to one (tests/genout/option-calls.sh). -/
namespace Fixtures.OptionCalls

@[leanto] def half (n : Nat) : Option UInt8 := if n % 2 == 0 then some (UInt8.ofNat (n / 2)) else none
@[leanto] def twice (n : Nat) : UInt8 := UInt8.ofNat (n * 2)
@[leanto] def either (n : Nat) : Option UInt8 := if n == 5 then (if n % 3 == 0 then none else some (UInt8.ofNat (n * 52))) else half (n + 1)
@[leanto] def calls (n : Nat) : Option UInt8 := if n < 5 then half n else half (n / 3)
@[leanto] def mixed (n : Nat) : Option UInt8 := if n < 5 then half n else some (twice n)
def show_ (o : Option UInt8) : String := match o with | none => "-" | some b => s!"{b.toNat}"
@[leanto] def report : String := (List.range 12).foldl (fun s n => s ++ s!"{show_ (either n)} {show_ (calls n)} {show_ (mixed n)};") ""

end Fixtures.OptionCalls
