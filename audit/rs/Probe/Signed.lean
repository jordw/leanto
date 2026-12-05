import Leanto
/-! Expected to fail to build: leanto rejects `Int32` arithmetic with a
located error (REPORT.md, Verified). `lake build Probe.Signed` shows it;
run.sh and run-all.sh skip it. -/
namespace Probe.Signed
@[leanto] def s1 (x y : Int32) : Int32 := x / y
@[leanto] def report : List String := [toString (s1 (-7) 2).toInt]
end Probe.Signed
