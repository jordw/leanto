import Probe
open Probe.Rb Probe.Closure
def M := "Probe::Closure"
def checks : List String := [100, 10000, 100000].flatMap fun n =>
  [chk s!"adders {n} (last)" s!"{M}.adders({n}).last" (adders n).getLast?,
   chk s!"forAdders {n} (last)" s!"{M}.for_adders({n}).last" (forAdders n).getLast?,
   chk s!"mutAdders {n} (last)" s!"{M}.mut_adders({n}).last" (mutAdders n).getLast?,
   chk s!"countAbove {n}" s!"{M}.count_above([1, 50, 5000], {n})" (countAbove [1, 50, 5000] n)]
#eval emit checks
