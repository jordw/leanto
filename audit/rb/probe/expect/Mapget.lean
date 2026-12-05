import Probe
open Probe.Rb Probe.Mapget
def checks : List String := [1000, 4000].flatMap fun n =>
  [chk s!"sumGet {n}" s!"Probe::Mapget.sum_get({n})" (sumGet n),
   chk s!"sumOpt {n}" s!"Probe::Mapget.sum_opt({n})" (sumOpt n)]
#eval emit checks
