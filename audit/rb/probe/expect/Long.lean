import Probe
open Probe.Rb Probe.Long
def M := "Probe::Long"
def checks : List String := [100000].flatMap fun n =>
  [chk s!"sorted {n}" s!"{M}.sorted({n})" (sorted n), chk s!"folded {n}" s!"{M}.folded({n})" (folded n),
   chk s!"doubled {n}" s!"{M}.doubled({n})" (doubled n), chk s!"summed {n}" s!"{M}.summed({n})" (summed n),
   chk s!"evensLen {n}" s!"{M}.evens_len({n})" (evensLen n),
   chk s!"shown {n}" s!"{M}.shown({n})" (shown n), chk s!"parity {n}" s!"{M}.parity({n})" (parity n),
   chk s!"eqLists {n}" s!"{M}.eq_lists({n})" (eqLists n), chk s!"zipped {n}" s!"{M}.zipped({n})" (zipped n),
   chk s!"appended {n}" s!"{M}.appended({n})" (appended n)]
#eval emit checks
