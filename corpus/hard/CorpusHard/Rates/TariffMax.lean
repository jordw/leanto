import Leanto
import CorpusHard.Rates.Tariff

/-! # Rates: the dearest zone (hard corpus, program 21, second module)

The sheet's "dearest zone" figures, which the pricing team quotes in the
quarterly review: the highest multiplier in the zone table, and the dearest
standard price for a weight across all zones. Both read every entry of the
zone `HashMap`, through its `toList`, and the order of a hash table is not
reproduced by the generated code (`docs/limitations.md`). So this module is
refused as a whole; the tariff itself is measured in `CorpusHard.Rates.Tariff`.

The figures do not depend on the order of the zones, only on their values, so
the review could ask for them through a sorted table instead (`TreeMap`), and
that is the change the team would make if this refusal blocked the report. -/

namespace Tariff

open Std

/-- The most expensive standard price for any zone, for a weight. `none` when
the weight is not carried. -/
@[leanto] def dearestStandard (grams : Nat) : Option Nat :=
  match baseFor grams with
  | none => none
  | some base => some ((zones.toList.map (fun p => adjusted base p.2)).foldl max 0)

/-- The highest zone multiplier in basis points. The maximum does not depend on
the order of the zones, so the answer is the same in every language. -/
@[leanto] def dearestZoneBp : Nat :=
  (zones.toList.map (·.2)).foldl max 0


end Tariff
