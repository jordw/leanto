import Examples
import Fixtures.Spike
import Fixtures.Lib
import Fixtures.Classes
import Fixtures.Numbers
import Fixtures.Collections
import Fixtures.Regress
import Fixtures.Regress.Child
import Fixtures.Semantics
import Fixtures.Deep
import Fixtures.Bounded
import Fixtures.CodecNames
import Fixtures.Trees
import Fixtures.Cases
import Fixtures.NestedOption
import Fixtures.Updates
import Fixtures.UnusedParam
import Fixtures.Visibility
import Fixtures.JavaNames.Types
import Fixtures.JavaNames.String
import Fixtures.JavaNames.Ctors
import Fixtures.JavaNames.ObjectMethods
import Fixtures.Refined
import Fixtures.UserInstances
import Fixtures.LeanCompare
import Fixtures.DeepValues
import Fixtures.CopyTraits
import Fixtures.UIntCompare
import Fixtures.JsonNames
import Fixtures.Fuzz
import Fixtures.Float
import Fixtures.FloatColl
import Fixtures.IntN
import Fixtures.HostValues
import Fixtures.HostStep
import Fixtures.PairFold
import Fixtures.HostBoundary
import Fixtures.GoHost
import Fixtures.JavaHost
import Fixtures.ListLiteralUnion
import Fixtures.ArrayFind
import Fixtures.WellFormed
import Fixtures.Nat53Keys
import Fixtures.HostStepDup
import Fixtures.MapValues
import Fixtures.InhabitedDefault
import Fixtures.MapUpdate
import Fixtures.NestedFold
import Fixtures.BookingNames
import Fixtures.CtorNames
import Fixtures.ListGet
import Fixtures.CustomList
import Fixtures.LibraryInstances
import Fixtures.Replay.All
import Fixtures.Batch14
import Fixtures.OrderedMap
import Fixtures.UIntFloat
import Fixtures.Recorder
import Fixtures.BorrowMove
import Fixtures.SpecGateAll
import Fixtures.SpecGateTested
import Fixtures.VacuousSpec
import Fixtures.LazyBool
import Fixtures.MinimalCore

/-!
# Fixtures: every test input

The root that the snapshots and the tests in every language are generated
from (`leanto gen Fixtures --to <lang>`): the showcase programs in `Examples`
(Cart, Paxos, Raft) and the test-only modules here. `Fixtures.Unsupported`
is not imported: it holds the expected errors (tests/errors).

A new fixture appends its import above (CONTRIBUTING.md, "A regression
test"): two branches that each do merge cleanly (`merge=union`,
.gitattributes).
-/
