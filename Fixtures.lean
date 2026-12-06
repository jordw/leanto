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
import Fixtures.JsonNames
import Fixtures.Fuzz

/-!
# Fixtures: every test input

The root that the snapshots and the tests in every language are generated
from (`leanto gen Fixtures --to <lang>`): the showcase programs in `Examples`
(Cart, Paxos, Raft) and the test-only modules here. `Fixtures.Unsupported`
is not imported: it holds the expected errors (tests/errors).
-/
