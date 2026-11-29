import Examples
import Fixtures.Spike
import Fixtures.Lib
import Fixtures.Classes
import Fixtures.Numbers
import Fixtures.Collections
import Fixtures.Regress
import Fixtures.Regress.Child
import Fixtures.Semantics

/-!
# Fixtures: every test input

The root that the snapshots and the tests in every language are generated
from (`leanto gen Fixtures --to <lang>`): the showcase programs in `Examples`
(Billing, Paxos, Raft) and the test-only modules here. `Fixtures.Unsupported`
is not imported: it holds the expected errors (tests/errors).
-/
