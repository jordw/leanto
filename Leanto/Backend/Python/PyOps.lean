import Leanto.Verification.Plain
import Leanto.Backend.Go.GoOps
import Leanto.Backend.Python.Python
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# Python: its operations

Each is Lean's own arithmetic (Leanto/Verification/Plain.lean). That what PyPrint.lean writes for it gives the same, with the
functions of rt.py that `Leanto/Backend/Python/Python.lean` has, is in PyLaws.lean, which uses what is here.
-/
namespace Leanto.Backend.Python
open Leanto.Verification Leanto.Core Correctness.Runtime.Python

/-! ## The operations -/
abbrev pyop := Leanto.Verification.Plain.plainOp
abbrev pyLang := Leanto.Verification.Plain.plainLang
abbrev pyOK := @Leanto.Verification.Plain.plainOK

end Leanto.Backend.Python
