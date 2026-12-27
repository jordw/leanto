import Leanto.Frontend.Generate
import Leanto.Frontend.Prove
import Leanto.Frontend.HostTwin
/-!
# From Lean to the core, proved

`#small f` translates `f`, and what it calls, to the core, and adds for each function the theorem that its core code evaluates to what
the Lean function returns. Two passes go over the same view of the Lean term (View.lean): `gen` writes the code (Generate.lean); `prove`
walks code and term together (Prove.lean). Neither is trusted: the kernel checks the theorem.

What they rest on: Terms.lean and HostCalls.lean (the term itself), Encode.lean (its types' values), Loops.lean (recursion as loops),
Copies.lean (arguments that are functions), Functions.lean (the steps around writing a function: what is refused, names, bodies) and State.lean (the program).
-/
namespace Leanto.Frontend
open Lean Meta Elab Command

/-- `#small f`: translate `f` and prove the translation. -/
elab "#small " id:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverloadWithInfo id
  proveAll (f ++ `small) (← translate f) true

end Leanto.Frontend
