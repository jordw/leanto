import Leanto.Backend.Java.JavaPrint
import Leanto.Backend.Python.PyPrint
import Examples.Cart
import Examples.Money
import Examples.Paxos
import Examples.Validators
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Mutate
import tests.fixtures.small.Fixtures.OptionalFields
/-!
# The checks of generated code refuse code that does something else

For the languages whose files aren't proved: each function's text with one word of its body changed, in every way of `mutants`. The
language's check has to refuse all of them, but for those listed, which its compiler or type checker
refuses, or which are in code that nothing reaches.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Verification Leanto.Backend

/-- Each language's check and its printer, which is given what to do with each function. -/
def languages : List (String × Bool × (Check.World → String → JFn → String → Except String Unit) × (Leanto.Frontend.St → List Name → Check.Look → MetaM Unit)) :=
  [("python", true, Python.Check.check, fun st roots look => discard <| Python.moduleText st roots (look := look)),
   ("ruby", true, Ruby.Check.check, fun st roots look => discard <| Ruby.moduleTexts st roots "M" (look := look)),
   ("java", true, Java.Check.check, fun st roots look => discard <| Java.moduleText st roots "M" (look := look))]

elab "#mutants " lang:ident ids:ident+ : command => liftTermElabM do
  let some (_, forms, check, print) := languages.find? (·.1 == lang.getId.toString) | throwError "no language {lang}"
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let st ← Leanto.Frontend.translateAll roots forms
  let refused ← IO.mkRef 0
  let kept ← IO.mkRef ([] : List String)
  print st roots fun w name f text => do
    if let .error e := check w name f text then throwError "{name}: {e}\n{text}"
    let ps := pieces #[] text.toList
    for (i, what, m) in mutants lang.getId.toString ps do
      match check w name f (String.join m.toList) with
      | .error _ => refused.modify (· + 1)
      | .ok () =>
        let near := (m.toList.drop (i - 8)).take 17 |>.map fun s => if s == "\n" then "¶" else s
        kept.modify ((s!"{name}: {what}: {String.join near}").trimAsciiEnd.toString :: ·)
  if (← refused.get) < 10 * ids.size then throwError "only {← refused.get} refused"
  logInfo ("\n".intercalate (s!"accepted:" :: (← kept.get).reverse))

/-! ## python: accepted are what `canonical` doesn't reach (`48 == 48 and …`), and an annotation -/
/-- info: accepted: -/
#guard_msgs in
#mutants python Examples.Cart.subtotal Examples.Cart.tierPct
/-- info: accepted: -/
#guard_msgs in
#mutants python Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
/--
info: accepted:
Cluster_apply: NodeCore to ClusterCore: ¶    m: ClusterCore | None = c
-/
#guard_msgs in
#mutants python Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#mutants python Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
/-- info: accepted: -/
#guard_msgs in
#mutants python Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder

/-! ## ruby: accepted are what `canonical` doesn't reach (`48 != 48 && …`) -/
/-- info: accepted: -/
#guard_msgs in
#mutants ruby Examples.Cart.subtotal Examples.Cart.tierPct
/--
info: accepted:
canonical: canonical_all to tail: 48 != 48 && tail(ds))¶end
canonical: canonical_all to ds: 48 != 48 && ds(ds))¶end
canonical: ds to head: != 48 && canonical_all(head))¶end
canonical: ds to canonical_all: != 48 && canonical_all(canonical_all))¶end
-/
#guard_msgs in
#mutants ruby Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
/-- info: accepted: -/
#guard_msgs in
#mutants ruby Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#mutants ruby Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
/-- info: accepted: -/
#guard_msgs in
#mutants ruby Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
/-- info: accepted: -/
#guard_msgs in
#mutants ruby Small.Fixtures.OptionalFields.text

/-! ## java: accepted are what `canonical` doesn't reach (`48 != 48 && …`), and other names for variables that aren't used -/
/-- info: accepted: -/
#guard_msgs in
#mutants java Examples.Cart.subtotal Examples.Cart.tierPct
/--
info: accepted:
canonical: canonicalAll to tail: 48 != 48 && tail(ds));¶}
canonical: canonicalAll to ds: 48 != 48 && ds(ds));¶}
canonical: ds to head: != 48 && canonicalAll(head));¶}
canonical: ds to canonicalAll: != 48 && canonicalAll(canonicalAll));¶}
-/
#guard_msgs in
#mutants java Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
/--
info: accepted:
Phase_beq: idle to idle2:   case Phase.Idle idle2 -> {¶
Phase_beq: idle2 to preparing:   case Phase.Idle preparing -> { return true
Phase_beq: idle2 to preparing2:   case Phase.Idle preparing2 -> { return true
Phase_beq: preparing to preparing2:   case Phase.Preparing preparing2 -> {¶
Phase_beq: preparing to accepting:   case Phase.Preparing accepting -> {¶
Phase_beq: preparing2 to accepting:   case Phase.Preparing accepting -> { return true
Phase_beq: preparing2 to accepting2:   case Phase.Preparing accepting2 -> { return true
Phase_beq: done3 to done5:   case Phase.Done done5 -> {¶
Phase_beq: done3 to x:   case Phase.Done x -> {¶
Phase_beq: idle to x2:   case Phase.Idle x2 -> { return false
Phase_beq: idle to idle2:   case Phase.Idle idle2 -> { return false
Phase_beq: preparing to preparing2:   case Phase.Preparing preparing2 -> { return false
Phase_beq: preparing to accepting:   case Phase.Preparing accepting -> { return false
Phase_beq: accepting to accepting2:   case Phase.Accepting accepting2 -> { return false
Phase_beq: accepting to v:   case Phase.Accepting v -> { return false
Phase_beq: done5 to x:   case Phase.Done x -> { return true
Phase_beq: done5 to idle:   case Phase.Done idle -> { return true
-/
#guard_msgs in
#mutants java Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#mutants java Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
/-- info: accepted: -/
#guard_msgs in
#mutants java Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
/-- info: accepted: -/
#guard_msgs in
#mutants java Small.Fixtures.OptionalFields.text
