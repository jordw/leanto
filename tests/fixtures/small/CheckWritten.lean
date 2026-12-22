import Leanto.Backend.Java.JavaPrint
import Leanto.Backend.Python.PyPrint
import Examples.Cart
import Examples.Money
import Examples.Paxos
import Examples.Validators
import tests.fixtures.small.Fixtures.CallbacksOrder
import tests.fixtures.small.Fixtures.OptionalFields
/-!
# The checks of generated code refuse code that does something else

As CheckRust.lean, for the other languages: each function's text with one word of its body changed, in every way of
`mutants`. The language's check has to refuse all of them, but for those listed, which its compiler or type checker
refuses, or which are in code that nothing reaches.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Verification Leanto.Backend

def symbols : List String := ["===", "!==", ">>>", "==", "!=", "<=", ">=", "&&", "||", ">>", "::", ":=", "->", "=>", "//", "..."]
/-- A text in pieces: words, literals, operators and spaces. -/
partial def pieces (acc : Array String) : List Char → Array String
  | [] => acc
  | '"' :: r =>
    let rec go (s : List Char) : List Char → List Char × List Char
      | '\\' :: c :: r => go (c :: '\\' :: s) r
      | '"' :: r => (('"' :: s).reverse, r)
      | c :: r => go (c :: s) r
      | [] => (s.reverse, [])
    let (s, r) := go ['"'] r
    pieces (acc.push (String.ofList s)) r
  | c :: r =>
    let inWord (c : Char) : Bool := c.isAlphanum || c == '_'
    if inWord c then pieces (acc.push (String.ofList ((c :: r).takeWhile inWord))) ((c :: r).dropWhile inWord)
    else match symbols.find? (·.toList.isPrefixOf (c :: r)) with
      | some s => pieces (acc.push s) ((c :: r).drop s.length)
      | none => pieces (acc.push c.toString) r

def words : List String :=
  ["return", "continue", "next", "if", "else", "elif", "elsif", "end", "while", "case", "when", "switch", "default", "const", "let", "var", "function", "def",
   "func", "for", "and", "or", "not", "is", "in", "unless", "true", "false", "True", "False", "None", "null", "nil", "rt", "Rt", "new", "instanceof", "isinstance",
   "ok", "type", "static", "private", "public", "do", "as", "n"]
/-- The pieces that are in comments, or say a type: a compiler checks those, and the check doesn't look at them. -/
def unread (lang : String) (ps : Array String) : Array Bool := Id.run do
  let at' (i : Nat) : String := ps[i]?.getD ""
  let isWord (w : String) : Bool := w != "" && (w.front.isAlphanum || w.front == '_')
  let mut out := #[]
  let mut comment := false
  let mut declared := false -- after Go's `var x `
  let mut depth := 0 -- in type arguments
  for i in List.range ps.size do
    let w := ps[i]!
    if w == "/" && at' (i + 1) == "*" then comment := true
    if w == "\n" || w == "=" then declared := false
    let opens := match lang with
      | "java" => w == "<" && i > 0 && isWord (at' (i - 1))
      | "go" => w == "[" && (at' (i - 1)).front.isUpper && (at' (i - 2) != "." || at' (i - 3) == "rt")
      | _ => false
    if opens || (depth > 0 && w == (if lang == "go" then "[" else "<")) then depth := depth + 1
    let typed := match lang with
      | "java" => isWord w && !words.contains w && at' (i + 1) == " " && isWord (at' (i + 2)) && !["instanceof"].contains (at' (i + 2)) || (at' (i + 1) == "<")
      | "typescript" => i ≥ 2 && at' (i - 2) == "as"
      | _ => false
    out := out.push (comment || declared || depth > 0 || typed)
    if depth > 0 && w == (if lang == "go" then "]" else ">") then depth := depth - 1
    if comment && w == "/" && at' (i - 1) == "*" then comment := false
    if lang == "go" && w == " " && i ≥ 3 && at' (i - 3) == "var" then declared := true
  return out
/-- `ps` with one piece changed, in each way that this knows. -/
def mutants (lang : String) (ps : Array String) : List (Nat × String × Array String) :=
  -- (types before the body are the compiler's to check)
  let skip := unread lang ps
  let start := ((List.range ps.size).find? fun i => ps[i]! == "\n" && ["{", ":", ")"].contains (ps[i - 1]?.getD "")).getD 0
  let body := ps.toList.drop start
  let isName (upper : Bool) (w : String) : Bool := (if upper then w.front.isUpper else w.front.isLower) && !words.contains w
  let names (upper : Bool) : List String := (body.filter (isName upper)).eraseDups
  let (low, up) := (names false, names true)
  let other (xs : List String) (w : String) : List String := ((xs.dropWhile (· != w)).drop 1 ++ xs.takeWhile (· != w)).take 2
  let swaps : List (String × List String) :=
    [("<", ["<="]), ("<=", ["<"]), (">", [">="]), (">=", [">"]), ("==", ["!="]), ("!=", ["=="]), ("===", ["!=="]), ("!==", ["==="]), ("&&", ["||"]), ("||", ["&&"]),
     ("and", ["or"]), ("or", ["and"]), ("+", ["-", "*"]), ("-", ["+"]), ("*", ["+"]), ("/", ["%"]), ("%", ["/"]), ("//", ["%"]), ("!", [""]), ("not", [""]),
     ("is", ["is not"]), ("if", ["unless"]), ("unless", ["if"]), ("true", ["false"]), ("false", ["true"]), ("True", ["False"]), ("False", ["True"]),
     ("continue", ["pass"]), ("return", [""])]
  (List.range ps.size).drop (start + 1) |>.flatMap fun i =>
    let w := ps[i]!
    let news :=
      if skip[i]! then []
      else if let some ws := swaps.lookup w then ws
      else if w.front == '"' then ["\"x" ++ (w.drop 1).toString]
      else if w.front.isDigit then
        let ds := (w.takeWhile Char.isDigit).toString
        [toString (ds.toNat! + 1) ++ (w.drop ds.length).toString]
      else if isName false w then other low w
      else if isName true w then other up w
      else []
    news.map fun x => (i, s!"{w} to {x}", ps.set! i x)

/-- Each language's check and its printer, which is given what to do with each function. -/
def languages : List (String × Bool × (Check.World → String → JFn → String → Except String Unit) × (Leanto.Frontend.St → List Name → Check.Look → MetaM Unit)) :=
  [("typescript", true, TypeScript.Check.check, fun st roots look => discard <| TypeScript.moduleText st roots "./rt" look),
   ("python", true, Python.Check.check, fun st roots look => discard <| Python.moduleText st roots (look := look)),
   ("ruby", true, Ruby.Check.check, fun st roots look => discard <| Ruby.moduleTexts st roots "M" (look := look)),
   ("java", true, Java.Check.check, fun st roots look => discard <| Java.moduleText st roots "M" (look := look)),
   ("go", false, Go.Check.check, fun st roots look => discard <| Go.moduleText st roots "m" (look := look))]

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

/-! ## typescript: accepted are what `canonical` doesn't reach (`48 !== 48 && …`), and a type error -/
/-- info: accepted: -/
#guard_msgs in
#mutants typescript Examples.Cart.subtotal Examples.Cart.tierPct
/--
info: accepted:
canonical: canonical_all to tail: 48 !== 48 && tail(ds);¶}
canonical: canonical_all to ds: 48 !== 48 && ds(ds);¶}
canonical: ds to head: !== 48 && canonical_all(head);¶}
canonical: ds to canonical_all: !== 48 && canonical_all(canonical_all);¶}
-/
#guard_msgs in
#mutants typescript Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
/--
info: accepted:
Cluster_apply: ! to : .nodes[Number(i)] : null) as
-/
#guard_msgs in
#mutants typescript Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#mutants typescript Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
/-- info: accepted: -/
#guard_msgs in
#mutants typescript Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
/-- info: accepted: -/
#guard_msgs in
#mutants typescript Small.Fixtures.OptionalFields.text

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

/-! ## go: accepted are what `canonical` and `onAccept` don't reach, type errors, and a field of a copy that is still what it was -/
/-- info: accepted: -/
#guard_msgs in
#mutants go Examples.Cart.subtotal Examples.Cart.tierPct
/--
info: accepted:
canonical: canonicalAll to uint64: ) != 48 && uint64(ds)¶}¶
canonical: canonicalAll to ds: ) != 48 && ds(ds)¶}¶
canonical: ds to canonicalAll: != 48 && canonicalAll(canonicalAll)¶}¶
canonical: ds to uint64: != 48 && canonicalAll(uint64)¶}¶
parse: NatOf to IntOf:  *m2 != rt.IntOf(0) {¶
-/
#guard_msgs in
#mutants go Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
/--
info: accepted:
Phase_beq: x3 to x:  {¶			return x.V == x4.V
onAccept: PairOf to MsgAccepted: {¶		return rt.MsgAccepted[NodeCore, *rt.List
onAccept: PairOf to B: {¶		return rt.B[NodeCore, *rt.List
step: a2 to a: Proposal = rt.Some(a.V)¶			return
Cluster_tick: c3 to c6: 		c6.Dropped = c6.Dropped.Add(rt.NatOf
-/
#guard_msgs in
#mutants go Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
/-- info: accepted: -/
#guard_msgs in
#mutants go Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
/-- info: accepted: -/
#guard_msgs in
#mutants go Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
/-- info: accepted: -/
#guard_msgs in
#mutants go Small.Fixtures.OptionalFields.text
