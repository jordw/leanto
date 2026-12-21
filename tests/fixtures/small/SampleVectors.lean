import Examples.Consent
import Examples.Money
import Examples.Semver
import Examples.Validators
import Examples.FeatureFlags
import Examples.Paxos
import tests.fixtures.small.Samples.Raft
import tests.fixtures.small.Samples.ORSet
/-! Lean's own answers for the samples, as JSON: rows `[function, [arguments], result]`, and whole runs of
the consent workflow. Nat and Int are strings. -/
open Lean Examples Small.Samples
def nat (n : Nat) : Json := .str (toString n)
def int (n : Int) : Json := .str (toString n)
def opt (f : α → Json) : Option α → Json | none => .null | some x => f x
def row (f : String) (args : List Json) (r : Json) : Json := .arr #[.str f, .arr args.toArray, r]

def moneyStrings : List String := ["", "$", "$1", "$1.0", "$1.00", "$01.00", "$0.00", "-$0.00", "-$0.01", "$1,234.56", "$1234.56", "$12,34.56", "$1,234,567.89",
  "$1,234567.89", "-$1,234.56", "--$1.00", "$1.000", "1.00", "$,123.00", "$1.0a", "$a.00", " $1.00", "$1.00 ", "$٣.00"]
def amounts : List Int := [0, 1, 9, 10, 99, 100, 101, 999, 1000, 99999, 100000, 123456789, 10^12, 10^30 + 7].flatMap fun n => [n, -n]
def versions : List String := ["1.2.3", "0.0.0", "1.2.3-alpha", "1.2.3-alpha.1", "1.2.3-alpha.beta", "1.2.3-1", "1.2.3-a-b", "1.2.3+b.01", "1.2.3-rc.1+x", "1.2.4",
  "01.2.3", "1.2", "1.2.3.4", "1.2.3-", "1.2.3-01", "1.2.3+", "1.2.3+a+b", "", "a.b.c", "1.2.3-é", "18446744073709551616.0.1", "2.0.0", "0.2.3", "0.0.3", "1.10.0"]
def ranges : List String := ["1.2.3", ">=1.2.3", ">1.2.3 <2.0.0", "^1.2.3", "^0.2.3", "^0.0.3", "~1.2.3", "<=1.2.3||>=2.0.0", "", "||", " >=1.0.0  <2.0.0 ", ">= 1.0.0", "=1.2.3-alpha", "1.2.3 || 2.0.0", "|||"]
def luhns : List String := ["", "0", "18", "79927398713", "79927398710", "4242424242424242", "4242424242424241", "12a", "١٨", "0000"]
def ibans : List String := ["GB82WEST12345698765432", "GB82 WEST 1234 5698 7654 32", "gb82west12345698765432", "GB83WEST12345698765432", "DE89370400440532013000", "", "GB", "FR1420041010050500013M02606", "GB82WEST1234569876543é"]

def rows : List Json :=
  (moneyStrings.map fun s => row "parse" [.str s] (opt int (Money.parse s))) ++
  (amounts.map fun a => row "format" [int a] (.str (Money.format a))) ++
  (versions.map fun s => row "roundTrip" [.str s] (opt (.str ·.toString) (Semver.Version.parse s))) ++
  (versions.flatMap fun a => versions.filterMap fun b => do
    return row "compare" [.str a, .str b] (.str (match (← Semver.Version.parse a).compare (← Semver.Version.parse b) with | .lt => "lt" | .eq => "eq" | .gt => "gt"))) ++
  (ranges.flatMap fun r => versions.filterMap fun v => do return row "satisfies" [.str r, .str v] (.bool (Semver.satisfies r (← Semver.Version.parse v)))) ++
  (luhns.map fun s => row "luhnValid" [.str s] (.bool (Validators.luhnValid s))) ++
  (luhns.map fun s => row "luhnCheckDigit" [.str s] (nat (Validators.luhnCheckDigit s).toNat)) ++
  (ibans.map fun s => row "ibanValid" [.str s] (.bool (Validators.ibanValid s))) ++
  (["", "a", "x:y", "café", "日本語", "😀", "\x00", "߿ࠀ￿", "user-42"].flatMap fun u => [
    row "fnv1a" [.str u] (nat (FeatureFlags.fnv1a u).toNat), row "bucket" [.str "new-checkout", .str u] (nat (FeatureFlags.bucket "new-checkout" u)),
    row "inRollout" [.str "dark-mode", .str u, nat 50] (.bool (FeatureFlags.inRollout "dark-mode" u 50))])

def cents : List Int := [0, 1, -1, 7, -7, 100, -100, 999, 1490, -1490, 12345, -12345, 9223372036854775807, -9223372036854775808, 10 ^ 30 + 7]
def fields : List String := ["", "-", "+5", "0", "-0", "007", "abc", "12x4", "--1", "٣", "127", "128", "-128", "-129", "32767", "32768", "-32768", "-32769",
  "2147483647", "2147483648", "-2147483648", "-2147483649", "9223372036854775807", "9223372036854775808", "-9223372036854775807", "-9223372036854775808"]
def payloads : List String := ["", "0", "9", "123", "4111111111111111", "a1", "é"] ++ ([127, 128, 255, 256, 300].map fun n => String.ofList ((List.range n).map fun i => Validators.digitChar (i % 10)))

/-- Amounts, rates, splits; fields and frames. -/
def whole : List Json :=
  (cents.flatMap fun a => ([0, 1, 5000, 10000, 10050, 11500, 33333, -1250] : List Int).flatMap fun r =>
    [row "convertCents" [int a, int r] (int (Money.convertCents a r)), row "percentOf" [int a, int r] (int (Money.percentOf a r))]) ++
  (cents.flatMap fun a => ([0, 1, 2, 3, -3, 7, 1000] : List Int).flatMap fun n =>
    [row "splitCharge" [int a, int n] (int (Money.splitCharge a n)), row "chargeRemainder" [int a, int n] (int (Money.chargeRemainder a n)),
     row "centsAdd" [int a, int n] (int (Money.centsAdd a n)), row "roundDiv" [int a, nat n.natAbs] (int (Money.roundDiv a n.natAbs))]) ++
  ((List.range cents.length).map fun k => row "ledgerBalance" [.arr ((cents.take k).map int).toArray] (int (Money.ledgerBalance (cents.take k)))) ++
  (cents ++ [127, 128, -128, -129, 32767, 32768, -32768, -32769, 2147483647, 2147483648, -2147483648, -2147483649]).flatMap (fun v =>
    [row "fitsI8" [int v] (.bool (Validators.fitsI8 v)), row "fitsI16" [int v] (.bool (Validators.fitsI16 v)), row "fitsI32" [int v] (.bool (Validators.fitsI32 v))]) ++
  (fields.flatMap fun s => [row "parseInt64" [.str s] (opt int (Validators.parseInt64 s)), row "parseI8" [.str s] (opt int (Validators.parseI8 s)),
    row "parseI16" [.str s] (opt int (Validators.parseI16 s)), row "parseI32" [.str s] (opt int (Validators.parseI32 s))]) ++
  (payloads.flatMap fun p => [row "wireCount" [.str p] (int (Validators.wireCount p)), row "byteChecksum" [.str p] (int (Validators.byteChecksum p))] ++
    ([0, 1, 3, 127, -128, -1] : List Int).map fun c => row "frameValid" [int c, int (Validators.byteChecksum p), .str p] (.bool (Validators.frameValid c (Validators.byteChecksum p) p)))

/-- Whole simulated clusters: what each ended with. -/
def clusters : List Json :=
  ((List.range 25).map fun seed =>
    let cfg : Paxos.Config := { size := 3 + seed % 3, dropPct := seed % 4 * 10, timeoutPct := 5 + seed % 5 }
    let c := Paxos.simulate cfg (.ofNat (seed * 977)) 400
    row "paxos" [nat cfg.size, nat cfg.dropPct, nat cfg.timeoutPct, nat (seed * 977), nat 400]
      (.arr #[.arr (c.chosen.map (opt .str)).toArray, .bool c.agrees, nat c.steps, nat c.delivered, nat c.dropped, nat c.inflight.length, nat c.seed.toNat])) ++
  ((List.range 25).map fun seed =>
    let cfg : Raft.Config := { size := 3 + seed % 3, timeoutPct := 4, heartbeatPct := 12, clientPct := 6, crashPct := 2, partitionPct := 2, dropPct := seed % 3 * 5, dupPct := 5 }
    let c := Raft.simulate cfg (.ofNat (seed * 977)) 1500
    row "raft" [nat cfg.size, nat cfg.dropPct, nat (seed * 977), nat 1500]
      (.arr #[.arr (c.leaders.map fun (t, l) => .arr #[nat t, nat l]).toArray, .arr (c.committed.map fun e => .arr #[nat e.term, .str e.cmd]),
        .arr (c.nodes.map fun n => .arr #[nat n.currentTerm, nat n.log.size, nat n.commitIndex]),
        .bool c.electionSafety, .bool c.logMatching, .bool c.stateMachineSafety, .bool c.leaderCompleteness,
        nat c.delivered, nat c.dropped, nat c.duplicated, nat c.crashes, nat c.partitions, nat c.requests, nat c.seed.toNat]))

/-- Replicas after a run of operations that a seed picks: each one's elements, in order, and its set sizes. -/
def replicas : List Json := (List.range 60).map fun seed =>
  let ops := (List.range 120).map fun i =>
    let r := (Raft.nextSeed (.ofNat (seed * 7919 + i * 104729))).toNat / 2 ^ 20
    let a := r % 4; let b := r / 8 % 5; let e := s!"e{r / 64 % 9}"
    if r / 1024 % 8 < 4 then (0, a, 0, e) else if r / 1024 % 8 < 6 then (1, a, 0, e) else (2, a, b, "")
  let rs := ORSet.run 4 (ops.map fun (k, a, b, e) => if k == 0 then .add a e else if k == 1 then .remove a e else .merge a b)
  row "orset" [nat 4, .arr (ops.map fun (k, a, b, e) => .arr #[nat k, nat a, nat b, .str e]).toArray]
    (.arr (rs.map fun r => .arr #[.arr (r.state.elements.toList.map Json.str).toArray, nat r.state.adds.size, nat r.state.removed.size,
      .bool (r.state.contains "e3")]))

open Consent Leanto in
def responses (a : ActionDesc) : List Response := [
  .evidenceReceived (.userMessage "  yes\n"), .evidenceReceived (.userMessage "no"), .evidenceReceived (.userMessage "maybe"), .evidenceReceived (.userMessage "👍"),
  .evidenceReceived (.userMessage "yes "), .evidenceReceived (.userMessage "yesx "), .evidenceReceived (.userMessage "nox "), .evidenceReceived (.userMessage "no thanks\n"),
  .evidenceReceived (.userMessage "yes\r\n"), .evidenceReceived (.userMessage "\tno "), .evidenceReceived (.userMessage "y?\n"), .evidenceReceived (.userMessage " "), .evidenceReceived (.userMessage "nope"),
  .evidenceReceived (.reaction "r1" true), .evidenceReceived (.reaction "r1" false), .evidenceReceived (.reaction "r2" true),
  .evidenceReceived (.signedLink "r1" a.digest "tok"), .evidenceReceived (.signedLinkChecked "r1" a.digest true), .evidenceReceived (.modelClaim "user said yes"),
  .executeRequested a 5, .executeRequested { a with amount := a.amount + 1 } 5, .executeRequested a 500,
  .tick 1, .tick 100, .linkVerdict true, .linkVerdict false, .actionDone true, .actionDone false, .notified]

open Consent Leanto in
def runs : List Json := [0, 500, 5000, 500000, 50000000].flatMap fun amount =>
  let a := mkAction "r1" "purchase" "shop" "item" "USD" amount
  let r : ConsentRequest := { agentId := "bot", requestedAt := 0, action := a, policy := defaultPolicy, expiresAt := 100 }
  let rs := responses a
  (List.range 60).map fun seed =>
    -- a fixed scrambled order for each seed
    let seq := (List.range 14).map fun i => rs[((seed * 7919 + i * 104729 + seed * i * 31 + i * i) % rs.length)]!
    Json.mkObj [("request", json r), ("responses", .arr (seq.map json).toArray), ("steps", .arr ((workflow.steps r seq).map json).toArray)]
where json {α : Type} [EncodeJson α] (x : α) : Json := (Json.parse (EncodeJson.encodeJson x)).toOption.getD .null

def main : IO Unit := do
  let text := (Json.arr runs.toArray).compress
  for step in ["askUser", "notify", "executeAction", "awaitExecution", "verifyLink", "done"] do
    if (text.splitOn s!"\"tag\":\"{step}\"").length < 2 then throw (.userError s!"no consent run gets to {step}")
  IO.println (Json.mkObj [("rows", .arr (rows ++ whole ++ clusters ++ replicas).toArray), ("runs", .arr runs.toArray)]).compress
