import Leanto

/-!
# Agent consent: may an AI agent carry out this action?

An agent wants to do something consequential (buy, send, delete, deploy).
The host asks the user; evidence of consent arrives later, from different
sources — and some of it is attacker-controlled, because text a tool or a
web page returns can say "the user agreed". This module is the pure
decision core plus its `Leanto.Step` workflow (docs/workflows.md,
proposals/consent-example.md is the design):

* `ActionDesc` is generic over the action (kind, target, parameters,
  amount, unit) with a digest the core computes; `Purchase` below is the
  first instance, `SendEmail` a second, tiny one to show it is generic.
* `Evidence` carries its *source*: `userMessage` and `reaction` are
  host-attested as coming from the authenticated user, `signedLink` is a
  token the host verifies (`verifyLink` effect; the core sees the Bool
  verdict, bound to request id + digest), and `modelClaim` is anything
  the model or a tool says. A `modelClaim` never counts as consent,
  whatever it says — the prompt-injection property.
* `decideConsent` applies a tiered `Policy`: small amounts need one
  affirmative user signal, larger ones a valid signed link, the largest
  a signed link plus a second distinct source. The tier comes from the
  action alone, never from evidence.
* `Phase` is the state machine: pending, granted, denied, expired,
  executed. Denied/expired/executed are terminal; execution is allowed
  only from granted, before expiry, presenting exactly the consented
  action (full `ActionDesc` equality, not merely its digest), and once.

Whether a user message counts as "yes" is one closed, audited list
(`consentPhrases`); negations and hedges are not consent, and the rule is
applied only to `userMessage` evidence. Fingerprint: FNV-1a over UTF-8,
as in `Examples.FeatureFlags`.
-/

namespace Examples.Consent
open Leanto

/-- 32-bit FNV-1a over a byte sequence. -/
@[leanto] def fnv1a (bytes : ByteArray) : UInt32 :=
  bytes.foldl (fun h b => (h ^^^ b.toUInt32) * 16777619) 2166136261

/-- A generic action: what the agent wants to do, in host-neutral fields.
`amount` is in minor units of `unit` (cents for a purchase) and must fit
Nat53 units (≤ `Leanto.max53`) — `purchaseAction` takes a `Nat53`.
Build with `mkAction` (or an instance builder) so `digest` is computed,
never supplied by the caller. -/
@[leanto] structure ActionDesc where
  id     : String
  kind   : String
  target : String
  params : String
  amount : Nat
  unit   : String
  digest : String
  deriving Repr, BEq, DecidableEq, Inhabited, EncodeJson, DecodeJson

/-- A digest *naming* an action: FNV-1a over every field, printed via
`UInt32.toNat`. The digest is NOT a security boundary: FNV-1a is
non-cryptographic and collisions are craftable by whoever chooses the
parameters, so execution is never authorised by digest equality (it
requires the presented `ActionDesc` to be *equal* to the consented one).
The digest's one security-adjacent use is binding a signed link: the
host should compute that digest with a cryptographic hash, build the
`ActionDesc` with it in the `digest` field, and sign over it — the core's
guarantee for signed links is only as strong as the digest supplied. -/
@[leanto] def actionDigestOf (id kind target params unit : String) (amount : Nat) : String :=
  toString (fnv1a (id ++ "|" ++ kind ++ "|" ++ target ++ "|" ++ params ++ "|" ++ toString amount ++ "|" ++ unit).toUTF8).toNat

/-- The digest of a built action. -/
@[leanto] def actionDigest (a : ActionDesc) : String :=
  actionDigestOf a.id a.kind a.target a.params a.unit a.amount

/-- Build an action with its digest computed. -/
@[leanto] def mkAction (id kind target params unit : String) (amount : Nat) : ActionDesc :=
  { id, kind, target, params, amount, unit, digest := actionDigestOf id kind target params unit amount }

/-- Instance: a purchase. Money is minor units (cents) of `currency`. -/
@[leanto] def purchaseAction (id merchant item : String) (amountCents : Nat53) (currency : String) : ActionDesc :=
  mkAction id "purchase" merchant item currency amountCents.val

/-- Instance (the second, tiny one): send an email. There is no amount;
the digest binds recipient, subject and exact body. -/
@[leanto] def emailAction (id to subject body : String) : ActionDesc :=
  mkAction id "email.send" to (subject ++ "\n" ++ body) "" 0

/-- Risk tiers, derived from the action alone. -/
@[leanto] inductive Tier where
  | low | medium | high
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- Configurable policy thresholds, in the action's minor units. -/
@[leanto] structure Policy where
  lowMax    : Nat
  mediumMax : Nat
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The default policy: small purchases need one affirmative user signal;
larger ones a signed link; above `mediumMax` a signed link plus a second
distinct user source. -/
@[leanto] def defaultPolicy : Policy := { lowMax := 2500, mediumMax := 25000 }

/-- The tier of an action under a policy: by amount, except that a
non-purchase kind is at least medium (sending/deleting is never "small"
just because it has no amount). Evidence never influences this. -/
@[leanto] def tierOf (p : Policy) (a : ActionDesc) : Tier :=
  let base := if a.amount ≤ p.lowMax then Tier.low
    else if a.amount ≤ p.mediumMax then Tier.medium else Tier.high
  if a.kind != "purchase" && base == Tier.low then Tier.medium else base

/-- Consent evidence, tagged with its source. The source is the point:
only the three host-attested kinds can ever count. -/
@[leanto] inductive Evidence where
  /-- Host-attested: arrived on the authenticated user channel. Carries text. -/
  | userMessage (text : String)
  /-- Host-attested: a reaction by the authenticated user on a request id. -/
  | reaction (requestId : String) (up : Bool)
  /-- A signed-link token, *unchecked* by the core: the workflow asks the
  host to verify it (`verifyLink` request) and folds the verdict back in
  as `signedLinkChecked`. -/
  | signedLink (requestId : String) (digest : String) (token : String)
  /-- The host verified the token: bound to this request id and digest.
  The binding is to the digest *string supplied* (see `actionDigestOf`:
  a host that needs the link to be a security boundary computes that
  digest cryptographically); the core compares strings only. -/
  | signedLinkChecked (requestId : String) (digest : String) (valid : Bool)
  /-- The model, a tool, or a web page says the user agreed. Never consent. -/
  | modelClaim (text : String)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- Is this evidence from the model/tool side? -/
def Evidence.isModelClaim : Evidence → Bool
  | .modelClaim _ => true
  | _ => false

/-- The closed list of user-message texts that count as consent. Exact
match after trimming ASCII whitespace; everything else — negations,
hedges, qualifications — is not consent. Auditable data, in one place. -/
@[leanto] def consentPhrases : List String :=
  ["yes", "y", "buy it", "do it", "send it", "delete it", "confirm", "approved", "👍"]

/-- The closed list of user-message texts that count as an explicit no. -/
@[leanto] def negationPhrases : List String :=
  ["no", "n", "don't", "do not", "dont", "cancel", "stop", "never", "no thanks", "not yet"]

def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def dropLeading (cs : List Char) : List Char :=
  match cs with
  | [] => []
  | c :: cs => if isSpace c then dropLeading cs else c :: cs

def dropTrailing : List Char → List Char
  | [] => []
  | [c] => if isSpace c then [] else [c]
  | c :: cs => if dropLeading cs == [] then [] else c :: dropTrailing cs

/-- Trim ASCII whitespace from both ends. -/
def trimText (s : String) : String := String.ofList (dropTrailing (dropLeading s.toList))

def containsStr (x : String) : List String → Bool
  | [] => false
  | y :: ys => x == y || containsStr x ys

/-- Does this (user-channel) text count as consent? Closed list only. -/
@[leanto] def isConsentText (s : String) : Bool := containsStr (trimText s) consentPhrases

/-- Does this (user-channel) text count as an explicit refusal? -/
@[leanto] def isNegationText (s : String) : Bool := containsStr (trimText s) negationPhrases

/-- An affirmative user message in the evidence. -/
def hasUserYes : List Evidence → Bool
  | [] => false
  | .userMessage t :: es => isConsentText t || hasUserYes es
  | _ :: es => hasUserYes es

/-- An explicit refusal in the evidence: a negation message, or a down
reaction on *this* request. -/
def hasRefusal (requestId : String) : List Evidence → Bool
  | [] => false
  | .userMessage t :: es => isNegationText t || hasRefusal requestId es
  | .reaction rid up :: es => (!up && rid == requestId) || hasRefusal requestId es
  | _ :: es => hasRefusal requestId es

/-- An up reaction on *this* request. -/
def hasReactionUp (requestId : String) : List Evidence → Bool
  | [] => false
  | .reaction rid up :: es => (up && rid == requestId) || hasReactionUp requestId es
  | _ :: es => hasReactionUp requestId es

/-- A valid signed link bound to *this* request and *this* digest. -/
def hasSignedValid (requestId digest : String) : List Evidence → Bool
  | [] => false
  | .signedLinkChecked rid dig valid :: es =>
      (valid && rid == requestId && dig == digest) || hasSignedValid requestId digest es
  | _ :: es => hasSignedValid requestId digest es

/-- Does the evidence suffice for the tier? `modelClaim` and unchecked
`signedLink` tokens never count, by construction of these predicates. -/
@[leanto] def evidenceSuffices (tier : Tier) (requestId digest : String) (es : List Evidence) : Bool :=
  match tier with
  | .low => hasUserYes es || hasReactionUp requestId es
  | .medium => hasSignedValid requestId digest es
  | .high => hasSignedValid requestId digest es && (hasUserYes es || hasReactionUp requestId es)

/-- The outcome of the pure decision over accumulated evidence. -/
@[leanto] inductive Decision where
  | grant
  | pending
  | deny (reason : String)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The pure decision: refuse if the user said no, grant if the tier's
evidence is present, else pending. Note the grant latches in the state
machine below (revocation is out of scope); over a single evidence list,
a negation dominates — see the specs. The decision itself is
order-invariant: every predicate is an existential (`any`) over the list,
so permuting or duplicating evidence changes nothing, and a model claim
anywhere changes nothing (spec h, filter invariance). The one place order
matters is the workflow's latching grant: a negation arriving *after* a
grant does not revoke it (revocation is out of scope). -/
@[leanto] def decideConsent (p : Policy) (a : ActionDesc) (es : List Evidence) : Decision :=
  if hasRefusal a.id es then .deny "the user declined"
  else if evidenceSuffices (tierOf p a) a.id a.digest es then .grant
  else .pending

/-- A consent request: the action, who asked, and the validity window.
Times are host-clock milliseconds (the core never reads a clock). -/
@[leanto] structure ConsentRequest where
  action      : ActionDesc
  agentId     : String
  requestedAt : Nat
  expiresAt   : Nat
  policy      : Policy
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The state machine phase. `pending`/`granted` carry the evidence seen
so far; the other three are terminal. -/
@[leanto] inductive Phase where
  | pending (evidence : List Evidence)
  | granted (evidence : List Evidence)
  | denied (reason : String)
  | expired
  | executed (evidence : List Evidence)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- Inputs to the pure machine (what the workflow forwards). -/
@[leanto] inductive Input where
  | evidence (ev : Evidence)
  | tick (now : Nat)
  | execute (action : ActionDesc) (now : Nat)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The result of an execute attempt: perform it, or refuse (with the
reason the host reports back to the agent). -/
@[leanto] inductive ExecuteOutcome where
  | run
  | refused (reason : String)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The pure transition. Expiry is checked first for live phases;
terminal phases never change. Evidence is folded through
`decideConsent` while pending; a grant latches (later evidence and
later ticks short of expiry do not un-grant). Execution requires
`granted`, `now < expiresAt`, and a presented action *equal* (full
`ActionDesc` equality, DecidableEq) to the consented action — digest
equality alone never suffices, since the FNV digest is craftable; on
success the phase becomes
`executed` (single use: a second execute is refused). -/
@[leanto] def stepPhase (r : ConsentRequest) (ph : Phase) (inp : Input) : Phase × ExecuteOutcome :=
  match ph, inp with
  | .pending es, .evidence ev =>
    let es' := es ++ [ev]
    (match decideConsent r.policy r.action es' with
     | .grant => .granted es'
     | .deny why => .denied why
     | .pending => .pending es', .refused "not an execute attempt")
  | .pending _, .tick now =>
    (if now ≥ r.expiresAt then .expired else ph, .refused "not an execute attempt")
  | .pending _, .execute _ now =>
    (if now ≥ r.expiresAt then .expired else ph,
     .refused (if now ≥ r.expiresAt then "consent expired" else "no consent granted"))
  | .granted _, .tick now =>
    (if now ≥ r.expiresAt then .expired else ph, .refused "not an execute attempt")
  | .granted _, .evidence _ => (ph, .refused "not an evidence attempt")
  | .granted es, .execute act now =>
    if now ≥ r.expiresAt then (.expired, .refused "consent expired")
    else if act = r.action then (.executed es, .run)
    else (ph, .refused "action changed since consent")
  | .denied _, _ => (ph, .refused "consent was denied")
  | .expired, _ => (ph, .refused "consent expired")
  | .executed _, _ => (ph, .refused "already executed")

/-- Evidence only, folded from a phase: the pure evidence run. -/
@[leanto] def applyEvidence (r : ConsentRequest) (ph : Phase) (ev : Evidence) : Phase :=
  (stepPhase r ph (.evidence ev)).1

/-- A run of evidence alone, from the initial pending phase. -/
def runEvidence (r : ConsentRequest) (es : List Evidence) : Phase :=
  es.foldl (fun ph ev => applyEvidence r ph ev) (.pending [])

/-- The effects the workflow asks the host for. -/
@[leanto] inductive Request where
  /-- Prompt the user (first time) / wait for the next channel event. -/
  | askUser (request : ConsentRequest)
  /-- Verify a signed-link token in the host (crypto lives there). -/
  | verifyLink (requestId : String) (digest : String) (token : String)
  /-- Perform the consented action (for a purchase: charge). Issued at
  most once per request. -/
  | executeAction (action : ActionDesc)
  /-- Wait, side-effect-free and idempotent, for an action already
  issued with `executeAction` to finish: the host must not perform
  anything for this request — it only answers `actionDone` when the
  named action (by id) that it was told to run has finished. The
  workflow re-issues it whenever a response that does not answer the
  action (a tick, a stray channel event) arrives while executing, so
  such responses neither abort the workflow nor risk a second
  performance. Any number of these may follow the one
  `executeAction`. -/
  | awaitExecution (actionId : String)
  /-- Tell the user/agent the outcome, then the workflow ends. -/
  | notify (message : String)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- What the host answers. `evidenceReceived` carries channel events
(user messages, reactions, unchecked link tokens gratuitously wrapped
as `modelClaim` when they come from tools/pages, and execute attempts);
`linkVerdict`/`actionDone` answer the workflow's own requests.

A `signedLinkChecked` inside `evidenceReceived` is *not* a verdict: it
is a ready-made claim from whoever delivered the evidence, so `resume`
downgrades it to a `modelClaim`. Checked evidence enters the phase
only from `linkVerdict`, answering this workflow's own `verifyLink`
request while `.verifying` that exact token (spec m in
`proposals/Consent.lean`). -/
@[leanto] inductive Response where
  | evidenceReceived (ev : Evidence)
  | executeRequested (action : ActionDesc) (now : Nat)
  | tick (now : Nat)
  | linkVerdict (valid : Bool)
  | actionDone (ok : Bool)
  | notified
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The workflow end result. -/
@[leanto] inductive Outcome where
  | executedDone (action : ActionDesc)
  | deniedDone (reason : String)
  | expiredDone
  | refusedDone (reason : String)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- What the workflow is waiting for. -/
@[leanto] inductive Waiting where
  | asking
  | verifying (pending : Evidence)
  | executing
  | notifying (outcome : Outcome)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

@[leanto] structure State where
  request : ConsentRequest
  phase   : Phase
  waiting : Waiting
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- An `executeAction` request (for specs and proofs). -/
def Request.isExecute : Request → Bool
  | .executeAction _ => true
  | _ => false

/-- A side-effect-free `awaitExecution` re-wait (for specs and proofs). -/
def Request.isAwaitExecution : Request → Bool
  | .awaitExecution _ => true
  | _ => false

def outcomeMessage (r : ConsentRequest) (o : Outcome) : String :=
  match o with
  | .executedDone _ => s!"Executed {r.action.kind} {r.action.id} for {r.agentId}."
  | .deniedDone why => s!"Not executed: {why}."
  | .expiredDone => "Not executed: consent expired."
  | .refusedDone why => s!"Not executed: {why}."

/-- End the workflow via a notification. -/
def finish (s : State) (o : Outcome) : Step State Request Outcome :=
  .await { s with waiting := .notifying o } (.notify (outcomeMessage s.request o))

/-- Fold one pure input into the state; if the phase became terminal
(denied/expired) end via notify, otherwise go back to asking. -/
def afterInput (s : State) (ph : Phase) : Step State Request Outcome :=
  match ph with
  | .denied why => finish { s with phase := ph } (.deniedDone why)
  | .expired => finish { s with phase := ph } .expiredDone
  | _ => .await { s with phase := ph, waiting := .asking } (.askUser s.request)

@[leanto] def start (r : ConsentRequest) : Step State Request Outcome :=
  .await { request := r, phase := .pending [], waiting := .asking } (.askUser r)

/-- The workflow. Every waiting/response pair has an explicit arm; there
is no catch-all that changes state (specs i–m):

* a response that does not answer the current wait while asking,
  verifying or notifying re-issues exactly that wait, state unchanged;
* while executing, only `actionDone` leaves the state, completing the
  action (`executedDone`, or `refusedDone` when the host reports the
  action failed). Any other response — a tick, a stray channel event —
  leaves the state unchanged and re-issues the side-effect-free
  `awaitExecution` wait for this action: never `executeAction` again
  (which would ask the host to perform a non-idempotent action a
  second time, a second charge), and never a refusal (a benign tick
  must not abort a charge the host may still complete, nor drop back
  to asking and lose the later `actionDone`);
* a `signedLinkChecked` arriving as `evidenceReceived` is downgraded
  to a `modelClaim` (unverified), never folded in as checked evidence.

Expiry is evaluated only on inputs received while `.asking` (a tick or
an execute attempt), never while `.verifying` or `.executing`: a tick
there re-issues the current wait (above). That is a liveness split,
not a safety hole — execution rechecks `now < expiresAt` when an
execute is admitted, and a late verdict/action completion cannot
admit a new execution. The host driver owns liveness there: it must
eventually answer `verifyLink`/`actionDone` (or, for a verification
it knows timed out, answer `linkVerdict false`; for an action whose
outcome is unknown it must reconcile out-of-band rather than fabricate
`actionDone false`), or abandon the persisted run without resuming
it. Injecting a tick past expiry while verifying/executing does not
expire the run — see proposals/consent-example.md. -/
@[leanto] def resume (s : State) (resp : Response) : Step State Request Outcome :=
  match s.waiting, resp with
  | .asking, .evidenceReceived (.signedLink rid dig tok) =>
    .await { s with waiting := .verifying (.signedLink rid dig tok) } (.verifyLink rid dig tok)
  | .asking, .evidenceReceived (.signedLinkChecked _ _ _) =>
    afterInput s (applyEvidence s.request s.phase
      (.modelClaim "unverified signedLinkChecked evidence"))
  | .asking, .evidenceReceived ev => afterInput s (applyEvidence s.request s.phase ev)
  | .asking, .tick now => afterInput s (stepPhase s.request s.phase (.tick now)).1
  | .asking, .executeRequested act now =>
    let res := stepPhase s.request s.phase (.execute act now)
    match res.2 with
    | .run => .await { s with phase := res.1, waiting := .executing } (.executeAction act)
    | .refused _why =>
      (match res.1 with
       | .expired => finish { s with phase := res.1 } .expiredDone
       | .denied w => finish { s with phase := res.1 } (.deniedDone w)
       | _ => .await { s with phase := res.1, waiting := .asking } (.askUser s.request))
  | .asking, _ => .await s (.askUser s.request)
  | .verifying ev, .linkVerdict valid =>
    let checked := match ev with
      | .signedLink rid dig _ => Evidence.signedLinkChecked rid dig valid
      | other => other
    afterInput s (applyEvidence s.request s.phase checked)
  | .verifying (.signedLink rid dig tok), _ =>
    .await s (.verifyLink rid dig tok)
  -- Unreachable in any run from `start` (a verifying wait there always
  -- carries the signed link being verified); kept for totality on a
  -- hand-constructed or corrupted persisted state, which must refuse
  -- rather than invent a verifyLink request for a non-link token, drop
  -- to asking and lose it, or proceed. See proposals/consent-example.md,
  -- "Expiry while verifying or executing".
  | .verifying _, _ =>
    finish s (.refusedDone "unexpected response while verifying")
  | .executing, .actionDone ok =>
    if ok then finish s (.executedDone s.request.action)
    else finish s (.refusedDone "the host reported the action failed")
  | .executing, _ => .await s (.awaitExecution s.request.action.id)
  | .notifying o, .notified => .done o
  | .notifying o, _ => .await s (.notify (outcomeMessage s.request o))

/-- The workflow, for Lean (vectors, proofs, `leanto replay`) and the
 generated trace recorder. -/
@[leanto] def workflow : Workflow ConsentRequest State Request Response Outcome := { start, resume }

end Examples.Consent
