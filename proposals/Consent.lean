import Examples.Consent

/-!
# Proposed spec: agent consent (`proposals/consent-example.md` is the design)

What the consent core promises, for every request, evidence sequence,
clock reading and host answer. Proved in `Proofs/Consent.lean`; checked
by `leanto check Specs proposals Proofs` exactly as a spec in `Specs/`
would be. Proposed, not adopted: `Specs/` is human-owned.

In plain words:

a. **No execution without consent.** An execute attempt runs only from a
   granted phase whose evidence satisfied the tier policy (which, by
   construction, means non-model evidence: a user yes, an up reaction on
   this request, and/or a valid signed link for this request and digest),
   presenting exactly the consented action (full equality, not merely
   its digest), before expiry. The evidence that granted may *contain*
   model claims, but its non-model part alone decides `grant` and
   suffices (spec a states this filtered form explicitly; spec h).
   The same holds in the workflow: every `executeAction` step carries a
   state whose evidence decided `grant` for this request.
b. **A model claim never grants (prompt injection).** Evidence made only
   of `modelClaim`s decides `pending`, never `grant`/`denied`-by-evidence,
   and a run of only model claims never reaches `granted`.
c. **Expiry is respected.** No execute attempt at or after `expiresAt`
   runs, whatever the phase; a tick at/after `expiresAt` expires a live
   (pending or granted) phase.
d. **Single use.** After an execute runs, the phase is `executed` and no
   later execute runs; in the workflow there is at most one
   `executeAction` request per consent request.
e. **Binding to the action.** A running execute presents exactly the
   consented action (`act = r.action`, full `ActionDesc` equality); any
   different action never runs on old consent. Digest equality alone
   never suffices: the core digest is FNV-1a, non-cryptographic, so a
   collision must not reuse consent. (The digest still names the action
   for signed-link evidence; that binding is only as strong as the
   digest the host supplies — see `actionDigestOf`.)
f. **Denied is terminal.** From `denied`, every input leaves the phase
   `denied` (and so refused).
g. **The policy is monotone, and blind to model claims.** Adding a
   consent-bearing evidence item to a granting list keeps the grant;
   adding a `modelClaim` never changes any decision.
h. **Filter invariance.** Removing every `modelClaim` from anywhere in
   the evidence list never changes the decision. (The pure decision is
   also order-invariant — every predicate is an `any` over the list —
   but a workflow grant latches: a negation after grant does not revoke.)
i. **No lost action (fixed after audit).** `.executing` is left only by
   `actionDone`, answered with the outcome `finish` (`executedDone`,
   or `refusedDone` when the host reports the action failed). Any
   other response while executing — a tick, a stray channel event —
   changes nothing: the state is unchanged and the workflow re-issues
   a *side-effect-free* wait, `awaitExecution action.id`, never
   `executeAction` again. (`awaitExecution` is idempotent by
   contract: the host must not perform anything for it, only answer
   `actionDone` when the action it was originally told to run has
   finished.) Re-issuing `executeAction` itself would risk a second
   charge; ending the workflow on a benign tick would report
   `refused` while the host may still complete the action — the same
   wrong-outcome class as the original silent reset to `.asking`,
   which lost the later `actionDone`. Consequently no step after an
   executed phase is ever back at `.asking` (spec l), there is at
   most one `executeAction` request in flight (spec d/p: at most one
   in total), and any number of `awaitExecution` re-issues may follow
   that one request (spec p).
j. **Every mismatched response has an explicit arm.** A response that
   does not answer the current wait, while `.asking`, `.verifying` a
   signed link, or `.notifying`, re-issues exactly that wait with the
   state unchanged (spec k). There is no catch-all arm that changes
   state.
k. (see j).
l. **No asking after execute.** Once a step's phase is `executed`, its
   waiting is `.executing` or `.notifying`, never `.asking`.
m. **A verified link comes only from the workflow's own round trip.**
   A `signedLinkChecked … true` arriving as `evidenceReceived` is a
   ready-made claim, not a verdict: the workflow downgrades it to a
   `modelClaim` (never consent), so a medium/high purchase cannot
   execute on forged checked evidence. Only a `linkVerdict` answering
   the workflow's own `verifyLink` request (state `.verifying` a
   `signedLink`) can put a `signedLinkChecked` into the phase evidence.
   Spec (o): a medium/high (not low) request executes only after a
   `linkVerdict true` answering *this* request's `verifyLink` — the
   response list splits at that verdict, and the step just before it
   is awaiting `verifyLink input.action.id input.action.digest tok`
   while `.verifying` that same signed link. A `linkVerdict true`
   anywhere else (arriving while asking, or answering a verifyLink
   for another id/digest) does not count.
   (The pure core specs a/g still quantify over evidence lists that may
   contain `signedLinkChecked`; the *workflow* is what now guarantees
   such evidence can only enter via its own verdict.)
p. **One `executeAction`, many `awaitExecution`.** A run issues at most
   one `executeAction` request in total (spec d), and every
   `awaitExecution` step carries the executed phase, is waiting
   `.executing`, is for this request's action id, and belongs to this
   request — the side-effect-free re-waits after that one request.
-/

namespace Examples.Consent.Spec
open Examples.Consent Leanto

/-- (a) Execution implies a granted phase whose evidence sufficed for the
tier, exactly the consented action, and `now < expiresAt`. Stated
explicitly: the *filtered* (non-model) part of the granting evidence
alone decides `grant` and suffices — model claims in the list contribute
nothing to the grant (see h). -/
def noExecuteWithoutConsent : Prop :=
  ∀ (r : ConsentRequest) (es : List Evidence) (act : ActionDesc) (now : Nat),
    (stepPhase r (runEvidence r es) (.execute act now)).2 = .run →
      (∃ gev, runEvidence r es = .granted gev ∧
        evidenceSuffices (tierOf r.policy r.action) r.action.id r.action.digest gev = true ∧
        decideConsent r.policy r.action gev = .grant ∧
        decideConsent r.policy r.action (gev.filter (fun e => !e.isModelClaim)) = .grant ∧
        evidenceSuffices (tierOf r.policy r.action) r.action.id r.action.digest
          (gev.filter (fun e => !e.isModelClaim)) = true) ∧
      act = r.action ∧ now < r.expiresAt

/-- (a, workflow) Every `executeAction` step in a run carries a state that
already executed on evidence that decided `grant` for this request (its
non-model filtered part alone deciding `grant`, h), and presents exactly
the consented action. -/
def noExecuteInWorkflow : Prop :=
  ∀ (input : ConsentRequest) (responses : List Response) (st : State) (a : ActionDesc),
    Step.await st (.executeAction a) ∈ workflow.steps input responses →
      (∃ es, st.phase = .executed es ∧
        decideConsent input.policy input.action es = .grant ∧
        decideConsent input.policy input.action (es.filter (fun e => !e.isModelClaim)) = .grant) ∧
      a = input.action ∧ st.request = input

/-- (b) Only model claims: the decision is `pending` and a run never grants. -/
def modelClaimNeverGrants : Prop :=
  (∀ (r : ConsentRequest) (es : List Evidence),
    (∀ ev ∈ es, ev.isModelClaim) → decideConsent r.policy r.action es = .pending) ∧
  (∀ (r : ConsentRequest) (es : List Evidence) (gev : List Evidence),
    (∀ ev ∈ es, ev.isModelClaim) → runEvidence r es ≠ .granted gev)

/-- (c) At/after expiry no execute runs, and a live phase expires. -/
def expiryRespected : Prop :=
  (∀ (r : ConsentRequest) (ph : Phase) (act : ActionDesc) (now : Nat),
    r.expiresAt ≤ now → (stepPhase r ph (.execute act now)).2 ≠ .run) ∧
  (∀ (r : ConsentRequest) (es : List Evidence) (now : Nat),
    r.expiresAt ≤ now →
      (stepPhase r (.pending es) (.tick now)).1 = .expired ∧
      (stepPhase r (.granted es) (.tick now)).1 = .expired)

/-- (d) Single use, pure and in the workflow (at most one execute request). -/
def singleUse : Prop :=
  (∀ (r : ConsentRequest) (es : List Evidence) (act act2 : ActionDesc) (now now2 : Nat),
    (stepPhase r (runEvidence r es) (.execute act now)).2 = .run →
      (stepPhase r (stepPhase r (runEvidence r es) (.execute act now)).1
        (.execute act2 now2)).2 ≠ .run) ∧
  (∀ (input : ConsentRequest) (responses : List Response),
    ((workflow.requests input responses).filter Request.isExecute).length ≤ 1)

/-- (e) A running execute presents exactly the consented action
(full equality); any different action never runs. Digest equality alone
never suffices (the FNV digest is not a security boundary). Named
`bindingToAction`, not `bindingToDigest`: it states full equality. -/
def bindingToAction : Prop :=
  (∀ (r : ConsentRequest) (ph : Phase) (act : ActionDesc) (now : Nat),
    (stepPhase r ph (.execute act now)).2 = .run → act = r.action) ∧
  (∀ (r : ConsentRequest) (ph : Phase) (act : ActionDesc) (now : Nat),
    act ≠ r.action → (stepPhase r ph (.execute act now)).2 ≠ .run)

/-- (f) Denied is terminal under every input. -/
def deniedIsTerminal : Prop :=
  ∀ (r : ConsentRequest) (why : String) (inp : Input),
    (stepPhase r (.denied why) inp).1 = .denied why

/-- (g) Monotone in consent-bearing evidence; a model claim changes no
decision. A consent-bearing item is a consent user message, an up
reaction on this request, or a valid signed link for this request and
digest (the last three need the action to name them). -/
def monotonePolicy : Prop :=
  (∀ (p : Policy) (a : ActionDesc) (es : List Evidence) (ev : Evidence),
    ev.isModelClaim → decideConsent p a (es ++ [ev]) = decideConsent p a es) ∧
  (∀ (p : Policy) (a : ActionDesc) (es : List Evidence) (ev : Evidence),
    ((∃ t, ev = .userMessage t ∧ isConsentText t = true) ∨
     (∃ rid, ev = .reaction rid true ∧ rid = a.id) ∨
     (∃ rid dig, ev = .signedLinkChecked rid dig true ∧ rid = a.id ∧ dig = a.digest)) →
    decideConsent p a es = .grant → decideConsent p a (es ++ [ev]) = .grant)

/-- (h) Filter invariance: deleting every model claim from anywhere in
the evidence list never changes the decision. -/
def filterInvariance : Prop :=
  ∀ (p : Policy) (a : ActionDesc) (es : List Evidence),
    decideConsent p a es =
      decideConsent p a (es.filter (fun e => !e.isModelClaim))

/-- (i) While `.executing`, only `actionDone` leaves the state (to
`finish`: `executedDone`, or `refusedDone` if the host reports the
action failed). Any other response — a tick or any benign channel
event — leaves the state unchanged and re-issues the side-effect-free
`awaitExecution` wait for this action, never `executeAction` again
(which would risk a second charge) and never a refusal (the host may
still complete the action). -/
def executingSpuriousIgnored : Prop :=
  ∀ (s : State) (resp : Response),
    s.waiting = .executing → (∀ ok, resp ≠ .actionDone ok) →
      resume s resp = .await s (.awaitExecution s.request.action.id)

/-- (j/k) A response that does not answer the current wait re-issues
exactly that wait, state unchanged: `askUser` while asking,
`verifyLink` (same token) while verifying, `notify` (same outcome)
while notifying. No catch-all changes state. -/
def mismatchedResponsesKeepWaiting : Prop :=
  (∀ (s : State) (v : Bool), s.waiting = .asking →
    resume s (.linkVerdict v) = .await s (.askUser s.request)) ∧
  (∀ (s : State) (ok : Bool), s.waiting = .asking →
    resume s (.actionDone ok) = .await s (.askUser s.request)) ∧
  (∀ (s : State), s.waiting = .asking →
    resume s .notified = .await s (.askUser s.request)) ∧
  (∀ (s : State) (rid dig tok : String) (resp : Response),
    s.waiting = .verifying (.signedLink rid dig tok) →
    (∀ v, resp ≠ .linkVerdict v) →
    resume s resp = .await s (.verifyLink rid dig tok)) ∧
  (∀ (s : State) (o : Outcome) (resp : Response),
    s.waiting = .notifying o → resp ≠ .notified →
    resume s resp = .await s (.notify (outcomeMessage s.request o)))

/-- (l) Once the phase is `executed`, the workflow never goes back to
asking: the waiting there is `.executing` or `.notifying`. (This is
what the old catch-all broke: a spurious response while executing
returned to `.asking` with phase `executed`, losing the action.) -/
def noAskingAfterExecute : Prop :=
  ∀ (input : ConsentRequest) (responses : List Response) (st : State) (q : Request),
    Step.await st q ∈ workflow.steps input responses →
      (∃ es, st.phase = .executed es) → st.waiting ≠ .asking

/-- (m, one step) A ready-made `signedLinkChecked` delivered as
`evidenceReceived` while asking is downgraded to a model claim —
never folded into the phase as checked evidence, whatever its `valid`
field says. Only a `linkVerdict` answering the workflow's own
`verifyLink` request can produce checked evidence. -/
def forgedCheckedDowngraded : Prop :=
  ∀ (s : State) (rid dig : String) (valid : Bool),
    s.waiting = .asking →
      resume s (.evidenceReceived (.signedLinkChecked rid dig valid)) =
        afterInput s (applyEvidence s.request s.phase
          (.modelClaim "unverified signedLinkChecked evidence"))

/-- (n) While `.executing`, `actionDone true` completes the workflow
as `executedDone` of this request's action (via `finish`/notify). -/
def actionDoneTrueFinishesExecuted : Prop :=
  ∀ (s : State), s.waiting = .executing →
    resume s (.actionDone true) = finish s (.executedDone s.request.action)

/-- (o, workflow) A request whose tier is not low (medium/high both
require a valid signed link) executes only after a `linkVerdict true`
answering *this* request's `verifyLink`: the responses split as
`pre ++ .linkVerdict true :: post`, and the last step after `pre` is
awaiting `verifyLink input.action.id input.action.digest tok` with
the workflow `.verifying` that exact signed link. A `linkVerdict
true` that arrives while asking, or answers a `verifyLink` for a
different id/digest, is not this verdict and cannot support the
execute — in particular not on a forged `signedLinkChecked … true`. -/
def signedLinkNeedsVerdict : Prop :=
  ∀ (input : ConsentRequest) (responses : List Response),
    tierOf input.policy input.action ≠ .low →
    ∀ (st : State) (a : ActionDesc),
      Step.await st (.executeAction a) ∈ workflow.steps input responses →
        ∃ (pre post : List Response) (tok : String) (vst : State),
          responses = pre ++ .linkVerdict true :: post ∧
          vst.request = input ∧
          vst.waiting =
            .verifying (.signedLink input.action.id input.action.digest tok) ∧
          (workflow.steps input pre).getLast? =
            some (.await vst
              (.verifyLink input.action.id input.action.digest tok))

/-- (p) Exactly the one `executeAction` (at most one in total, spec d),
and any number of side-effect-free `awaitExecution` re-waits after it:
every `awaitExecution` step belongs to this request, carries the
executed phase, waits `.executing`, and names this action's id. -/
def oneExecuteActionManyAwaits : Prop :=
  (∀ (input : ConsentRequest) (responses : List Response),
    ((workflow.requests input responses).filter Request.isExecute).length ≤ 1) ∧
  (∀ (input : ConsentRequest) (responses : List Response) (st : State) (aid : String),
    Step.await st (.awaitExecution aid) ∈ workflow.steps input responses →
      st.request = input ∧ (∃ es, st.phase = .executed es) ∧
        st.waiting = .executing ∧ aid = input.action.id)

end Examples.Consent.Spec
