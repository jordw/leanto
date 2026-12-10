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
never suffices (the FNV digest is not a security boundary). -/
def bindingToDigest : Prop :=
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

end Examples.Consent.Spec
