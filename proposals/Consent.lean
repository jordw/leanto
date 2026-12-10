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
   with the consented digest, before expiry. The same holds in the
   workflow: every `executeAction` step carries a state whose evidence
   decided `grant` for this request.
b. **A model claim never grants (prompt injection).** Evidence made only
   of `modelClaim`s decides `pending`, never `grant`/`denied`-by-evidence,
   and a run of only model claims never reaches `granted`.
c. **Expiry is respected.** No execute attempt at or after `expiresAt`
   runs, whatever the phase; a tick at/after `expiresAt` expires a live
   (pending or granted) phase.
d. **Single use.** After an execute runs, the phase is `executed` and no
   later execute runs; in the workflow there is at most one
   `executeAction` request per consent request.
e. **Binding to the digest.** A running execute presents exactly the
   consented action's digest; a changed action (different digest) never
   runs on old consent.
f. **Denied is terminal.** From `denied`, every input leaves the phase
   `denied` (and so refused).
g. **The policy is monotone, and blind to model claims.** Adding a
   consent-bearing evidence item to a granting list keeps the grant;
   adding a `modelClaim` never changes any decision.
-/

namespace Examples.Consent.Spec
open Examples.Consent Leanto

/-- (a) Execution implies a granted phase whose evidence sufficed for the
tier (non-model evidence by construction), the same digest, and
`now < expiresAt`. -/
def noExecuteWithoutConsent : Prop :=
  ∀ (r : ConsentRequest) (es : List Evidence) (act : ActionDesc) (now : Nat),
    (stepPhase r (runEvidence r es) (.execute act now)).2 = .run →
      (∃ gev, runEvidence r es = .granted gev ∧
        evidenceSuffices (tierOf r.policy r.action) r.action.id r.action.digest gev = true ∧
        decideConsent r.policy r.action gev = .grant) ∧
      act.digest = r.action.digest ∧ now < r.expiresAt

/-- (a, workflow) Every `executeAction` step in a run carries a state that
already executed on evidence that decided `grant` for this request, and
presents the consented digest. -/
def noExecuteInWorkflow : Prop :=
  ∀ (input : ConsentRequest) (responses : List Response) (st : State) (a : ActionDesc),
    Step.await st (.executeAction a) ∈ workflow.steps input responses →
      (∃ es, st.phase = .executed es ∧
        decideConsent input.policy input.action es = .grant) ∧
      a.digest = input.action.digest ∧ st.request = input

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

/-- (e) A running execute presents the consented digest; a different
digest never runs (stated from any phase: only granted can run). -/
def bindingToDigest : Prop :=
  (∀ (r : ConsentRequest) (ph : Phase) (act : ActionDesc) (now : Nat),
    (stepPhase r ph (.execute act now)).2 = .run → act.digest = r.action.digest) ∧
  (∀ (r : ConsentRequest) (ph : Phase) (act : ActionDesc) (now : Nat),
    act.digest ≠ r.action.digest → (stepPhase r ph (.execute act now)).2 ≠ .run)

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

end Examples.Consent.Spec
