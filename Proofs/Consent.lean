import proposals.Consent
import Leanto.Specs

/-!
# Proofs of the proposed consent spec (`proposals/Consent.lean`)

The workhorses are append lemmas for the evidence predicates (evidence
only ever grows by appends), an invariant over phases (`InvPhase`: a
pending phase's evidence decides `pending`, a granted/executed phase's
decides `grant`), and two workflow arguments in the
`apps/refund/Proofs/Refund.lean` style: `steps_invariant` for
no-execution-without-consent, and `countP_stepsFrom_le` for single use.
-/

namespace Examples.Consent.Proof
open Examples.Consent Leanto

theorem hasUserYes_append (xs ys : List Evidence) :
    hasUserYes (xs ++ ys) = (hasUserYes xs || hasUserYes ys) := by
  induction xs with
  | nil => simp [hasUserYes]
  | cons x xs ih => cases x <;> simp [hasUserYes, ih, Bool.or_assoc]

theorem hasReactionUp_append (rid : String) (xs ys : List Evidence) :
    hasReactionUp rid (xs ++ ys) = (hasReactionUp rid xs || hasReactionUp rid ys) := by
  induction xs with
  | nil => simp [hasReactionUp]
  | cons x xs ih => cases x <;> simp [hasReactionUp, ih, Bool.or_assoc]

theorem hasSignedValid_append (rid dig : String) (xs ys : List Evidence) :
    hasSignedValid rid dig (xs ++ ys) =
      (hasSignedValid rid dig xs || hasSignedValid rid dig ys) := by
  induction xs with
  | nil => simp [hasSignedValid]
  | cons x xs ih => cases x <;> simp [hasSignedValid, ih, Bool.or_assoc]

theorem hasRefusal_append (rid : String) (xs ys : List Evidence) :
    hasRefusal rid (xs ++ ys) = (hasRefusal rid xs || hasRefusal rid ys) := by
  induction xs with
  | nil => simp [hasRefusal]
  | cons x xs ih => cases x <;> simp [hasRefusal, ih, Bool.or_assoc]

/-- Evidence made only of model claims contains no consent signal and no
refusal: every predicate looks only at the host-attested constructors. -/
theorem predicates_modelClaims (es : List Evidence)
    (h : ∀ ev ∈ es, ev.isModelClaim) (rid dig : String) :
    hasUserYes es = false ∧ hasReactionUp rid es = false ∧
      hasSignedValid rid dig es = false ∧ hasRefusal rid es = false := by
  induction es with
  | nil => simp [hasUserYes, hasReactionUp, hasSignedValid, hasRefusal]
  | cons x xs ih =>
    have hx : x.isModelClaim := h x (by simp)
    have hxs := ih (fun ev hev => h ev (by simp [hev]))
    cases x with
    | userMessage t => simp [Evidence.isModelClaim] at hx
    | reaction _ _ => simp [Evidence.isModelClaim] at hx
    | signedLink _ _ _ => simp [Evidence.isModelClaim] at hx
    | signedLinkChecked _ _ _ => simp [Evidence.isModelClaim] at hx
    | modelClaim t => simp [hasUserYes, hasReactionUp, hasSignedValid, hasRefusal, hxs]

theorem decide_pending_of_modelClaims (p : Policy) (a : ActionDesc) (es : List Evidence)
    (h : ∀ ev ∈ es, ev.isModelClaim) : decideConsent p a es = .pending := by
  obtain ⟨h1, h2, h3, h4⟩ := predicates_modelClaims es h a.id a.digest
  unfold decideConsent
  cases tierOf p a <;> simp [evidenceSuffices, h1, h2, h3, h4]

/-- What a granting decision gives: no refusal in the evidence, and the
tier's sufficient (hence non-model) evidence present. -/
theorem grant_gives (p : Policy) (a : ActionDesc) (es : List Evidence)
    (h : decideConsent p a es = .grant) :
    hasRefusal a.id es = false ∧
      evidenceSuffices (tierOf p a) a.id a.digest es = true := by
  unfold decideConsent at h
  split at h
  · cases h
  · split at h
    · exact ⟨by simp_all, by simp_all⟩
    · cases h

/-- The phase invariant: the evidence carried by a live phase decides
exactly the phase's status. Terminal phases carry no condition (denied,
expired), except executed, which remembers the granting evidence. -/
def InvPhase (r : ConsentRequest) : Phase → Prop
  | .pending es => decideConsent r.policy r.action es = .pending
  | .granted es => decideConsent r.policy r.action es = .grant
  | .denied _ => True
  | .expired => True
  | .executed es => decideConsent r.policy r.action es = .grant

theorem inv_applyEvidence (r : ConsentRequest) (ph : Phase) (ev : Evidence)
    (h : InvPhase r ph) : InvPhase r (applyEvidence r ph ev) := by
  cases ph with
  | pending es =>
    unfold applyEvidence stepPhase
    cases hdec : decideConsent r.policy r.action (es ++ [ev]) <;> simp [hdec, InvPhase]
  | granted es => simpa [applyEvidence, stepPhase] using h
  | denied why => simp [applyEvidence, stepPhase, InvPhase]
  | expired => simp [applyEvidence, stepPhase, InvPhase]
  | executed es => simpa [applyEvidence, stepPhase] using h

theorem inv_stepInput (r : ConsentRequest) (ph : Phase) (inp : Input)
    (h : InvPhase r ph) : InvPhase r (stepPhase r ph inp).1 := by
  cases inp with
  | evidence ev => exact inv_applyEvidence r ph ev h
  | tick now =>
    cases ph with
    | pending es => by_cases hn : now ≥ r.expiresAt <;> simp [stepPhase, hn, InvPhase] at h ⊢ <;> exact h
    | granted es => by_cases hn : now ≥ r.expiresAt <;> simp [stepPhase, hn, InvPhase] at h ⊢ <;> exact h
    | denied _ => simp [stepPhase, InvPhase]
    | expired => simp [stepPhase, InvPhase]
    | executed es => simpa [stepPhase] using h
  | execute act now =>
    cases ph with
    | pending es =>
      by_cases hn : now ≥ r.expiresAt <;> simp [stepPhase, hn, InvPhase] at h ⊢ <;> exact h
    | granted es =>
      by_cases hn : now ≥ r.expiresAt <;> by_cases hd : act = r.action <;>
        simp [stepPhase, hn, hd, InvPhase] at h ⊢ <;> exact h
    | denied _ => simp [stepPhase, InvPhase]
    | expired => simp [stepPhase, InvPhase]
    | executed es => simpa [stepPhase] using h

theorem inv_runEvidence (r : ConsentRequest) (es : List Evidence) :
    InvPhase r (runEvidence r es) := by
  have aux : ∀ (xs : List Evidence) (ph : Phase), InvPhase r ph →
      InvPhase r (xs.foldl (fun p ev => applyEvidence r p ev) ph) := by
    intro xs
    induction xs with
    | nil => intro ph h; simpa using h
    | cons x xs ih =>
      intro ph h
      simp only [List.foldl_cons]
      exact ih _ (inv_applyEvidence r ph x h)
  unfold runEvidence
  apply aux
  exact decide_pending_of_modelClaims r.policy r.action [] (by simp)

/-- A running execute comes only from `granted`, presenting exactly the
consented action (full equality), before expiry, and lands in `executed`
carrying the granted evidence. -/
theorem stepPhase_run (r : ConsentRequest) (ph : Phase) (act : ActionDesc) (now : Nat)
    (h : (stepPhase r ph (.execute act now)).2 = .run) :
    ∃ es, ph = .granted es ∧ act = r.action ∧ now < r.expiresAt ∧
      (stepPhase r ph (.execute act now)).1 = .executed es := by
  cases ph with
  | pending es => simp [stepPhase] at h
  | granted es =>
    simp only [stepPhase] at h ⊢
    split at h
    · simp_all
    · next hn =>
      split at h
      · next hd =>
        refine ⟨es, rfl, hd, by omega, ?_⟩
        simp [show ¬ r.expiresAt ≤ now by omega, hd]
      · simp_all
  | denied _ => simp [stepPhase] at h
  | expired => simp [stepPhase] at h
  | executed _ => simp [stepPhase] at h

theorem runEvidence_modelClaims (r : ConsentRequest) (es : List Evidence)
    (h : ∀ ev ∈ es, ev.isModelClaim) : runEvidence r es = .pending es := by
  have aux : ∀ (xs acc : List Evidence),
      (∀ ev ∈ xs, ev.isModelClaim) → (∀ ev ∈ acc, ev.isModelClaim) →
      xs.foldl (fun p ev => applyEvidence r p ev) (.pending acc) = .pending (acc ++ xs) := by
    intro xs
    induction xs with
    | nil => intro acc _ _; simp
    | cons x xs ih =>
      intro acc hx hacc
      have hx0 : x.isModelClaim := hx x (by simp)
      have hdec : decideConsent r.policy r.action (acc ++ [x]) = .pending := by
        apply decide_pending_of_modelClaims
        intro ev hev
        rw [List.mem_append] at hev
        rcases hev with hev | hev
        · exact hacc ev hev
        · simp at hev; subst hev; exact hx0
      have hxstep : applyEvidence r (.pending acc) x = .pending (acc ++ [x]) := by
        simp [applyEvidence, stepPhase, hdec]
      simp only [List.foldl_cons, hxstep]
      simpa [List.append_assoc] using ih (acc ++ [x]) (fun ev hev => hx ev (by simp [hev])) (by
        intro ev hev; rw [List.mem_append] at hev
        rcases hev with hev | hev
        · exact hacc ev hev
        · simp at hev; subst hev; exact hx0)
  unfold runEvidence
  simpa using aux es [] h (by simp)


/-- The evidence predicates ignore model claims wherever they occur in
the list (filter invariance, spec h): each is an existential over the
host-attested constructors only. -/
theorem hasUserYes_filter (es : List Evidence) :
    hasUserYes (es.filter (fun e => !e.isModelClaim)) = hasUserYes es := by
  induction es with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.filter_cons] <;> split <;> simp_all [hasUserYes, Evidence.isModelClaim]

theorem hasReactionUp_filter (rid : String) (es : List Evidence) :
    hasReactionUp rid (es.filter (fun e => !e.isModelClaim)) =
      hasReactionUp rid es := by
  induction es with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.filter_cons] <;> split <;> simp_all [hasReactionUp, Evidence.isModelClaim]

theorem hasSignedValid_filter (rid dig : String) (es : List Evidence) :
    hasSignedValid rid dig (es.filter (fun e => !e.isModelClaim)) =
      hasSignedValid rid dig es := by
  induction es with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.filter_cons] <;> split <;> simp_all [hasSignedValid, Evidence.isModelClaim]

theorem hasRefusal_filter (rid : String) (es : List Evidence) :
    hasRefusal rid (es.filter (fun e => !e.isModelClaim)) =
      hasRefusal rid es := by
  induction es with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.filter_cons] <;> split <;> simp_all [hasRefusal, Evidence.isModelClaim]

theorem filterInvariance : Examples.Consent.Spec.filterInvariance := by
  intro p a es
  have hs : evidenceSuffices (tierOf p a) a.id a.digest
        (es.filter (fun e => !e.isModelClaim)) =
      evidenceSuffices (tierOf p a) a.id a.digest es := by
    cases tierOf p a <;>
      simp [evidenceSuffices, hasUserYes_filter, hasReactionUp_filter,
        hasSignedValid_filter]
  unfold decideConsent
  rw [hasRefusal_filter, hs]

theorem noExecuteWithoutConsent : Examples.Consent.Spec.noExecuteWithoutConsent := by
  intro r es act now hrun
  obtain ⟨gev, hph, hact, hnow, -⟩ := stepPhase_run r (runEvidence r es) act now hrun
  have hinv := inv_runEvidence r es
  rw [hph] at hinv
  have hdec : decideConsent r.policy r.action gev = .grant := hinv
  obtain ⟨-, hsuff⟩ := grant_gives r.policy r.action gev hdec
  have hdecf : decideConsent r.policy r.action (gev.filter (fun e => !e.isModelClaim)) = .grant := by
    rw [← filterInvariance r.policy r.action gev]
    exact hdec
  obtain ⟨-, hsufff⟩ := grant_gives r.policy r.action _ hdecf
  exact ⟨⟨gev, hph, hsuff, hdec, hdecf, hsufff⟩, hact, hnow⟩

theorem modelClaimNeverGrants : Examples.Consent.Spec.modelClaimNeverGrants := by
  constructor
  · intro r es h
    exact decide_pending_of_modelClaims r.policy r.action es h
  · intro r es gev h heq
    rw [runEvidence_modelClaims r es h] at heq
    cases heq

theorem expiryRespected : Examples.Consent.Spec.expiryRespected := by
  constructor
  · intro r ph act now hn hrun
    cases ph <;> simp [stepPhase, hn] at hrun
  · intro r es now hn
    simp [stepPhase, hn]

theorem bindingToDigest : Examples.Consent.Spec.bindingToDigest := by
  constructor
  · intro r ph act now hrun
    obtain ⟨-, -, hdig, -, -⟩ := stepPhase_run r ph act now hrun
    exact hdig
  · intro r ph act now hne hrun
    obtain ⟨-, -, hdig, -, -⟩ := stepPhase_run r ph act now hrun
    exact hne hdig

theorem deniedIsTerminal : Examples.Consent.Spec.deniedIsTerminal := by
  intro r why inp
  cases inp <;> simp [stepPhase]


theorem containsStr_true_mem (x : String) (xs : List String) :
    containsStr x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [containsStr]
  | cons y ys ih => simp [containsStr, ih]

/-- The consent and negation phrase lists are disjoint, so a consent text
is never a negation (the lists are concrete data). -/
theorem consent_not_negation (s : String) (h : isConsentText s = true) :
    isNegationText s = false := by
  have hmem : trimText s ∈ consentPhrases := (containsStr_true_mem (trimText s) consentPhrases).1 h
  unfold isNegationText
  simp only [consentPhrases, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem monotonePolicy : Examples.Consent.Spec.monotonePolicy := by
  constructor
  · intro p a es ev hmc
    cases ev with
    | modelClaim t =>
      have hr : hasRefusal a.id (es ++ [Evidence.modelClaim t]) = hasRefusal a.id es := by
        simp [hasRefusal_append, hasRefusal]
      have hu : hasUserYes (es ++ [Evidence.modelClaim t]) = hasUserYes es := by
        simp [hasUserYes_append, hasUserYes]
      have hreact : hasReactionUp a.id (es ++ [Evidence.modelClaim t]) =
          hasReactionUp a.id es := by
        simp [hasReactionUp_append, hasReactionUp]
      have hsign : hasSignedValid a.id a.digest (es ++ [Evidence.modelClaim t]) =
          hasSignedValid a.id a.digest es := by
        simp [hasSignedValid_append, hasSignedValid]
      have hs : evidenceSuffices (tierOf p a) a.id a.digest (es ++ [Evidence.modelClaim t]) =
          evidenceSuffices (tierOf p a) a.id a.digest es := by
        cases tierOf p a <;> simp [evidenceSuffices, hu, hreact, hsign]
      unfold decideConsent
      rw [hr, hs]
    | userMessage t => simp [Evidence.isModelClaim] at hmc
    | reaction _ _ => simp [Evidence.isModelClaim] at hmc
    | signedLink _ _ _ => simp [Evidence.isModelClaim] at hmc
    | signedLinkChecked _ _ _ => simp [Evidence.isModelClaim] at hmc
  · intro p a es ev hbear hgrant
    obtain ⟨href, hsuff⟩ := grant_gives p a es hgrant
    have href' : hasRefusal a.id (es ++ [ev]) = false := by
      rw [hasRefusal_append, href]
      rcases hbear with ⟨t, rfl, ht⟩ | ⟨rid, rfl, rfl⟩ | ⟨rid, dig, rfl, rfl, -⟩
      · simp [hasRefusal, consent_not_negation t ht]
      · simp [hasRefusal]
      · simp [hasRefusal]
    have hsuff' : evidenceSuffices (tierOf p a) a.id a.digest (es ++ [ev]) = true := by
      have hmv : hasUserYes (es ++ [ev]) = (hasUserYes es || hasUserYes [ev]) :=
        hasUserYes_append es [ev]
      have hmr : hasReactionUp a.id (es ++ [ev]) =
          (hasReactionUp a.id es || hasReactionUp a.id [ev]) :=
        hasReactionUp_append a.id es [ev]
      have hms : hasSignedValid a.id a.digest (es ++ [ev]) =
          (hasSignedValid a.id a.digest es || hasSignedValid a.id a.digest [ev]) :=
        hasSignedValid_append a.id a.digest es [ev]
      cases ht : tierOf p a <;> rw [ht] at hsuff
      all_goals
        simp only [evidenceSuffices] at hsuff ⊢
        simp only [hmv, hmr, hms]
        cases hhu : hasUserYes es <;> cases hhr : hasReactionUp a.id es <;>
          cases hhs : hasSignedValid a.id a.digest es <;> simp_all
    unfold decideConsent
    simp [href', hsuff']

/-- The workflow invariant: the state keeps the input request, its phase
evidence decides the phase's status, and an `executeAction` step is only
ever issued from an executed phase carrying granting evidence for the
consented digest. -/
def WFInv (input : ConsentRequest) : Step State Request Outcome → Prop
  | .await st q => st.request = input ∧ InvPhase st.request st.phase ∧
      (∀ a, q = .executeAction a → ∃ es, st.phase = .executed es ∧
        decideConsent st.request.policy st.request.action es = .grant ∧
        a = st.request.action)
  | .done _ => True

theorem wfInv_finish (s : State) (o : Outcome) (h : InvPhase s.request s.phase) :
    WFInv s.request (finish s o) := by
  simp [finish, WFInv, h]

theorem wfInv_afterInput (s : State) (ph : Phase) (h : InvPhase s.request ph) :
    WFInv s.request (afterInput s ph) := by
  cases ph <;> simp [afterInput, finish, WFInv, InvPhase] <;> exact h

theorem resume_wfInv (input : ConsentRequest) (st : State) (q : Request) (r : Response)
    (h : WFInv input (.await st q)) : WFInv input (resume st r) := by
  obtain ⟨hreq, hphase, -⟩ := h
  subst hreq
  cases st with
  | mk rq ph wt =>
    cases wt with
    | asking =>
      cases r with
      | evidenceReceived ev =>
        cases ev with
        | signedLink rid dig tok => simp [resume, WFInv, hphase]
        | userMessage t =>
          simpa [resume] using wfInv_afterInput ⟨rq, ph, .asking⟩ (applyEvidence rq ph (.userMessage t)) (inv_applyEvidence rq ph _ hphase)
        | reaction _ _ =>
          simpa [resume] using wfInv_afterInput ⟨rq, ph, .asking⟩ (applyEvidence rq ph (.reaction _ _)) (inv_applyEvidence rq ph _ hphase)
        | signedLinkChecked _ _ _ =>
          simpa [resume] using wfInv_afterInput ⟨rq, ph, .asking⟩ (applyEvidence rq ph (.signedLinkChecked _ _ _)) (inv_applyEvidence rq ph _ hphase)
        | modelClaim t =>
          simpa [resume] using wfInv_afterInput ⟨rq, ph, .asking⟩ (applyEvidence rq ph (.modelClaim t)) (inv_applyEvidence rq ph _ hphase)
      | tick now =>
        simpa [resume] using wfInv_afterInput ⟨rq, ph, .asking⟩ (stepPhase rq ph (.tick now)).1 (inv_stepInput rq ph _ hphase)
      | executeRequested act now =>
        cases h2 : (stepPhase rq ph (.execute act now)).2 with
        | run =>
          obtain ⟨es, hph, hdig, -, hres1⟩ := stepPhase_run rq ph act now h2
          subst hph
          have hdec : decideConsent rq.policy rq.action es = .grant := hphase
          subst hdig
          simp [resume, h2, hres1, WFInv, InvPhase, hdec]
        | refused why =>
          have hinv : InvPhase rq (stepPhase rq ph (.execute act now)).1 :=
            inv_stepInput rq ph _ hphase
          cases h3 : (stepPhase rq ph (.execute act now)).1 <;> rw [h3] at hinv <;>
            simp [resume, h2, h3, finish, WFInv, InvPhase] <;> exact hinv
      | linkVerdict _ => simp [resume, WFInv, hphase]
      | actionDone _ => simp [resume, WFInv, hphase]
      | notified => simp [resume, WFInv, hphase]
    | verifying ev =>
      cases r with
      | linkVerdict valid =>
        have hinv : ∀ checked : Evidence,
            (match ev with
             | .signedLink rid dig _ => Evidence.signedLinkChecked rid dig valid
             | other => other) = checked →
            InvPhase rq (applyEvidence rq ph checked) :=
          fun _ _ => inv_applyEvidence rq ph _ hphase
        cases ev with
        | signedLink rid dig tok =>
          simpa [resume] using wfInv_afterInput ⟨rq, ph, .verifying (.signedLink rid dig tok)⟩ (applyEvidence rq ph (.signedLinkChecked rid dig valid)) (inv_applyEvidence rq ph _ hphase)
        | userMessage t =>
          simpa [resume] using wfInv_afterInput ⟨rq, ph, .verifying (.userMessage t)⟩ (applyEvidence rq ph (.userMessage t)) (inv_applyEvidence rq ph _ hphase)
        | reaction _ _ =>
          simpa [resume] using wfInv_afterInput ⟨rq, ph, .verifying (.reaction _ _)⟩ (applyEvidence rq ph (.reaction _ _)) (inv_applyEvidence rq ph _ hphase)
        | signedLinkChecked _ _ _ =>
          simpa [resume] using wfInv_afterInput ⟨rq, ph, .verifying (.signedLinkChecked _ _ _)⟩ (applyEvidence rq ph (.signedLinkChecked _ _ _)) (inv_applyEvidence rq ph _ hphase)
        | modelClaim t =>
          simpa [resume] using wfInv_afterInput ⟨rq, ph, .verifying (.modelClaim t)⟩ (applyEvidence rq ph (.modelClaim t)) (inv_applyEvidence rq ph _ hphase)
      | _ => simp [resume, WFInv, hphase]
    | executing =>
      cases r with
      | actionDone ok =>
        cases ok <;> simpa [resume] using wfInv_finish ⟨rq, ph, .executing⟩ _ hphase
      | _ => simp [resume, WFInv, hphase]
    | notifying o =>
      cases r with
      | notified => simp [resume, WFInv]
      | _ => simp [resume, WFInv, hphase]

theorem noExecuteInWorkflow : Examples.Consent.Spec.noExecuteInWorkflow := by
  intro input responses st a hmem
  have hall := workflow.steps_invariant (WFInv input) input
    (by
      have hd : decideConsent input.policy input.action [] = .pending :=
        decide_pending_of_modelClaims _ _ _ (by simp)
      simp [workflow, start, WFInv, InvPhase, hd])
    (fun st q r h => resume_wfInv input st q r h) responses
  have h := hall _ hmem
  obtain ⟨hreq, -, hex⟩ := h
  obtain ⟨es, hph, hdec, hact⟩ := hex a rfl
  refine ⟨⟨es, hph, ?_, ?_⟩, ?_, hreq⟩
  · rwa [hreq] at hdec
  · rw [hreq] at hdec
    rw [← filterInvariance input.policy input.action es]
    exact hdec
  · rwa [hreq] at hact

/-- Does this step issue the action? -/
def isExecStep : Step State Request Outcome → Bool
  | .await _ q => Request.isExecute q
  | .done _ => false

/-- Budget for single use: an `executeAction` step itself carries 1 (it
is the one counted step); after execution, with phase `executed` and no
execute request pending, the budget is 0; everywhere else 1. -/
def execBudget : Step State Request Outcome → Nat
  | .await st q => match q with
    | .executeAction _ => 1
    | _ => match st.phase with
      | .executed _ => 0
      | _ => 1
  | .done _ => 0

/-- An execute step is only ever reached with phase `executed` while
waiting for the action's completion. -/
def ExecInv : Step State Request Outcome → Prop
  | .await st q => ∀ a, q = .executeAction a →
      (∃ es, st.phase = .executed es) ∧ st.waiting = .executing
  | .done _ => True

theorem execBudget_le_one (s : Step State Request Outcome) : execBudget s ≤ 1 := by
  cases s with
  | await st q =>
    obtain ⟨rq, ph, wt⟩ := st
    cases q <;> cases ph <;> simp [execBudget]
  | done _ => simp [execBudget]

/-- From an executed phase, no response leads the workflow to budget 1:
it never issues `executeAction` again and never leaves `executed`. -/
theorem execBudget_resume_of_executed (st : State) (r : Response) (es : List Evidence)
    (hph : st.phase = .executed es) : execBudget (resume st r) = 0 := by
  obtain ⟨rq, ph, wt⟩ := st
  subst hph
  cases wt with
  | asking =>
    cases r with
    | evidenceReceived ev => cases ev <;> simp [resume, afterInput, execBudget, applyEvidence, stepPhase]
    | executeRequested _ _ => simp [resume, execBudget, stepPhase]
    | _ => simp [resume, afterInput, execBudget, applyEvidence, stepPhase]
  | verifying ev =>
    cases r with
    | linkVerdict _ => cases ev <;> simp [resume, afterInput, execBudget, applyEvidence, stepPhase]
    | _ => simp [resume, execBudget]
  | executing =>
    cases r with
    | actionDone ok => cases ok <;> simp [resume, finish, execBudget]
    | _ => simp [resume, execBudget]
  | notifying o =>
    cases r <;> simp [resume, execBudget]

theorem execInv_finish (s : State) (o : Outcome) : ExecInv (finish s o) := by
  simp [finish, ExecInv]

theorem execInv_afterInput (s : State) (ph : Phase) : ExecInv (afterInput s ph) := by
  cases ph <;> simp [afterInput, finish, ExecInv]

theorem execInv_resume (st : State) (q : Request) (r : Response)
    (h : ExecInv (.await st q)) : ExecInv (resume st r) := by
  obtain ⟨rq, ph, wt⟩ := st
  cases wt with
  | asking =>
    cases r with
    | evidenceReceived ev =>
      cases ev with
      | signedLink rid dig tok => simp [resume, ExecInv]
      | userMessage t =>
        simpa [resume] using execInv_afterInput ⟨rq, ph, .asking⟩ (applyEvidence rq ph (.userMessage t))
      | reaction _ _ =>
        simpa [resume] using execInv_afterInput ⟨rq, ph, .asking⟩ (applyEvidence rq ph (.reaction _ _))
      | signedLinkChecked _ _ _ =>
        simpa [resume] using execInv_afterInput ⟨rq, ph, .asking⟩ (applyEvidence rq ph (.signedLinkChecked _ _ _))
      | modelClaim t =>
        simpa [resume] using execInv_afterInput ⟨rq, ph, .asking⟩ (applyEvidence rq ph (.modelClaim t))
    | tick now =>
      simpa [resume] using execInv_afterInput ⟨rq, ph, .asking⟩ (stepPhase rq ph (.tick now)).1
    | executeRequested act now =>
      cases h2 : (stepPhase rq ph (.execute act now)).2 with
      | run =>
        obtain ⟨es, hph, -, -, hres1⟩ := stepPhase_run rq ph act now h2
        subst hph
        simp [resume, h2, hres1, ExecInv]
      | refused _ =>
        cases h3 : (stepPhase rq ph (.execute act now)).1 <;>
          simp [resume, h2, h3, ExecInv, afterInput, finish]
    | linkVerdict _ => simp [resume, ExecInv, afterInput]
    | actionDone _ => simp [resume, ExecInv, afterInput]
    | notified => simp [resume, ExecInv, afterInput]
  | verifying ev =>
    cases r with
    | linkVerdict valid =>
      cases ev with
      | signedLink rid dig tok =>
        simpa [resume] using execInv_afterInput ⟨rq, ph, .verifying (.signedLink rid dig tok)⟩ (applyEvidence rq ph (.signedLinkChecked rid dig valid))
      | userMessage t =>
        simpa [resume] using execInv_afterInput ⟨rq, ph, .verifying (.userMessage t)⟩ (applyEvidence rq ph (.userMessage t))
      | reaction _ _ =>
        simpa [resume] using execInv_afterInput ⟨rq, ph, .verifying (.reaction _ _)⟩ (applyEvidence rq ph (.reaction _ _))
      | signedLinkChecked _ _ _ =>
        simpa [resume] using execInv_afterInput ⟨rq, ph, .verifying (.signedLinkChecked _ _ _)⟩ (applyEvidence rq ph (.signedLinkChecked _ _ _))
      | modelClaim t =>
        simpa [resume] using execInv_afterInput ⟨rq, ph, .verifying (.modelClaim t)⟩ (applyEvidence rq ph (.modelClaim t))
    | _ => simp [resume, ExecInv, afterInput]
  | executing =>
    cases r with
    | actionDone ok => cases ok <;> simpa [resume] using execInv_finish ⟨rq, ph, .executing⟩ _
    | _ => simp [resume, ExecInv, afterInput]
  | notifying o =>
    cases r with
    | notified => simp [resume, ExecInv]
    | _ => simp [resume, ExecInv, afterInput]

theorem resume_execInv (st : State) (q : Request) (r : Response)
    (h : ExecInv (.await st q)) :
    ExecInv (resume st r) ∧
      (if isExecStep (.await st q) then 1 else 0) + execBudget (resume st r) ≤
        execBudget (.await st q) := by
  refine ⟨execInv_resume st q r h, ?_⟩
  by_cases hexec : ∃ a, q = .executeAction a
  · obtain ⟨a, rfl⟩ := hexec
    obtain ⟨⟨es, hph⟩, hwt⟩ := h a rfl
    obtain ⟨rq, ph, wt⟩ := st
    subst hph; subst hwt
    cases r with
    | actionDone ok => cases ok <;> simp [resume, finish, isExecStep, execBudget, Request.isExecute]
    | _ => simp [resume, isExecStep, execBudget, Request.isExecute]
  · have hq : Request.isExecute q = false := by
      cases q with
      | executeAction a => exact absurd ⟨a, rfl⟩ hexec
      | _ => rfl
    by_cases hph : ∃ es, st.phase = .executed es
    · obtain ⟨es, hes⟩ := hph
      simp [isExecStep, hq, execBudget_resume_of_executed st r es hes]
    · have hb : execBudget (.await st q) = 1 := by
        obtain ⟨rq, ph, wt⟩ := st
        cases q with
        | executeAction a => exact absurd ⟨a, rfl⟩ hexec
        | _ =>
          cases ph with
          | executed es => exact absurd ⟨es, rfl⟩ hph
          | _ => simp [execBudget]
      simp [isExecStep, hq, hb]
      exact execBudget_le_one _

theorem singleUse : Examples.Consent.Spec.singleUse := by
  constructor
  · intro r es act act2 now now2 hrun
    obtain ⟨gev, -, -, -, h1⟩ := stepPhase_run r (runEvidence r es) act now hrun
    rw [h1]
    simp [stepPhase]
  · intro input responses
    have h := workflow.countP_stepsFrom_le isExecStep execBudget ExecInv
      (fun st q r hh => (resume_execInv st q r hh).1)
      (by intro s hs
          cases s with
          | await st q => cases q <;> simp [isExecStep, execBudget, Request.isExecute]
          | done _ => simp [isExecStep])
      (fun st q r hh => (resume_execInv st q r hh).2) responses (workflow.start input)
      (by simp [workflow, start, ExecInv])
    have hb : execBudget (workflow.start input) ≤ 1 := by
      simp [workflow, start, execBudget]
    have hlen : ((workflow.requests input responses).filter Request.isExecute).length =
        (workflow.steps input responses).countP isExecStep := by
      simp only [Workflow.requests, Workflow.steps]
      generalize workflow.stepsFrom (workflow.start input) responses = ss
      induction ss with
      | nil => rfl
      | cons s ss ih =>
        cases s with
        | await st q => cases h : Request.isExecute q <;> simp_all [isExecStep]
        | done _ => simp_all [isExecStep]
    simp only [Workflow.steps] at hlen
    omega

end Examples.Consent.Proof

theorem Examples.Consent.noExecuteWithoutConsent :
    Examples.Consent.Spec.noExecuteWithoutConsent :=
  Examples.Consent.Proof.noExecuteWithoutConsent

theorem Examples.Consent.noExecuteInWorkflow :
    Examples.Consent.Spec.noExecuteInWorkflow :=
  Examples.Consent.Proof.noExecuteInWorkflow

theorem Examples.Consent.modelClaimNeverGrants :
    Examples.Consent.Spec.modelClaimNeverGrants :=
  Examples.Consent.Proof.modelClaimNeverGrants

theorem Examples.Consent.expiryRespected :
    Examples.Consent.Spec.expiryRespected :=
  Examples.Consent.Proof.expiryRespected

theorem Examples.Consent.singleUse :
    Examples.Consent.Spec.singleUse :=
  Examples.Consent.Proof.singleUse

theorem Examples.Consent.bindingToDigest :
    Examples.Consent.Spec.bindingToDigest :=
  Examples.Consent.Proof.bindingToDigest

theorem Examples.Consent.deniedIsTerminal :
    Examples.Consent.Spec.deniedIsTerminal :=
  Examples.Consent.Proof.deniedIsTerminal

theorem Examples.Consent.monotonePolicy :
    Examples.Consent.Spec.monotonePolicy :=
  Examples.Consent.Proof.monotonePolicy

theorem Examples.Consent.filterInvariance :
    Examples.Consent.Spec.filterInvariance :=
  Examples.Consent.Proof.filterInvariance
