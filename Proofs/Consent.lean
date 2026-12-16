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

theorem bindingToAction : Examples.Consent.Spec.bindingToAction := by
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


theorem dropLeading_spec (xs : List Char) : ∃ a, xs = a ++ dropLeading xs ∧ (∀ c ∈ a, isSpace c = true) ∧
    ∀ c, (dropLeading xs).head? = some c → isSpace c = false := by
  induction xs with
  | nil => exact ⟨[], by simp [dropLeading]⟩
  | cons x xs ih =>
    obtain ⟨a, h1, h2, h3⟩ := ih
    by_cases h : isSpace x = true
    · simp only [dropLeading, h, ite_true]
      exact ⟨x :: a, by rw [List.cons_append, ← h1], by simpa [h] using h2, h3⟩
    · simp only [dropLeading, h]
      exact ⟨[], by simp, by simp, by simpa using h⟩

/-- Trimming takes whitespace off both ends and nothing else, and leaves none there. -/
theorem trimText_spec (s : String) : ∃ a b, s.toList = a ++ (trimText s).toList ++ b ∧
    (∀ c ∈ a, isSpace c = true) ∧ (∀ c ∈ b, isSpace c = true) ∧
    (∀ c, (trimText s).toList.head? = some c → isSpace c = false) ∧
    (∀ c, (trimText s).toList.getLast? = some c → isSpace c = false) := by
  obtain ⟨a, ha, ha', hh⟩ := dropLeading_spec s.toList
  obtain ⟨b, hb, hb', hl⟩ := dropLeading_spec (dropLeading s.toList).reverse
  have e : (trimText s).toList = (dropLeading (dropLeading s.toList).reverse).reverse := by simp [trimText, dropTrailing]
  have hy : dropLeading s.toList = (trimText s).toList ++ b.reverse := by
    rw [e, ← List.reverse_append, ← hb, List.reverse_reverse]
  refine ⟨a, b.reverse, ?_, ha', by simpa using hb', ?_, ?_⟩
  · rw [List.append_assoc, ← hy]; exact ha
  · intro c hc
    apply hh; rw [hy, List.head?_append, hc]; rfl
  · intro c hc
    apply hl; rw [e, List.getLast?_reverse] at hc; exact hc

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
          simpa [resume] using wfInv_afterInput ⟨rq, ph, .asking⟩ (applyEvidence rq ph (.modelClaim "unverified signedLinkChecked evidence")) (inv_applyEvidence rq ph _ hphase)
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
      | _ => cases ev <;> simp [resume, finish, WFInv, hphase]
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
    | _ => cases ev <;> simp [resume, finish, execBudget]
  | executing =>
    cases r with
    | actionDone ok => cases ok <;> simp [resume, finish, execBudget]
    | _ => simp [resume, finish, execBudget]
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
        simpa [resume] using execInv_afterInput ⟨rq, ph, .asking⟩ (applyEvidence rq ph (.modelClaim "unverified signedLinkChecked evidence"))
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
    | _ => cases ev <;> simp [resume, finish, ExecInv]
  | executing =>
    cases r with
    | actionDone ok => cases ok <;> simpa [resume] using execInv_finish ⟨rq, ph, .executing⟩ _
    | _ => simp [resume, finish, ExecInv]
  | notifying o =>
    cases r with
    | notified => simp [resume, ExecInv]
    | _ => simp [resume, ExecInv]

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
    | _ => simp [resume, finish, isExecStep, execBudget, Request.isExecute]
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

/-- (i) While executing, a non-`actionDone` response leaves the state
unchanged and re-issues the side-effect-free `awaitExecution` wait. -/
theorem executingSpuriousIgnored : Examples.Consent.Spec.executingSpuriousIgnored := by
  intro s resp hw hne
  obtain ⟨rq, ph, wt⟩ := s
  simp only [] at hw
  subst hw
  cases resp with
  | actionDone ok => exact absurd rfl (hne ok)
  | _ => simp [resume]

/-- (n) While `.executing`, `actionDone true` finishes as
`executedDone` of this request's action. -/
theorem actionDoneTrueFinishesExecuted :
    Examples.Consent.Spec.actionDoneTrueFinishesExecuted := by
  intro s hw
  obtain ⟨rq, ph, wt⟩ := s
  simp only [] at hw
  subst hw
  simp [resume, finish]

/-- (j/k) A response that does not answer the current wait re-issues
exactly that wait, state unchanged. -/
theorem mismatchedResponsesKeepWaiting :
    Examples.Consent.Spec.mismatchedResponsesKeepWaiting := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s v hw
    obtain ⟨rq, ph, wt⟩ := s
    subst hw
    simp [resume]
  · intro s ok hw
    obtain ⟨rq, ph, wt⟩ := s
    subst hw
    simp [resume]
  · intro s hw
    obtain ⟨rq, ph, wt⟩ := s
    subst hw
    simp [resume]
  · intro s rid dig tok resp hw hne
    obtain ⟨rq, ph, wt⟩ := s
    simp only [] at hw
    subst hw
    cases resp with
    | linkVerdict v => exact absurd rfl (hne v)
    | _ => simp [resume]
  · intro s o resp hw hne
    obtain ⟨rq, ph, wt⟩ := s
    simp only [] at hw
    subst hw
    cases resp with
    | notified => exact absurd rfl hne
    | _ => simp [resume]

/-- (m, one step) A ready-made `signedLinkChecked` delivered as
evidence is downgraded to a model claim. -/
theorem forgedCheckedDowngraded : Examples.Consent.Spec.forgedCheckedDowngraded := by
  intro s rid dig valid hw
  obtain ⟨rq, ph, wt⟩ := s
  simp only [] at hw
  subst hw
  simp [resume]

/-- A valid signed link counted by `hasSignedValid` is a checked-true
evidence item for this request and digest. -/
theorem hasSignedValid_true_mem (rid dig : String) (es : List Evidence)
    (h : hasSignedValid rid dig es = true) :
    ∃ r1 d1, Evidence.signedLinkChecked r1 d1 true ∈ es ∧ r1 = rid ∧ d1 = dig := by
  induction es with
  | nil => simp [hasSignedValid] at h
  | cons x xs ih =>
    cases x with
    | signedLinkChecked r1 d1 v =>
      simp only [hasSignedValid, Bool.or_eq_true] at h
      rcases h with h | hxs
      · simp only [Bool.and_eq_true] at h
        have hv : v = true := h.1.1
        have hr := h.1.2
        have hd := h.2
        have hm : Evidence.signedLinkChecked r1 d1 true ∈
            Evidence.signedLinkChecked r1 d1 v :: xs := by
          rw [hv]
          exact List.mem_cons_self
        exact ⟨r1, d1, hm, eq_of_beq hr, eq_of_beq hd⟩
      · obtain ⟨a, b, hm, ha, hb⟩ := ih hxs
        exact ⟨a, b, by simp [hm], ha, hb⟩
    | _ =>
      obtain ⟨a, b, hm, ha, hb⟩ := ih (by simpa [hasSignedValid] using h)
      exact ⟨a, b, by simp [hm], ha, hb⟩

/-- The evidence carried by a phase (none for denied/expired). -/
def phaseEvidence : Phase → List Evidence
  | .pending es => es
  | .granted es => es
  | .executed es => es
  | .denied _ => []
  | .expired => []

/-- No valid checked link sits in the phase evidence. This is the
invariant a forged `signedLinkChecked` would break: in a workflow run
it can only be established by a `linkVerdict true`. -/
def SignedFree (ph : Phase) : Prop :=
  ∀ rid dig, Evidence.signedLinkChecked rid dig true ∉ phaseEvidence ph

/-- `SignedFree` of the state a step awaits (trivial when done). -/
def stepSignedFree : Step State Request Outcome → Prop
  | .await st _ => SignedFree st.phase
  | .done _ => True

theorem stepSignedFree_afterInput (s : State) (ph : Phase) (h : SignedFree ph) :
    stepSignedFree (afterInput s ph) := by
  cases ph <;> simp [afterInput, finish, stepSignedFree, SignedFree, phaseEvidence] at h ⊢ <;> exact h

theorem signedFree_applyEvidence_of_ne (r : ConsentRequest) (ph : Phase) (ev : Evidence)
    (hne : ∀ rid dig, ev ≠ Evidence.signedLinkChecked rid dig true)
    (h : SignedFree ph) : SignedFree (applyEvidence r ph ev) := by
  cases ph with
  | pending es =>
    cases hdec : decideConsent r.policy r.action (es ++ [ev]) <;>
      simp [applyEvidence, stepPhase, hdec, SignedFree, phaseEvidence] at h ⊢
    · intro rid dig
      exact ⟨h rid dig, fun he => hne rid dig he.symm⟩
    · intro rid dig
      exact ⟨h rid dig, fun he => hne rid dig he.symm⟩
  | granted es => simpa [applyEvidence, stepPhase, SignedFree, phaseEvidence] using h
  | denied _ => trivial
  | expired => trivial
  | executed es => simpa [applyEvidence, stepPhase, SignedFree, phaseEvidence] using h

theorem signedFree_stepPhase_tick_execute (r : ConsentRequest) (ph : Phase) (inp : Input)
    (h : SignedFree ph) (hinp : ∀ ev, inp ≠ .evidence ev) :
    SignedFree (stepPhase r ph inp).1 := by
  cases ph with
  | pending es =>
    cases inp with
    | evidence ev => exact absurd rfl (hinp ev)
    | tick now => by_cases hn : now ≥ r.expiresAt <;> simp [stepPhase, hn, SignedFree, phaseEvidence] at h ⊢ <;> exact h
    | execute act now => by_cases hn : now ≥ r.expiresAt <;> simp [stepPhase, hn, SignedFree, phaseEvidence] at h ⊢ <;> exact h
  | granted es =>
    cases inp with
    | evidence ev => exact absurd rfl (hinp ev)
    | tick now => by_cases hn : now ≥ r.expiresAt <;> simp [stepPhase, hn, SignedFree, phaseEvidence] at h ⊢ <;> exact h
    | execute act now =>
      by_cases hn : now ≥ r.expiresAt <;> by_cases hd : act = r.action <;>
        simp [stepPhase, hn, hd, SignedFree, phaseEvidence] at h ⊢ <;> exact h
  | denied _ => cases inp <;> simp [stepPhase, SignedFree, phaseEvidence]
  | expired => cases inp <;> simp [stepPhase, SignedFree, phaseEvidence]
  | executed es => cases inp <;> simp [stepPhase, SignedFree, phaseEvidence] at h ⊢ <;> exact h

/-- Once the phase is `executed`, the workflow waits only to execute or
to notify — never back at asking (spec l). -/
def ExecWaitingInv : Step State Request Outcome → Prop
  | .await st _ => ∀ es, st.phase = .executed es →
      st.waiting = .executing ∨ ∃ o, st.waiting = .notifying o
  | .done _ => True

theorem applyEvidence_ne_executed (r : ConsentRequest) (ph : Phase) (ev : Evidence)
    (hph : ∀ es, ph ≠ .executed es) : ∀ es, applyEvidence r ph ev ≠ .executed es := by
  cases ph with
  | pending es =>
    cases hdec : decideConsent r.policy r.action (es ++ [ev]) <;>
      simp [applyEvidence, stepPhase, hdec]
  | granted es => simp [applyEvidence, stepPhase]
  | denied _ => simp [applyEvidence, stepPhase]
  | expired => simp [applyEvidence, stepPhase]
  | executed es => exact fun _ _ => (hph es rfl).elim

theorem stepPhase_tick_ne_executed (r : ConsentRequest) (ph : Phase) (now : Nat)
    (hph : ∀ es, ph ≠ .executed es) :
    ∀ es, (stepPhase r ph (.tick now)).1 ≠ .executed es := by
  cases ph with
  | pending es => by_cases hn : now ≥ r.expiresAt <;> simp [stepPhase, hn]
  | granted es => by_cases hn : now ≥ r.expiresAt <;> simp [stepPhase, hn]
  | denied _ => simp [stepPhase]
  | expired => simp [stepPhase]
  | executed es => exact fun _ _ => (hph es rfl).elim

theorem stepPhase_execute_refused_ne_executed (r : ConsentRequest) (ph : Phase)
    (act : ActionDesc) (now : Nat) (why : String)
    (h2 : (stepPhase r ph (.execute act now)).2 = .refused why)
    (hph : ∀ es, ph ≠ .executed es) :
    ∀ es, (stepPhase r ph (.execute act now)).1 ≠ .executed es := by
  cases ph with
  | pending es => by_cases hn : now ≥ r.expiresAt <;> simp [stepPhase, hn]
  | granted es =>
    by_cases hn : now ≥ r.expiresAt <;> by_cases hd : act = r.action <;>
      simp [stepPhase, hn, hd] at h2 ⊢
  | denied _ => simp [stepPhase]
  | expired => simp [stepPhase]
  | executed es => exact fun _ _ => (hph es rfl).elim

theorem execWaitingInv_afterInput (s : State) (ph : Phase)
    (hph : ∀ es, ph ≠ .executed es) : ExecWaitingInv (afterInput s ph) := by
  cases ph with
  | executed es => exact (hph es rfl).elim
  | _ => simp [afterInput, finish, ExecWaitingInv]

theorem execWaitingInv_resume (st : State) (q : Request) (r : Response)
    (h : ExecWaitingInv (.await st q)) : ExecWaitingInv (resume st r) := by
  obtain ⟨rq, ph, wt⟩ := st
  cases wt with
  | asking =>
    have hph : ∀ es, ph ≠ .executed es := by
      intro es he
      have hw := h es he
      simp at hw
    cases r with
    | evidenceReceived ev =>
      cases ev with
      | signedLink rid dig tok =>
        simp only [resume, ExecWaitingInv]
        intro es he
        exact (hph es he).elim
      | userMessage t =>
        simpa [resume] using execWaitingInv_afterInput ⟨rq, ph, .asking⟩ _
          (applyEvidence_ne_executed rq ph _ hph)
      | reaction _ _ =>
        simpa [resume] using execWaitingInv_afterInput ⟨rq, ph, .asking⟩ _
          (applyEvidence_ne_executed rq ph _ hph)
      | signedLinkChecked _ _ _ =>
        simpa [resume] using execWaitingInv_afterInput ⟨rq, ph, .asking⟩ _
          (applyEvidence_ne_executed rq ph _ hph)
      | modelClaim t =>
        simpa [resume] using execWaitingInv_afterInput ⟨rq, ph, .asking⟩ _
          (applyEvidence_ne_executed rq ph _ hph)
    | tick now =>
      simpa [resume] using execWaitingInv_afterInput ⟨rq, ph, .asking⟩ _
        (stepPhase_tick_ne_executed rq ph now hph)
    | executeRequested act now =>
      cases h2 : (stepPhase rq ph (.execute act now)).2 with
      | run =>
        obtain ⟨es, hph2, -, -, hres1⟩ := stepPhase_run rq ph act now h2
        subst hph2
        simp [resume, h2, hres1, ExecWaitingInv]
      | refused why =>
        have hne := stepPhase_execute_refused_ne_executed rq ph act now why h2 hph
        cases h3 : (stepPhase rq ph (.execute act now)).1 <;>
          simp [resume, h2, h3, finish, ExecWaitingInv] at hne ⊢
    | _ =>
      simp only [resume, ExecWaitingInv]
      intro es he
      exact (hph es he).elim
  | verifying ev =>
    have hph : ∀ es, ph ≠ .executed es := by
      intro es he
      have hw := h es he
      simp at hw
    cases r with
    | linkVerdict valid =>
      simpa [resume] using execWaitingInv_afterInput ⟨rq, ph, .verifying ev⟩ _
        (applyEvidence_ne_executed rq ph _ hph)
    | _ =>
      cases ev with
      | signedLink rid dig tok =>
        simp only [resume, ExecWaitingInv]
        intro es he
        exact (hph es he).elim
      | _ => simp [resume, finish, ExecWaitingInv]
  | executing =>
    cases r with
    | actionDone ok => cases ok <;> simp [resume, finish, ExecWaitingInv]
    | _ => simp [resume, ExecWaitingInv]
  | notifying o =>
    cases r with
    | notified => simp [resume, ExecWaitingInv]
    | _ => simp [resume, ExecWaitingInv]

theorem noAskingAfterExecute : Examples.Consent.Spec.noAskingAfterExecute := by
  intro input responses st q hmem hex
  have hall := workflow.steps_invariant ExecWaitingInv input
    (by simp [workflow, start, ExecWaitingInv])
    (fun st q r hh => execWaitingInv_resume st q r hh) responses
  have h := hall _ hmem
  obtain ⟨es, hes⟩ := hex
  have hw := h es hes
  cases hw with
  | inl hw => rw [hw]; simp
  | inr hw => obtain ⟨o, ho⟩ := hw; rw [ho]; simp

/-- A verifying state always carries the signed-link token it is
verifying (the only way `.verifying` is entered). -/
def VerifyingLinkInv : Step State Request Outcome → Prop
  | .await st _ => match st.waiting with
    | .verifying ev => ∃ rid dig tok, ev = .signedLink rid dig tok
    | _ => True
  | .done _ => True

theorem verifyingLinkInv_afterInput (s : State) (ph : Phase) :
    VerifyingLinkInv (afterInput s ph) := by
  cases ph <;> simp [afterInput, finish, VerifyingLinkInv]

theorem stepSignedFree_resume (st : State) (q : Request) (r : Response)
    (hfree : stepSignedFree (.await st q))
    (hver : VerifyingLinkInv (.await st q))
    (hr : r ≠ .linkVerdict true) : stepSignedFree (resume st r) := by
  obtain ⟨rq, ph, wt⟩ := st
  simp only [stepSignedFree] at hfree
  cases wt with
  | asking =>
    cases r with
    | evidenceReceived ev =>
      cases ev with
      | signedLink rid dig tok => simpa [resume, stepSignedFree] using hfree
      | userMessage t =>
        simpa [resume] using stepSignedFree_afterInput _ _
          (signedFree_applyEvidence_of_ne rq ph _ (by intro a b he; cases he) hfree)
      | reaction _ _ =>
        simpa [resume] using stepSignedFree_afterInput _ _
          (signedFree_applyEvidence_of_ne rq ph _ (by intro a b he; cases he) hfree)
      | signedLinkChecked _ _ _ =>
        simpa [resume] using stepSignedFree_afterInput _ _
          (signedFree_applyEvidence_of_ne rq ph _ (by intro a b he; cases he) hfree)
      | modelClaim t =>
        simpa [resume] using stepSignedFree_afterInput _ _
          (signedFree_applyEvidence_of_ne rq ph _ (by intro a b he; cases he) hfree)
    | tick now =>
      simpa [resume] using stepSignedFree_afterInput _ _
        (signedFree_stepPhase_tick_execute rq ph _ hfree (by intro ev he; cases he))
    | executeRequested act now =>
      cases h2 : (stepPhase rq ph (.execute act now)).2 with
      | run =>
        obtain ⟨es, hph, -, -, hres1⟩ := stepPhase_run rq ph act now h2
        subst hph
        simpa [resume, h2, hres1, stepSignedFree, SignedFree, phaseEvidence] using hfree
      | refused why =>
        have hf := signedFree_stepPhase_tick_execute rq ph (.execute act now) hfree
          (by intro ev he; cases he)
        cases h3 : (stepPhase rq ph (.execute act now)).1 <;>
          simpa [resume, h2, h3, finish, stepSignedFree, SignedFree, phaseEvidence] using hf
    | _ => simpa [resume, stepSignedFree] using hfree
  | verifying ev =>
    simp only [VerifyingLinkInv] at hver
    cases r with
    | linkVerdict v =>
      have hv : v = false := by
        cases v with
        | false => rfl
        | true => exact absurd rfl hr
      obtain ⟨rid, dig, tok, hev⟩ := hver
      subst hev
      subst hv
      simpa [resume] using stepSignedFree_afterInput _ _
        (signedFree_applyEvidence_of_ne rq ph _ (by intro a b he; cases he) hfree)
    | _ => cases ev <;> simpa [resume, finish, stepSignedFree] using hfree
  | executing =>
    cases r with
    | actionDone ok => cases ok <;> simpa [resume, finish, stepSignedFree] using hfree
    | _ => simpa [resume, finish, stepSignedFree] using hfree
  | notifying o =>
    cases r with
    | notified => simp [resume, stepSignedFree]
    | _ => simpa [resume, stepSignedFree] using hfree

theorem verifyingLinkInv_resume (st : State) (q : Request) (r : Response)
    (h : VerifyingLinkInv (.await st q)) : VerifyingLinkInv (resume st r) := by
  obtain ⟨rq, ph, wt⟩ := st
  cases wt with
  | asking =>
    cases r with
    | evidenceReceived ev =>
      cases ev with
      | signedLink rid dig tok =>
        simp only [resume, VerifyingLinkInv]
        exact ⟨rid, dig, tok, rfl⟩
      | _ => simpa [resume] using verifyingLinkInv_afterInput _ _
    | tick now => simpa [resume] using verifyingLinkInv_afterInput _ _
    | executeRequested act now =>
      cases h2 : (stepPhase rq ph (.execute act now)).2 with
      | run =>
        obtain ⟨es, hph, -, -, hres1⟩ := stepPhase_run rq ph act now h2
        subst hph
        simp [resume, h2, hres1, VerifyingLinkInv]
      | refused why =>
        cases h3 : (stepPhase rq ph (.execute act now)).1 <;>
          simp [resume, h2, h3, finish, VerifyingLinkInv]
    | _ => simp [resume, VerifyingLinkInv]
  | verifying ev =>
    cases r with
    | linkVerdict valid =>
      simpa [resume] using verifyingLinkInv_afterInput _ _
    | _ =>
      cases ev with
      | signedLink rid dig tok =>
        simp only [resume, VerifyingLinkInv]
        exact ⟨rid, dig, tok, rfl⟩
      | _ => simp [resume, finish, VerifyingLinkInv]
  | executing =>
    cases r with
    | actionDone ok => cases ok <;> simp [resume, finish, VerifyingLinkInv]
    | _ => simp [resume, finish, VerifyingLinkInv]
  | notifying o =>
    cases r with
    | notified => simp [resume, VerifyingLinkInv]
    | _ => simp [resume, VerifyingLinkInv]

/-- The combined invariant for spec m: the workflow invariant, no valid
checked link in the phase evidence, and verifying only a signed link. -/
def SignedInv (input : ConsentRequest) (s : Step State Request Outcome) : Prop :=
  WFInv input s ∧ stepSignedFree s ∧ VerifyingLinkInv s

theorem signedInv_resume (input : ConsentRequest) (st : State) (q : Request)
    (r : Response) (h : SignedInv input (.await st q))
    (hr : r ≠ .linkVerdict true) : SignedInv input (resume st r) :=
  ⟨resume_wfInv input st q r h.1,
    stepSignedFree_resume st q r h.2.1 h.2.2 hr,
    verifyingLinkInv_resume st q r h.2.2⟩

theorem stepsFrom_signedInv_of_noVerdict (input : ConsentRequest) :
    ∀ (rs : List Response) (s : Step State Request Outcome),
      SignedInv input s → (.linkVerdict true) ∉ rs →
      ∀ x ∈ workflow.stepsFrom s rs, SignedInv input x := by
  intro rs
  induction rs with
  | nil =>
    intro s hs _ x hx
    cases s <;> simp [Workflow.stepsFrom] at hx
    · subst hx; exact hs
    · subst hx; exact hs
  | cons r rs ih =>
    intro s hs hnot x hx
    cases s with
    | await st q =>
      simp only [Workflow.stepsFrom, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hs
      · have hr : r ≠ .linkVerdict true := by
          intro he
          subst he
          exact hnot List.mem_cons_self
        have hnot' : (.linkVerdict true) ∉ rs := by
          intro hm
          exact hnot (List.mem_cons_of_mem _ hm)
        exact ih _ (signedInv_resume input st q r hs hr) hnot' x hx
    | done a =>
      simp [Workflow.stepsFrom] at hx
      subst hx
      exact hs

/-- No checked-true link for *this* input (its id and digest) sits in
the phase evidence. Unlike `SignedFree`, a verdict answering a
`verifyLink` for a different id/digest does not break this. -/
def SignedFreeFor (input : ConsentRequest) (ph : Phase) : Prop :=
  Evidence.signedLinkChecked input.action.id input.action.digest true ∉
    phaseEvidence ph

def stepSignedFreeFor (input : ConsentRequest) : Step State Request Outcome → Prop
  | .await st _ => SignedFreeFor input st.phase
  | .done _ => True

def stepEvidence : Step State Request Outcome → List Evidence
  | .await st _ => phaseEvidence st.phase
  | .done _ => []

theorem stepSignedFreeFor_afterInput (input : ConsentRequest) (s : State)
    (ph : Phase) (h : SignedFreeFor input ph) :
    stepSignedFreeFor input (afterInput s ph) := by
  cases ph <;> simp [afterInput, finish, stepSignedFreeFor, SignedFreeFor,
    phaseEvidence] at h ⊢ <;> exact h

theorem signedFreeFor_applyEvidence_of_ne (input : ConsentRequest)
    (r : ConsentRequest) (ph : Phase) (ev : Evidence)
    (hne : ev ≠ Evidence.signedLinkChecked input.action.id input.action.digest true)
    (h : SignedFreeFor input ph) : SignedFreeFor input (applyEvidence r ph ev) := by
  cases ph with
  | pending es =>
    cases hdec : decideConsent r.policy r.action (es ++ [ev]) with
    | grant =>
      simp only [applyEvidence, stepPhase, hdec, SignedFreeFor, phaseEvidence,
        List.mem_append, List.mem_singleton]
      intro he
      rcases he with he | he
      · exact h he
      · exact hne he.symm
    | pending =>
      simp only [applyEvidence, stepPhase, hdec, SignedFreeFor, phaseEvidence,
        List.mem_append, List.mem_singleton]
      intro he
      rcases he with he | he
      · exact h he
      · exact hne he.symm
    | deny why =>
      simp [applyEvidence, stepPhase, hdec, SignedFreeFor, phaseEvidence]
  | granted es => simpa [applyEvidence, stepPhase, SignedFreeFor, phaseEvidence] using h
  | denied _ => simp [applyEvidence, stepPhase, SignedFreeFor, phaseEvidence]
  | expired => simp [applyEvidence, stepPhase, SignedFreeFor, phaseEvidence]
  | executed es => simpa [applyEvidence, stepPhase, SignedFreeFor, phaseEvidence] using h

theorem signedFreeFor_stepPhase_notEvidence (input : ConsentRequest)
    (r : ConsentRequest) (ph : Phase) (inp : Input)
    (h : SignedFreeFor input ph) (hinp : ∀ ev, inp ≠ .evidence ev) :
    SignedFreeFor input (stepPhase r ph inp).1 := by
  cases ph with
  | pending es =>
    cases inp with
    | evidence ev => exact absurd rfl (hinp ev)
    | tick now => by_cases hn : now ≥ r.expiresAt <;> simp [stepPhase, hn, SignedFreeFor, phaseEvidence] at h ⊢ <;> exact h
    | execute act now => by_cases hn : now ≥ r.expiresAt <;> simp [stepPhase, hn, SignedFreeFor, phaseEvidence] at h ⊢ <;> exact h
  | granted es =>
    cases inp with
    | evidence ev => exact absurd rfl (hinp ev)
    | tick now => by_cases hn : now ≥ r.expiresAt <;> simp [stepPhase, hn, SignedFreeFor, phaseEvidence] at h ⊢ <;> exact h
    | execute act now =>
      by_cases hn : now ≥ r.expiresAt <;> by_cases hd : act = r.action <;>
        simp [stepPhase, hn, hd, SignedFreeFor, phaseEvidence] at h ⊢ <;> exact h
  | denied _ => cases inp <;> simp [stepPhase, SignedFreeFor, phaseEvidence]
  | expired => cases inp <;> simp [stepPhase, SignedFreeFor, phaseEvidence]
  | executed es => cases inp <;> simp [stepPhase, SignedFreeFor, phaseEvidence] at h ⊢ <;> exact h

/-- While `.verifying` a signed link, the awaited request is exactly
that token's `verifyLink`. -/
def VerifyingReqInv : Step State Request Outcome → Prop
  | .await st q => ∀ rid dig tok,
      st.waiting = .verifying (.signedLink rid dig tok) →
      q = .verifyLink rid dig tok
  | .done _ => True

theorem verifyingReqInv_afterInput (s : State) (ph : Phase) :
    VerifyingReqInv (afterInput s ph) := by
  cases ph <;> simp [afterInput, finish, VerifyingReqInv]

theorem verifyingReqInv_resume (st : State) (q : Request) (r : Response)
    (h : VerifyingReqInv (.await st q)) : VerifyingReqInv (resume st r) := by
  obtain ⟨rq, ph, wt⟩ := st
  cases wt with
  | asking =>
    cases r with
    | evidenceReceived ev =>
      cases ev with
      | signedLink rid dig tok =>
        simp only [resume, VerifyingReqInv]
        intro x y z hx
        cases hx; rfl
      | _ => simpa [resume] using verifyingReqInv_afterInput _ _
    | tick now => simpa [resume] using verifyingReqInv_afterInput _ _
    | executeRequested act now =>
      cases h2 : (stepPhase rq ph (.execute act now)).2 with
      | run =>
        obtain ⟨es, hph, -, -, hres1⟩ := stepPhase_run rq ph act now h2
        subst hph
        simp [resume, h2, hres1, VerifyingReqInv]
      | refused why =>
        cases h3 : (stepPhase rq ph (.execute act now)).1 <;>
          simp [resume, h2, h3, finish, VerifyingReqInv]
    | _ => simp [resume, VerifyingReqInv]
  | verifying ev =>
    cases r with
    | linkVerdict valid => simpa [resume] using verifyingReqInv_afterInput _ _
    | _ =>
      cases ev with
      | signedLink rid dig tok =>
        simp only [resume, VerifyingReqInv]
        intro x y z hx
        cases hx
        rfl
      | _ => simp [resume, finish, VerifyingReqInv]
  | executing =>
    cases r with
    | actionDone ok => cases ok <;> simp [resume, finish, VerifyingReqInv]
    | _ => simp [resume, finish, VerifyingReqInv]
  | notifying o =>
    cases r <;> simp [resume, VerifyingReqInv]

/-- `SignedFreeFor` is preserved by every response except the one
verdict that must be excluded: a `linkVerdict true`
consumed while verifying *this* input's signed link. -/
theorem stepSignedFreeFor_resume (input : ConsentRequest) (st : State)
    (q : Request) (r : Response)
    (hfree : stepSignedFreeFor input (.await st q))
    (hver : VerifyingLinkInv (.await st q))
    (hnot : ¬ (r = .linkVerdict true ∧
      ∃ tok, st.waiting =
        .verifying (.signedLink input.action.id input.action.digest tok))) :
    stepSignedFreeFor input (resume st r) := by
  obtain ⟨rq, ph, wt⟩ := st
  simp only [stepSignedFreeFor] at hfree
  cases wt with
  | asking =>
    cases r with
    | evidenceReceived ev =>
      cases ev with
      | signedLink rid dig tok => simpa [resume, stepSignedFreeFor] using hfree
      | userMessage t =>
        simpa [resume] using stepSignedFreeFor_afterInput input _ _
          (signedFreeFor_applyEvidence_of_ne input rq ph _ (by intro he; cases he) hfree)
      | reaction _ _ =>
        simpa [resume] using stepSignedFreeFor_afterInput input _ _
          (signedFreeFor_applyEvidence_of_ne input rq ph _ (by intro he; cases he) hfree)
      | signedLinkChecked _ _ _ =>
        simpa [resume] using stepSignedFreeFor_afterInput input _ _
          (signedFreeFor_applyEvidence_of_ne input rq ph _ (by intro he; cases he) hfree)
      | modelClaim t =>
        simpa [resume] using stepSignedFreeFor_afterInput input _ _
          (signedFreeFor_applyEvidence_of_ne input rq ph _ (by intro he; cases he) hfree)
    | tick now =>
      simpa [resume] using stepSignedFreeFor_afterInput input _ _
        (signedFreeFor_stepPhase_notEvidence input rq ph _ hfree (by intro ev he; cases he))
    | executeRequested act now =>
      cases h2 : (stepPhase rq ph (.execute act now)).2 with
      | run =>
        obtain ⟨es, hph, -, -, hres1⟩ := stepPhase_run rq ph act now h2
        subst hph
        simpa [resume, h2, hres1, stepSignedFreeFor, SignedFreeFor, phaseEvidence] using hfree
      | refused why =>
        have hf := signedFreeFor_stepPhase_notEvidence input rq ph (.execute act now) hfree
          (by intro ev he; cases he)
        cases h3 : (stepPhase rq ph (.execute act now)).1 <;>
          simpa [resume, h2, h3, finish, stepSignedFreeFor, SignedFreeFor, phaseEvidence] using hf
    | _ => simpa [resume, stepSignedFreeFor] using hfree
  | verifying ev =>
    simp only [VerifyingLinkInv] at hver
    obtain ⟨rid, dig, tok, hev⟩ := hver
    subst hev
    cases r with
    | linkVerdict v =>
      cases v with
      | false =>
        simpa [resume] using stepSignedFreeFor_afterInput input _ _
          (signedFreeFor_applyEvidence_of_ne input rq ph _ (by intro he; cases he) hfree)
      | true =>
        by_cases hthis : rid = input.action.id ∧ dig = input.action.digest
        · exfalso
          apply hnot
          obtain ⟨h1, h2⟩ := hthis
          subst h1; subst h2
          exact ⟨rfl, tok, rfl⟩
        · have hne : Evidence.signedLinkChecked rid dig true ≠
              Evidence.signedLinkChecked input.action.id input.action.digest true := by
            intro he
            apply hthis
            injection he with h1 h2 _
            exact ⟨h1, h2⟩
          simpa [resume] using stepSignedFreeFor_afterInput input _ _
            (signedFreeFor_applyEvidence_of_ne input rq ph _ hne hfree)
    | _ => simpa [resume, stepSignedFreeFor] using hfree
  | executing =>
    cases r with
    | actionDone ok => cases ok <;> simpa [resume, finish, stepSignedFreeFor] using hfree
    | _ => simpa [resume, finish, stepSignedFreeFor] using hfree
  | notifying o =>
    cases r with
    | notified => simp [resume, stepSignedFreeFor]
    | _ => simpa [resume, stepSignedFreeFor] using hfree

def SignedInvFor (input : ConsentRequest) (s : Step State Request Outcome) : Prop :=
  WFInv input s ∧ stepSignedFreeFor input s ∧ VerifyingLinkInv s ∧ VerifyingReqInv s

theorem signedInvFor_resume (input : ConsentRequest) (st : State) (q : Request)
    (r : Response) (h : SignedInvFor input (.await st q))
    (hnot : ¬ (r = .linkVerdict true ∧
      ∃ tok, st.waiting =
        .verifying (.signedLink input.action.id input.action.digest tok))) :
    SignedInvFor input (resume st r) :=
  ⟨resume_wfInv input st q r h.1,
    stepSignedFreeFor_resume input st q r h.2.1 h.2.2.1 hnot,
    verifyingLinkInv_resume st q r h.2.2.1,
    verifyingReqInv_resume st q r h.2.2.2⟩

/-- Origin of a checked-true link for this input in a step's evidence:
some prefix of the segment's responses ends awaiting this token's
`verifyLink`, and the next response is `linkVerdict true`. -/
theorem stepsFrom_signedOrigin (input : ConsentRequest) :
    ∀ (rs : List Response) (s : Step State Request Outcome),
      SignedInvFor input s →
      ∀ x ∈ workflow.stepsFrom s rs,
        Evidence.signedLinkChecked input.action.id input.action.digest true ∈
          stepEvidence x →
        ∃ (pre post : List Response) (tok : String) (vst : State)
          (pref : List (Step State Request Outcome)),
          rs = pre ++ .linkVerdict true :: post ∧
          vst.request = input ∧
          vst.waiting =
            .verifying (.signedLink input.action.id input.action.digest tok) ∧
          workflow.stepsFrom s pre =
            pref ++ [.await vst
              (.verifyLink input.action.id input.action.digest tok)] := by
  intro rs
  induction rs with
  | nil =>
    intro s hinv x hx hmem
    cases s with
    | await st q =>
      simp [Workflow.stepsFrom] at hx
      subst hx
      exact (hinv.2.1 hmem).elim
    | done a =>
      simp [Workflow.stepsFrom] at hx
      subst hx
      simp [stepEvidence] at hmem
  | cons r rs ih =>
    intro s hinv x hx hmem
    cases s with
    | done a =>
      simp [Workflow.stepsFrom] at hx
      subst hx
      simp [stepEvidence] at hmem
    | await st q =>
      simp only [Workflow.stepsFrom, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (hinv.2.1 hmem).elim
      · by_cases hthis : r = .linkVerdict true ∧
            ∃ tok, st.waiting =
              .verifying (.signedLink input.action.id input.action.digest tok)
        · obtain ⟨rfl, tok, hwait⟩ := hthis
          have hq : q = .verifyLink input.action.id input.action.digest tok :=
            hinv.2.2.2 input.action.id input.action.digest tok hwait
          have hreq : st.request = input := hinv.1.1
          refine ⟨[], rs, tok, st, [], rfl, hreq, hwait, ?_⟩
          simp [Workflow.stepsFrom, hq]
        · have hinv' := signedInvFor_resume input st q r hinv hthis
          obtain ⟨pre, post, tok, vst, pref, hdecomp, hreq, hwait, hsteps⟩ :=
            ih (resume st r) hinv' x hx hmem
          refine ⟨r :: pre, post, tok, vst, .await st q :: pref, ?_, hreq, hwait, ?_⟩
          · simp [hdecomp]
          · have hcons : workflow.stepsFrom (.await st q) (r :: pre) =
                .await st q :: workflow.stepsFrom (resume st r) pre := rfl
            rw [hcons, hsteps, List.cons_append]

/-- (o, workflow) A non-low request executes only after a `linkVerdict
true` answering this request's own `verifyLink`. -/
theorem signedLinkNeedsVerdict : Examples.Consent.Spec.signedLinkNeedsVerdict := by
  intro input responses htier st a hmem
  have hstart : SignedInvFor input (workflow.start input) := by
    have hd : decideConsent input.policy input.action [] = .pending :=
      decide_pending_of_modelClaims _ _ _ (by simp)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [workflow, start, WFInv, InvPhase, hd, stepSignedFreeFor, SignedFreeFor,
        phaseEvidence, VerifyingLinkInv, VerifyingReqInv]
  have hall := workflow.steps_invariant (WFInv input) input
    (by
      have hd : decideConsent input.policy input.action [] = .pending :=
        decide_pending_of_modelClaims _ _ _ (by simp)
      simp [workflow, start, WFInv, InvPhase, hd])
    (fun st q r hh => resume_wfInv input st q r hh) responses
  have hwf := hall _ hmem
  obtain ⟨hreq, -, hex⟩ := hwf
  obtain ⟨es, hph, hdec, -⟩ := hex a rfl
  rw [hreq] at hdec
  obtain ⟨-, hsuff⟩ := grant_gives input.policy input.action es hdec
  have hsign : hasSignedValid input.action.id input.action.digest es = true := by
    cases ht : tierOf input.policy input.action with
    | low => exact (htier ht).elim
    | medium => simpa [evidenceSuffices, ht] using hsuff
    | high =>
      have h2 : hasSignedValid input.action.id input.action.digest es &&
          (hasUserYes es || hasReactionUp input.action.id es) = true := by
        simpa [evidenceSuffices, ht] using hsuff
      simp only [Bool.and_eq_true] at h2
      exact h2.1
  obtain ⟨r1, d1, hmem2, hr1, hd1⟩ :=
    hasSignedValid_true_mem input.action.id input.action.digest es hsign
  rw [hr1, hd1] at hmem2
  have hmemEv : Evidence.signedLinkChecked input.action.id input.action.digest true ∈
      stepEvidence (.await st (.executeAction a)) := by
    simp [stepEvidence, phaseEvidence, hph, hmem2]
  have hmem' : Step.await st (.executeAction a) ∈
      workflow.stepsFrom (workflow.start input) responses := hmem
  obtain ⟨pre, post, tok, vst, pref, hdecomp, hvreq, hvwait, hsteps⟩ :=
    stepsFrom_signedOrigin input responses _ hstart _ hmem' hmemEv
  refine ⟨pre, post, tok, vst, hdecomp, hvreq, hvwait, ?_⟩
  simp [Workflow.steps, hsteps]

/-- A state waiting `.executing` has the executed phase (spec p). -/
def ExecPhaseInv : Step State Request Outcome → Prop
  | .await st _ => st.waiting = .executing → ∃ es, st.phase = .executed es
  | .done _ => True

theorem execPhaseInv_afterInput (s : State) (ph : Phase) :
    ExecPhaseInv (afterInput s ph) := by
  cases ph <;> simp [afterInput, finish, ExecPhaseInv]

theorem execPhaseInv_resume (st : State) (q : Request) (r : Response)
    (h : ExecPhaseInv (.await st q)) : ExecPhaseInv (resume st r) := by
  obtain ⟨rq, ph, wt⟩ := st
  cases wt with
  | asking =>
    cases r with
    | evidenceReceived ev =>
      cases ev with
      | signedLink _ _ _ => simp [resume, ExecPhaseInv]
      | _ => simpa [resume] using execPhaseInv_afterInput _ _
    | tick now => simpa [resume] using execPhaseInv_afterInput _ _
    | executeRequested act now =>
      cases h2 : (stepPhase rq ph (.execute act now)).2 with
      | run =>
        obtain ⟨es, hph, -, -, hres1⟩ := stepPhase_run rq ph act now h2
        subst hph
        simp [resume, h2, hres1, ExecPhaseInv]
      | refused why =>
        cases h3 : (stepPhase rq ph (.execute act now)).1 <;>
          simp [resume, h2, h3, finish, ExecPhaseInv]
    | _ => simp [resume, ExecPhaseInv]
  | verifying ev =>
    cases r with
    | linkVerdict valid => simpa [resume] using execPhaseInv_afterInput _ _
    | _ =>
      cases ev with
      | signedLink _ _ _ => simp [resume, ExecPhaseInv]
      | _ => simp [resume, finish, ExecPhaseInv]
  | executing =>
    simp only [ExecPhaseInv] at h
    obtain ⟨es, hes⟩ := h trivial
    cases r with
    | actionDone ok => cases ok <;> simp [resume, finish, ExecPhaseInv]
    | _ =>
      simp only [resume, ExecPhaseInv]
      intro _
      exact ⟨es, hes⟩
  | notifying o =>
    cases r with
    | notified => simp [resume, ExecPhaseInv]
    | _ => simp [resume, ExecPhaseInv]

/-- An `awaitExecution` step belongs to this request, carries the
executed phase, waits `.executing`, and names this action's id (spec p). -/
def AwaitInv (input : ConsentRequest) : Step State Request Outcome → Prop
  | .await st q => ∀ aid, q = .awaitExecution aid →
      st.request = input ∧ (∃ es, st.phase = .executed es) ∧
        st.waiting = .executing ∧ aid = input.action.id
  | .done _ => True

theorem awaitInv_afterInput (input : ConsentRequest) (s : State) (ph : Phase) :
    AwaitInv input (afterInput s ph) := by
  cases ph <;> simp [afterInput, finish, AwaitInv]

theorem awaitInv_resume (input : ConsentRequest) (st : State) (q : Request)
    (r : Response) (hw : WFInv input (.await st q))
    (he : ExecPhaseInv (.await st q)) (ha : AwaitInv input (.await st q)) :
    AwaitInv input (resume st r) := by
  obtain ⟨rq, ph, wt⟩ := st
  obtain ⟨hreq, -, -⟩ := hw
  cases wt with
  | asking =>
    cases r with
    | evidenceReceived ev =>
      cases ev with
      | signedLink _ _ _ => simp [resume, AwaitInv]
      | _ => simpa [resume] using awaitInv_afterInput input _ _
    | tick now => simpa [resume] using awaitInv_afterInput input _ _
    | executeRequested act now =>
      cases h2 : (stepPhase rq ph (.execute act now)).2 with
      | run =>
        obtain ⟨es, hph, -, -, hres1⟩ := stepPhase_run rq ph act now h2
        subst hph
        simp [resume, h2, hres1, AwaitInv]
      | refused why =>
        cases h3 : (stepPhase rq ph (.execute act now)).1 <;>
          simp [resume, h2, h3, finish, AwaitInv]
    | _ => simp [resume, AwaitInv]
  | verifying ev =>
    cases r with
    | linkVerdict valid => simpa [resume] using awaitInv_afterInput input _ _
    | _ =>
      cases ev with
      | signedLink _ _ _ => simp [resume, AwaitInv]
      | _ => simp [resume, finish, AwaitInv]
  | executing =>
    simp only [ExecPhaseInv] at he
    obtain ⟨es, hes⟩ := he trivial
    cases r with
    | actionDone ok => cases ok <;> simp [resume, finish, AwaitInv]
    | _ =>
      simp only [resume, AwaitInv]
      intro aid hq
      injection hq with hq'
      have hreq2 : rq = input := hreq
      refine ⟨hreq2, ⟨es, hes⟩, trivial, ?_⟩
      rw [hreq2] at hq'
      exact hq'.symm
  | notifying o =>
    cases r with
    | notified => simp [resume, AwaitInv]
    | _ => simp [resume, AwaitInv]

/-- (p) At most one `executeAction` in total; any number of
`awaitExecution` re-waits after it, each for this request's executed
action. -/
theorem oneExecuteActionManyAwaits :
    Examples.Consent.Spec.oneExecuteActionManyAwaits := by
  constructor
  · intro input responses
    exact singleUse.2 input responses
  · intro input responses st aid hmem
    have hall := workflow.steps_invariant
      (fun s => WFInv input s ∧ ExecPhaseInv s ∧ AwaitInv input s) input
      (by
        have hd : decideConsent input.policy input.action [] = .pending :=
          decide_pending_of_modelClaims _ _ _ (by simp)
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [workflow, start, WFInv, InvPhase, hd, ExecPhaseInv, AwaitInv])
      (fun st q r hh => ⟨resume_wfInv input st q r hh.1,
        execPhaseInv_resume st q r hh.2.1,
        awaitInv_resume input st q r hh.1 hh.2.1 hh.2.2⟩) responses
    have h := hall _ hmem
    exact h.2.2 aid rfl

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

theorem Examples.Consent.bindingToAction :
    Examples.Consent.Spec.bindingToAction :=
  Examples.Consent.Proof.bindingToAction

theorem Examples.Consent.deniedIsTerminal :
    Examples.Consent.Spec.deniedIsTerminal :=
  Examples.Consent.Proof.deniedIsTerminal

theorem Examples.Consent.monotonePolicy :
    Examples.Consent.Spec.monotonePolicy :=
  Examples.Consent.Proof.monotonePolicy

theorem Examples.Consent.filterInvariance :
    Examples.Consent.Spec.filterInvariance :=
  Examples.Consent.Proof.filterInvariance

theorem Examples.Consent.executingSpuriousIgnored :
    Examples.Consent.Spec.executingSpuriousIgnored :=
  Examples.Consent.Proof.executingSpuriousIgnored

theorem Examples.Consent.mismatchedResponsesKeepWaiting :
    Examples.Consent.Spec.mismatchedResponsesKeepWaiting :=
  Examples.Consent.Proof.mismatchedResponsesKeepWaiting

theorem Examples.Consent.noAskingAfterExecute :
    Examples.Consent.Spec.noAskingAfterExecute :=
  Examples.Consent.Proof.noAskingAfterExecute

theorem Examples.Consent.forgedCheckedDowngraded :
    Examples.Consent.Spec.forgedCheckedDowngraded :=
  Examples.Consent.Proof.forgedCheckedDowngraded

theorem Examples.Consent.actionDoneTrueFinishesExecuted :
    Examples.Consent.Spec.actionDoneTrueFinishesExecuted :=
  Examples.Consent.Proof.actionDoneTrueFinishesExecuted

theorem Examples.Consent.signedLinkNeedsVerdict :
    Examples.Consent.Spec.signedLinkNeedsVerdict :=
  Examples.Consent.Proof.signedLinkNeedsVerdict

theorem Examples.Consent.oneExecuteActionManyAwaits :
    Examples.Consent.Spec.oneExecuteActionManyAwaits :=
  Examples.Consent.Proof.oneExecuteActionManyAwaits
