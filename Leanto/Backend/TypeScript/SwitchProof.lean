import Leanto.Backend.TypeScript.OpProof
/-!
# What the printer decides about statements

How a `switch` is written (`switchS`), what the code before has found (`told`), and which variables some statements leave as they were.
-/
namespace Leanto.Backend.TypeScript
open Leanto.Core Leanto.Verification Correctness.Runtime

/-! ## Equality of trees -/

/-- What `same` compared is equal, by the theorems for the parts. -/
macro "equal" h:ident ps:(ident)* : tactic => do
  let _ := ps
  `(tactic| (simp only [X.same, X.sameL, X.sameF, S.same, S.sameL, S.sameC, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.false_eq_true] at $h:ident))
mutual
theorem X.same_eq (a b : X) (h : X.same a b = true) : a = b := by
  cases a <;> cases b <;> equal h <;> first
    | rfl
    | exact congrArg _ h
    | exact congrArg _ (X.same_eq _ _ h)
    | exact congrArg _ (X.sameL_eq _ _ h)
    | exact congrArg _ (X.sameF_eq _ _ h)
    | rw [h.1, h.2]
    | rw [X.same_eq _ _ h.1, h.2]
    | rw [X.same_eq _ _ h.1, X.same_eq _ _ h.2]
    | rw [X.same_eq _ _ h.1, X.sameL_eq _ _ h.2]
    | rw [h.1.1, X.same_eq _ _ h.1.2, X.same_eq _ _ h.2]
    | rw [X.same_eq _ _ h.1.1, X.same_eq _ _ h.1.2, X.same_eq _ _ h.2]
theorem X.sameL_eq (a b : List X) (h : X.sameL a b = true) : a = b := by
  cases a <;> cases b <;> equal h <;> first | rfl | rw [X.same_eq _ _ h.1, X.sameL_eq _ _ h.2]
theorem X.sameF_eq (a b : List (Option String × X)) (h : X.sameF a b = true) : a = b := by
  match a, b with
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => equal h
  | (f, x) :: a, (g, y) :: b => equal h; rw [h.1.1, X.same_eq _ _ h.1.2, X.sameF_eq _ _ h.2]
end
mutual
theorem S.same_eq (a b : S) (h : S.same a b = true) : a = b := by
  match a, b with
  | .ifS c a none, .ifS c' a' none => equal h; rw [X.same_eq _ _ h.1, S.sameL_eq _ _ h.2]
  | .ifS c a (some b), .ifS c' a' (some b') => equal h; rw [X.same_eq _ _ h.1.1, S.sameL_eq _ _ h.1.2, S.sameL_eq _ _ h.2]
  | .ifS _ _ none, .ifS _ _ (some _) | .ifS _ _ (some _), .ifS _ _ none => equal h
  | .const x e, b | .set x e, b | .letE x e, b | .push x e, b => cases b <;> equal h; rw [h.1, X.same_eq _ _ h.2]
  | .decl x, b => cases b <;> equal h; rw [h]
  | .ret e, b => cases b <;> equal h; rw [X.same_eq _ _ h]
  | .cont, b | .brk, b => cases b <;> equal h; rfl
  | .block x, b | .loop x, b => cases b <;> equal h; rw [S.sameL_eq _ _ h]
  | .whileS c x, b => cases b <;> equal h; rw [X.same_eq _ _ h.1, S.sameL_eq _ _ h.2]
  | .switch k cs d, b => cases b <;> equal h; rw [X.same_eq _ _ h.1.1, S.sameC_eq _ _ h.1.2, S.sameL_eq _ _ h.2]
  | .setAt x i e, b => cases b <;> equal h; rw [h.1.1, X.same_eq _ _ h.1.2, X.same_eq _ _ h.2]
theorem S.sameL_eq (a b : List S) (h : S.sameL a b = true) : a = b := by
  match a, b with
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => equal h
  | x :: a, y :: b => equal h; rw [S.same_eq _ _ h.1, S.sameL_eq _ _ h.2]
theorem S.sameC_eq (a b : List (List String × List S)) (h : S.sameC a b = true) : a = b := by
  match a, b with
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => equal h
  | (ns, x) :: a, (ms, y) :: b => equal h; rw [h.1.1, S.sameL_eq _ _ h.1.2, S.sameC_eq _ _ h.2]
end

/-! ## Statements among others -/

/-- `body` ends as `e`, whatever comes after it. -/
def Does (M : Module) (σ : Env) (body : List S) (e : End) : Prop := ∀ k r, After M k e r → Runs M σ (body ++ k) r
def End.goes : End → Bool | .next _ => true | _ => false
def End.isBrk : End → Bool | .brk _ => true | _ => false

section
variable {M : Module} {σ : Env}
theorem After.nil : ∀ e, After M [] e e
  | .next _ => .next runs_nil | .ret _ => .ret | .cont _ => .cont | .brk _ => .brk
theorem Does.runs {b e} (h : Does M σ b e) : Runs M σ b e := by simpa using h [] e (.nil e)
theorem After.skip {k k' e r} (h : After M k e r) (hn : e.goes = false) : After M k' e r := by
  cases h with
  | next => cases hn
  | ret => exact .ret
  | cont => exact .cont
  | brk => exact .brk
theorem goes_pop (e : End) : (e.pop σ).goes = e.goes := by cases e <;> rfl
theorem Does.block {b e} (h : Does M σ b e) : Does M σ [.block b] (e.pop σ) := fun _ _ ha => runs_block h.runs ha
theorem Does.ifS {c t a b B e} (hc : Evals M σ c (.bool t)) (h : Does M σ (if t then a else b) e) (hb : B.getD [] = b) :
    Does M σ [.ifS c a B] (e.pop σ) := fun _ _ ha => runs_if hc (by rw [hb]; exact h.runs) ha

/-! ## `switch` -/

theorem lookup_none {α} {cs : List (String × α)} {s} (h : s ∉ cs.map (·.1)) : cs.lookup s = none := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨n, c⟩ := c
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup, beq_eq_false_iff_ne.2 h.1]; exact ih h.2
theorem lookup_filter {α} {cs : List (String × α)} {p : α → Bool} (hd : (cs.map (·.1)).Nodup) (s) :
    (cs.filter fun c => p c.2).lookup s = (cs.lookup s).filter p := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨n, c⟩ := c
    simp only [List.map_cons, List.nodup_cons] at hd
    by_cases hs : s = n
    · subst hs
      simp only [List.filter]
      cases hp : p c
      · simp only [List.lookup, beq_self_eq_true, Option.filter, hp]
        refine lookup_none fun hm => hd.1 ?_
        obtain ⟨q, h1, h2⟩ := List.mem_map.1 hm
        exact h2 ▸ List.mem_map_of_mem (List.mem_filter.1 h1).1
      · simp only [List.lookup, beq_self_eq_true, Option.filter, hp, ite_true]
    · simp only [List.filter]
      split <;> simp only [List.lookup, beq_eq_false_iff_ne.2 hs] <;> exact ih hd.2

def hits (u : List Nat) (gs : List (List String × List S)) : Bool := gs.any fun g => g.1.any fun n => decide (TSString.enc n.toList = u)
theorem hits_add {u n b gs} : hits u (addCase n b gs) = (hits u gs || decide (TSString.enc n.toList = u)) := by
  induction gs with
  | nil => simp [addCase, hits]
  | cons g gs ih =>
    obtain ⟨ns, c⟩ := g
    simp only [addCase]; split
    · simp only [hits, List.any_cons, List.any_append, List.any_nil, Bool.or_false]
      cases ns.any _ <;> cases decide (TSString.enc n.toList = u) <;> simp
    · have : hits u ((ns, c) :: addCase n b gs) = ((ns.any fun n => decide (TSString.enc n.toList = u)) || hits u (addCase n b gs)) := rfl
      rw [this, ih, ← Bool.or_assoc]; rfl
theorem pick_add {u n b gs d} (h : TSString.enc n.toList = u → hits u gs = false) :
    pickCase u (addCase n b gs) d = if TSString.enc n.toList = u then (b, false) else pickCase u gs d := by
  induction gs with
  | nil => simp [addCase, pickCase]
  | cons g gs ih =>
    obtain ⟨ns, c⟩ := g
    have h' : TSString.enc n.toList = u → (ns.any fun n => decide (TSString.enc n.toList = u)) = false ∧ hits u gs = false := fun e => by
      have := h e; simpa only [hits, List.any_cons, Bool.or_eq_false_iff] using this
    simp only [addCase]; split
    · rename_i hs
      simp only [pickCase, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      by_cases e : TSString.enc n.toList = u
      · simp only [e, decide_true, Bool.or_true, ite_true, S.sameL_eq _ _ hs]
      · simp only [e, decide_false, Bool.or_false, ite_false]
    · simp only [pickCase]
      by_cases e : TSString.enc n.toList = u
      · rw [ite_eq_right (by simp [(h' e).1]), ih fun e => (h' e).2, ite_eq_left e, ite_eq_left e]
      · rw [ih fun e => (h' e).2, ite_eq_right e, ite_eq_right e]
theorem enc_iff (a b : String) : TSString.enc a.toList = TSString.enc b.toList ↔ a = b :=
  ⟨fun h => String.toList_inj.1 (enc_inj h), fun h => by rw [h]⟩
/-- The grouped cases, for the name `s`, are what the cases are. -/
theorem pick_groups {s : String} {d : List S} : ∀ (cs : List (String × List S × Bool)) (gs : List (List String × List S)), (cs.map (·.1)).Nodup →
    (∀ n ∈ cs.map (·.1), hits (TSString.enc n.toList) gs = false) →
    pickCase (TSString.enc s.toList) (cs.foldl (fun gs c => addCase c.1 (if c.2.2 then c.2.1 else c.2.1 ++ [.brk]) gs) gs) d =
      match cs.lookup s with
      | some (b, out) => (if out then b else b ++ [.brk], false)
      | none => pickCase (TSString.enc s.toList) gs d := by
  intro cs
  induction cs with
  | nil => intro gs _ _; rfl
  | cons c cs ih =>
    obtain ⟨n, b, out⟩ := c
    intro gs hd hg
    simp only [List.map_cons, List.nodup_cons] at hd
    rw [List.foldl_cons, ih _ hd.2 fun m hm => by
      rw [hits_add, hg m (List.mem_cons_of_mem _ hm), Bool.false_or, decide_eq_false]
      rw [enc_iff]; rintro rfl; exact hd.1 hm]
    by_cases hs : s = n
    · subst hs
      rw [lookup_none hd.1]
      simp only [List.lookup, beq_self_eq_true]
      rw [pick_add fun _ => hg s (by simp), ite_eq_left rfl]
    · simp only [List.lookup, beq_eq_false_iff_ne.2 hs]
      split
      · rfl
      · rw [pick_add fun e => by rw [← e]; exact hg n (by simp), ite_eq_right (by rw [enc_iff]; exact Ne.symm hs)]

theorem AfterCase.of {e k r last} (h : After M k e r) (hb : e.isBrk = false) (hl : e.goes = true → last = true) : AfterCase M last k e r := by
  cases h with
  | next h => exact .next (hl rfl) h
  | ret => exact .ret
  | cont => exact .cont
  | brk => cases hb
theorem ev_name {k s n} (hk : Evals M σ k (.str (TSString.enc s.toList))) : Evals M σ (.bin "===" k (.str n)) (.bool (decide (s = n))) :=
  ev_op hk ev_str (by simp only [binop, strictEq, Res.bind, ite_true, enc_eq]) (by decide) (by decide)

/-- A `switch` that chooses `body` for the name `s` ends as `body` does. `G`: what is wanted of how it ends. In braces or
not, the default's statements can be among those that follow. -/
theorem switch_does {G : End → Prop} {k cs dl dout} {s : String} {body out e} (hk : Evals M σ k (.str (TSString.enc s.toList)))
    (hd : (cs.map (·.1)).Nodup) (hb : (cs.lookup s).getD (dl, dout) = (body, out)) (hD : Does M σ body e)
    (hG : G (e.pop σ)) (hI : out = true ∨ body.any S.names = false → G e) (hn : out = true → e.goes = false) (hbr : e.isBrk = false) :
    ∃ e', G e' ∧ Does M σ (switchS k cs dl dout) e' := by
  -- the default's statements, among those that follow
  have inline : (body = dl ∧ ∀ c, cs.lookup s = some c → S.sameL c.1 dl = true) → ∃ e', G e' ∧ Does M σ (if dout && cs.all (fun c => !S.sameL c.2.1 dl || c.2.2) then dl else inBraces dl) e' := by
    rintro ⟨rfl, hsame⟩
    split
    · rename_i hall
      simp only [Bool.and_eq_true, List.all_eq_true] at hall
      refine ⟨e, hI (.inl ?_), hD⟩
      cases hl : cs.lookup s with
      | none => rw [hl] at hb; cases hb; exact hall.1
      | some c =>
        rw [hl] at hb; cases hb
        have := hall.2 (s, body, out) (List.lookup_eq_some_iff.1 hl |> fun ⟨l1, l2, h, _⟩ => by rw [h]; simp)
        rw [show S.sameL body body = true from hsame _ hl] at this; simpa using this
    · unfold inBraces; split
      · exact ⟨_, hG, hD.block⟩
      · rename_i h; exact ⟨e, hI (.inr (by simpa using h)), hD⟩
  have hkept := lookup_filter (p := fun c => !S.sameL c.1 dl) hd s
  have hd' : ((cs.filter fun c => !S.sameL c.2.1 dl).map (·.1)).Nodup := (List.Sublist.map _ List.filter_sublist).nodup hd
  -- without a case that is left, it is the default
  have dflt : (cs.filter fun c => !S.sameL c.2.1 dl).lookup s = none → body = dl ∧ ∀ c, cs.lookup s = some c → S.sameL c.1 dl = true := by
    intro h
    rw [hkept] at h
    cases hl : cs.lookup s with
    | none => rw [hl] at hb; cases hb; exact ⟨rfl, nofun⟩
    | some c =>
      rw [hl] at hb h; cases hb
      simp only [Option.filter, Bool.not_eq_true', ite_eq_right_iff, reduceCtorEq, imp_false, Bool.not_eq_false] at h
      exact ⟨S.sameL_eq _ _ h, fun c hc => by cases hc; exact h⟩
  have case : ∀ {c}, (cs.filter fun c => !S.sameL c.2.1 dl).lookup s = some c → c = (body, out) := by
    intro c h
    rw [hkept, Option.filter_eq_some_iff] at h
    rw [h.1] at hb; exact hb
  unfold switchS
  dsimp only
  generalize (cs.filter fun c => !S.sameL c.2.1 dl) = kept at hd' dflt case
  split
  · exact inline (dflt rfl)
  · rename_i n b out'
    have hc := ev_name (n := n) hk
    by_cases hs : s = n
    · subst hs
      have := case (c := (b, out')) (by simp [List.lookup]); cases this
      rw [decide_eq_true rfl] at hc
      split
      · rename_i ho
        exact ⟨_, hG, fun k r ha => runs_if hc hD.runs (ha.skip (by rw [goes_pop]; exact hn ho))⟩
      · exact ⟨_, hG, Does.ifS hc hD rfl⟩
    · have hb' := dflt (by simp only [List.lookup, beq_eq_false_iff_ne.2 hs])
      rw [decide_eq_false hs] at hc
      split
      · obtain ⟨e', g, h⟩ := inline hb'
        exact ⟨e', g, fun k r ha => runs_ifF hc (h k r ha)⟩
      · exact ⟨_, hG, Does.ifS (t := false) (b := dl) hc (hb'.1 ▸ hD) rfl⟩
  · refine ⟨_, hG, fun k r ha => ?_⟩
    have hp := pick_groups (s := s) (d := dl) kept [] hd' (fun _ _ => rfl)
    cases hl : kept.lookup s with
    | none =>
      rw [hl] at hp
      obtain ⟨rfl, _⟩ := dflt hl
      exact runs_switch hk hp hD.runs (.of ha (by cases e <;> first | rfl | cases hbr) fun _ => rfl)
    | some c =>
      have := case hl; subst this
      rw [hl] at hp
      cases hout : out
      · subst hout
        -- it goes on to the `break`
        cases e with
        | brk => cases hbr
        | next σ' =>
          cases ha with | next ha =>
          exact runs_switch hk hp (hD [.brk] (.brk σ') (.next runs_brk)) (.brk ha)
        | ret w => cases ha; exact runs_switch hk hp (hD [.brk] _ .ret) .ret
        | cont σ' => cases ha; exact runs_switch hk hp (hD [.brk] _ .cont) .cont
      · subst hout
        exact runs_switch hk hp hD.runs (.of ha (by cases e <;> first | rfl | cases hbr) fun h => by rw [goes_pop, hn rfl] at h; cases h)
end

/-! ## Variables that stay as they were -/

theorem pop_length {ρ ρ' : JEnv} (h : ρ.length ≤ ρ'.length) : (pop ρ ρ').length = ρ.length := by simp [pop]; omega
theorem pop_len {ρ ρ1 ρ' : JEnv} (h : ρ.length = ρ1.length) : pop ρ ρ' = pop ρ1 ρ' := by simp [pop, h]
theorem pop_same {ρ ρ' : JEnv} (h : ρ.length = ρ'.length) : pop ρ ρ' = ρ' := by simp [pop, h]
theorem pop_pop {ρ ρ' : JEnv} (h : ρ.length ≤ ρ'.length) : pop ρ (pop ρ ρ') = pop ρ ρ' := pop_same (pop_length h).symm

/-- `ρ'` has the variables of `ρ`, perhaps after some new ones; those that aren't in `xs` have the same values. -/
structure Frame (xs : List String) (ρ ρ' : JEnv) : Prop where
  le : ρ.length ≤ ρ'.length
  names : (pop ρ ρ').map (·.1) = ρ.map (·.1)
  same : ∀ x, x ∉ xs → (pop ρ ρ').lookup x = ρ.lookup x
theorem Frame.refl {xs ρ} : Frame xs ρ ρ := ⟨Nat.le_refl _, by rw [pop_same rfl], fun _ _ => by rw [pop_same rfl]⟩
theorem Frame.trans {xs ys ρ ρ1 ρ2} (h : Frame xs ρ ρ1) (h' : Frame ys (pop ρ ρ1) ρ2) : Frame (xs ++ ys) ρ ρ2 := by
  have l := pop_length h.le
  have e : pop ρ ρ2 = pop (pop ρ ρ1) ρ2 := pop_len l.symm
  exact ⟨by have := h'.le; omega, by rw [e, h'.names, h.names], fun x hx => by
    simp only [List.mem_append, not_or] at hx; rw [e, h'.same x hx.2, h.same x hx.1]⟩
theorem Frame.pop {xs ρ ρ1} (h : Frame xs ρ ρ1) : Frame xs ρ (pop ρ ρ1) :=
  ⟨by rw [pop_length h.le]; exact Nat.le_refl _, by rw [pop_pop h.le]; exact h.names, by rw [pop_pop h.le]; exact h.same⟩
theorem Frame.cons {xs x w ρ ρ1} (h : Frame xs ((x, w) :: ρ) ρ1) : Frame (x :: xs) ρ ρ1 := by
  have l := pop_length h.le
  have hle := h.le
  simp only [List.length_cons] at hle l
  have e : Verification.pop ρ ρ1 = (Verification.pop ((x, w) :: ρ) ρ1).tail := by
    simp only [Verification.pop, List.tail_drop, List.length_cons]; congr 1; omega
  have hn := h.names
  match hp : Verification.pop ((x, w) :: ρ) ρ1, l with
  | (y, u) :: rest, _ =>
    rw [hp] at e hn
    simp only [List.map_cons, List.cons.injEq] at hn
    obtain ⟨rfl, hn⟩ := hn
    refine ⟨by omega, by rw [e]; exact hn, fun z hz => ?_⟩
    simp only [List.mem_cons, not_or] at hz
    have := h.same z hz.2
    rw [hp] at this
    simp only [List.lookup, beq_eq_false_iff_ne.2 hz.1] at this
    rw [e]; exact this
theorem jset_length {ρ : JEnv} {x w} : (JEnv.set ρ x w).length = ρ.length := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih => obtain ⟨y, v⟩ := p; unfold JEnv.set; split <;> simp [ih]
theorem jset_names {ρ : JEnv} {x w} : (JEnv.set ρ x w).map (·.1) = ρ.map (·.1) := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih => obtain ⟨y, v⟩ := p; unfold JEnv.set; split <;> simp [ih]
theorem jset_lookup {ρ : JEnv} {x w z} (h : z ≠ x) : (JEnv.set ρ x w).lookup z = ρ.lookup z := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih =>
    obtain ⟨y, v⟩ := p; unfold JEnv.set; split
    · rename_i e; subst e; simp only [List.lookup, beq_eq_false_iff_ne.2 h]
    · simp only [List.lookup]; split; rfl; exact ih
theorem Frame.set {ρ : JEnv} {x w} : Frame [x] ρ (JEnv.set ρ x w) :=
  ⟨by rw [jset_length]; exact Nat.le_refl _, by rw [pop_same jset_length.symm, jset_names],
    fun z hz => by rw [pop_same jset_length.symm, jset_lookup (by simpa using hz)]⟩
theorem Frame.mono {xs ys ρ ρ'} (h : Frame xs ρ ρ') (hs : ∀ x ∈ xs, x ∈ ys) : Frame ys ρ ρ' := ⟨h.le, h.names, fun x hx => h.same x fun h' => hx (hs x h')⟩

variable [Lang] [JHost] {P : JProg}
def _root_.Leanto.Verification.Out.env? : Out → Option JEnv | .ret _ => none | .next ρ | .cont ρ => some ρ
omit [Lang] [JHost] in
theorem sets_lookup {cs : List (String × List JS)} {s b} (h : cs.lookup s = some b) : ∀ x ∈ sets b, x ∈ setsC cs := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    obtain ⟨n, c⟩ := c
    intro x hx
    simp only [setsC, List.mem_append]
    simp only [List.lookup] at h; split at h
    · cases h; exact .inl hx
    · exact .inr (ih h x hx)
theorem sel_sets {ρ s b} (h : Sel P ρ s b) : ∀ x ∈ sets b, x ∈ setsS s := by
  intro x hx
  cases h with
  | block => simpa only [setsS] using hx
  | @ifS _ _ t => simp only [setsS, List.mem_append]; cases t; exact .inr hx; exact .inl hx
  | @switch _ _ s cs d =>
    simp only [setsS, List.mem_append]
    cases hl : cs.lookup s with
    | none => rw [hl] at hx; exact .inr hx
    | some b => rw [hl] at hx; exact .inl (sets_lookup hl x hx)
theorem frame {ρ ss o} : JSs P ρ ss o → ∀ {ρ'}, o.env? = some ρ' → Frame (sets ss) ρ ρ'
  | .nil, _, h => by cases h; exact .refl
  | .const _ hs, _, h => by simp only [sets, setsS]; exact (frame hs h).cons
  | .decl hs, _, h => by simp only [sets, setsS]; exact (frame hs h).cons
  | .set (ρ := ρ) (x := x) (w := w) _ hs, _, h => by
    simp only [sets, setsS]
    refine (Frame.set (ρ := ρ) (x := x) (w := w)).trans ?_
    rw [pop_same jset_length.symm]; exact frame hs h
  | .ret _, _, h => by cases h
  | .cont, _, h => by cases h; exact .refl
  | .subRet _ _, _, h => by cases h
  | .subCont sel hb, _, h => by
    cases h
    exact ((frame hb rfl).mono (ys := sets _) fun x hx => by simp only [sets, List.mem_append]; exact .inl (sel_sets sel x hx)).pop
  | .subNext sel hb hs, _, h => by
    simp only [sets]
    exact ((frame hb rfl).mono (sel_sets sel)).trans (frame hs h)

omit [Lang] [JHost] in
/-- `leaves` is right. -/
theorem leaves_lookup {cs : List (String × List JS)} {s b} (h : cs.lookup s = some b) (hl : leavesC cs = true) : leaves b = true := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    obtain ⟨n, c⟩ := c
    simp only [leavesC, Bool.and_eq_true] at hl
    simp only [List.lookup] at h; split at h
    · cases h; exact hl.1
    · exact ih h hl.2
theorem sel_leaves {ρ s b} (h : Sel P ρ s b) (hl : leavesS s = true) : leaves b = true := by
  cases h with
  | block => simpa only [leavesS] using hl
  | @ifS _ _ t => simp only [leavesS, Bool.and_eq_true] at hl; cases t; exact hl.2; exact hl.1
  | @switch _ _ s cs d =>
    simp only [leavesS, Bool.and_eq_true] at hl
    cases hc : cs.lookup s with
    | none => exact hl.2
    | some b => exact leaves_lookup hc hl.1
theorem leaves_ok {ρ ss o} : JSs P ρ ss o → leaves ss = true → ∀ {ρ'}, o ≠ .next ρ'
  | .nil, h, _ => by simp only [leaves, Bool.false_eq_true] at h
  | .const _ hs, h, _ | .decl hs, h, _ | .set _ hs, h, _ => leaves_ok hs (by simpa only [leaves, leavesS, Bool.false_or] using h)
  | .ret _, _, _ | .cont, _, _ | .subRet _ _, _, _ | .subCont _ _, _, _ => nofun
  | .subNext sel hb hs, h, _ => by
    simp only [leaves, Bool.or_eq_true] at h
    rcases h with h | h
    · exact absurd rfl (leaves_ok hb (sel_leaves sel h))
    · exact leaves_ok hs h

/-- What names nothing leaves no variables. -/
def nameless : List JS → Bool
  | [] => true
  | .const .. :: _ | .decl .. :: _ => false
  | _ :: ss => nameless ss
theorem nameless_ok {ρ ss o} : JSs P ρ ss o → nameless ss = true → ∀ {ρ'}, o = .next ρ' → ρ.length = ρ'.length
  | .nil, _, _, h => by cases h; rfl
  | .const _ _, h, _, _ | .decl _, h, _, _ => by simp only [nameless, Bool.false_eq_true] at h
  | .set _ hs, h, _, e => by have := nameless_ok hs (by simpa only [nameless] using h) e; rwa [jset_length] at this
  | .ret _, _, _, e | .cont, _, _, e | .subRet _ _, _, _, e | .subCont _ _, _, _, e => by cases e
  | .subNext sel hb hs, h, _, e => by
    have := nameless_ok hs (by cases sel <;> simpa only [nameless] using h) e
    rwa [pop_length (frame hb rfl).le] at this
omit [Lang] [JHost] in
theorem nameless_stmts {C T} : ∀ {ss Γ F last}, (stmts C T Γ F last ss).any S.names = false → nameless ss = true := by
  intro ss
  induction ss with
  | nil => intros; rfl
  | cons s ss ih =>
    intro Γ F last h
    simp only [stmts, List.any_append, Bool.or_eq_false_iff] at h
    cases s <;> first
      | (simp only [stmtS, List.any_cons, S.names, Bool.true_or, Bool.true_eq_false, false_and] at h; done)
      | (simp only [nameless]; exact ih h.2)

/-! ## What the code before has found -/

/-- The part of a value that `steps`, the last one first, lead to. -/
def dig (o : Option J) : List Step → Option J
  | [] => o
  | .field f :: ss => match dig o ss with | some (.obj fs) => fs.lookup f | _ => none
  | .item i :: ss => match dig o ss with | some (.arr xs) => xs[i]? | _ => none
theorem dig_ok {ρ} : ∀ {k w key}, JEv P ρ k w → keyOf k = some key → dig (ρ.lookup key.root) key.steps = some w := by
  intro k
  induction k using keyOf.induct with
  | case1 x => intro w key h hk; simp only [keyOf, Option.some.injEq] at hk; subst hk; cases h; assumption
  | case2 e f ih =>
    intro w key h hk
    simp only [keyOf, Option.map_eq_some_iff] at hk
    obtain ⟨key, hk, rfl⟩ := hk
    cases h with | mem h hf => simp only [dig, ih h hk]; exact hf
  | case3 e i ih =>
    intro w key h hk
    simp only [keyOf, Option.map_eq_some_iff] at hk
    obtain ⟨key, hk, rfl⟩ := hk
    cases h with | idx h hf => simp only [dig, ih h hk]; exact hf
  | case4 e h1 h2 h3 => intro w key _ hk; unfold keyOf at hk; split at hk <;> first | exact absurd rfl (h1 _) | exact absurd rfl (h2 _ _) | exact absurd rfl (h3 _ _) | cases hk

/-- The facts are so where the variables are `ρ`. -/
def Holds (F : List Fact) (ρ : JEnv) : Prop := ∀ f ∈ F, ∀ s, dig (ρ.lookup f.key.root) f.key.steps = some (.str s) → decide (s = f.name) = f.is
omit [Lang] [JHost] in
theorem told_ok {F ρ key s n b} (h : Holds F ρ) (hs : ∀ k, key = some k → dig (ρ.lookup k.root) k.steps = some (.str s)) (ht : told F key n = some b) :
    decide (s = n) = b := by
  unfold told at ht
  split at ht
  · cases ht
  · rename_i key
    obtain ⟨f, hf, he⟩ := List.exists_of_findSome?_eq_some ht
    split at he
    · cases he
    · rename_i hk
      simp only [ne_eq, Decidable.not_not] at hk
      have := h f hf s (by rw [hk]; exact hs _ rfl)
      split at he
      · rename_i hn; subst hn; cases he; exact this
      · split at he
        · rename_i hn hi; cases he
          rw [hi, decide_eq_true_eq] at this; subst this
          exact decide_eq_false hn
        · cases he
omit [Lang] [JHost] in
theorem Holds.know {F ρ key s n b} (h : Holds F ρ) (hs : ∀ k, key = some k → dig (ρ.lookup k.root) k.steps = some (.str s)) (hb : decide (s = n) = b) :
    Holds (know key n b F) ρ := by
  unfold TypeScript.know; split
  · rename_i k
    intro f hf s' hs'
    rcases List.mem_cons.1 hf with rfl | hf
    · rw [hs _ rfl] at hs'; cases hs'; exact hb
    · exact h f hf s' hs'
  · exact h
omit [Lang] [JHost] in
theorem Holds.forget {F ρ ρ' s} (h : Holds F ρ) (hs : ∀ x, x ∉ setsS s → ρ'.lookup x = ρ.lookup x) : Holds (forget s F) ρ' := by
  intro f hf
  simp only [TypeScript.forget, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hf
  rw [hs _ hf.2]; exact h f hf.1

/-! ## The cases that are written -/

omit [Lang] [JHost] in
theorem cases_names {C T Γ F key} : ∀ {cs}, ((casesS C T Γ F key cs).map (·.1)).Sublist (cs.map (·.1)) := by
  intro cs
  induction cs with
  | nil => simp only [casesS]; exact List.Sublist.refl _
  | cons c cs ih =>
    obtain ⟨n, b⟩ := c
    simp only [casesS]; split
    · exact .cons _ ih
    · exact .cons_cons _ ih
omit [Lang] [JHost] in
theorem cases_none {C T Γ F key s} {cs : List (String × List JS)} (h : cs.lookup s = none) : (casesS C T Γ F key cs).lookup s = none := by
  induction cs with
  | nil => simp only [casesS]; rfl
  | cons c cs ih =>
    obtain ⟨n, b⟩ := c
    simp only [List.lookup] at h; split at h
    · cases h
    · rename_i hn
      simp only [casesS]; split
      · exact ih h
      · simp only [List.lookup, hn]; exact ih h
omit [Lang] [JHost] in
theorem cases_some {C T Γ F key s b} {cs : List (String × List JS)} (h : cs.lookup s = some b) (ht : told F key s ≠ some false) :
    (casesS C T Γ F key cs).lookup s = some (stmts C T Γ (know key s true F) false b, leaves b) := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    obtain ⟨n, c⟩ := c
    simp only [List.lookup] at h; split at h
    · rename_i hn; cases h; cases eq_of_beq hn
      simp only [casesS, ht, ite_false, List.lookup, beq_self_eq_true]
    · rename_i hn
      simp only [casesS]; split
      · exact ih h
      · simp only [List.lookup, hn]; exact ih h
omit [Lang] [JHost] in
theorem Holds.others {F ρ key s} {cs : List (String × List JS)} (h : Holds F ρ) (hs : ∀ k, key = some k → dig (ρ.lookup k.root) k.steps = some (.str s))
    (hc : cs.lookup s = none) : Holds (cs.foldr (fun c => TypeScript.know key c.1 false) F) ρ := by
  induction cs with
  | nil => exact h
  | cons c cs ih =>
    simp only [List.lookup] at hc; split at hc
    · cases hc
    · rename_i hn
      exact (ih hc).know hs (decide_eq_false (by simpa using hn))

end Leanto.Backend.TypeScript
