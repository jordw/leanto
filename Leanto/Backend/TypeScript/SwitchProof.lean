import Leanto.Backend.TypeScript.OpProof
/-!
# How a `switch` is written

`switch_does`: what `switchS` writes ends as the chosen case does.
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

end Leanto.Backend.TypeScript
