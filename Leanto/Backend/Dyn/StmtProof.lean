import Leanto.Backend.Dyn.Scope
/-!
# The proof of statements

`sts_ok`: what `sts` writes does what the statements of the proved tree do, where a language's way to write a `switch`, and what is
done to the tree first, do what is asked of them (`HowOk`).
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn
open Leanto.Backend.TypeScript (leaves)

/-! ## The case that a `switch` takes -/

/-- What is done for `s`. -/
def chosen (s : String) (d : List S) : List Arm → List S
  | [] => d
  | (ns, b) :: as => if ns.contains s then b else chosen s d as
def mergeOne (gs : List Arm) (a : Arm) : List Arm :=
  if gs.any (fun g => oneSs g.2 a.2) then gs.map fun g => if oneSs g.2 a.2 then (g.1 ++ a.1, g.2) else g else gs ++ [(a.1, a.2)]
theorem merge_eq (as : List Arm) : merge as = as.foldl mergeOne [] := rfl

section
variable {s : String} {d : List S}
theorem chosen_out {as : List Arm} (h : ∀ a ∈ as, a.1.contains s = false) : chosen s d as = d := by
  induction as with
  | nil => rfl
  | cons a as ih => obtain ⟨ns, b⟩ := a; rw [chosen, h _ (.head _)]; exact ih fun a h' => h a (.tail _ h')
theorem merge_other {a : Arm} (h : a.1.contains s = false) (gs : List Arm) :
    chosen s d (mergeOne gs a) = chosen s d gs ∧ (mergeOne gs a).any (·.1.contains s) = gs.any (·.1.contains s) := by
  unfold mergeOne; split
  · rename_i hs; clear hs
    induction gs with
    | nil => exact ⟨rfl, rfl⟩
    | cons g gs ih =>
      obtain ⟨ns, b⟩ := g
      have e : (ns ++ a.1).contains s = ns.contains s := by
        rw [Bool.eq_iff_iff]; simp only [List.contains_iff_mem, List.mem_append]
        exact ⟨fun h' => h'.resolve_right (fun h' => by rw [List.contains_iff_mem.2 h'] at h; exact nomatch h), .inl⟩
      simp only [List.map_cons, List.any_cons]
      split
      · simp only [chosen, e, ih.1, ih.2]; exact ⟨trivial, trivial⟩
      · simp only [chosen, ih.1, ih.2]; exact ⟨trivial, trivial⟩
  · rename_i hs; clear hs
    induction gs with
    | nil => simp only [List.nil_append, chosen, h, List.any_cons, List.any_nil]; exact ⟨rfl, rfl⟩
    | cons g gs ih => obtain ⟨ns, b⟩ := g; simp only [List.cons_append, chosen, List.any_cons, ih.1, ih.2]; exact ⟨trivial, trivial⟩
theorem merge_done : ∀ {as : List Arm} (gs), (∀ a ∈ as, a.1.contains s = false) → chosen s d (as.foldl mergeOne gs) = chosen s d gs
  | [], _, _ => rfl
  | a :: as, gs, h => by rw [List.foldl_cons, merge_done _ fun a h' => h a (.tail _ h'), (merge_other (h a (.head _)) gs).1]
theorem merge_this {a : Arm} (h : a.1.contains s = true) : ∀ {gs : List Arm}, gs.any (·.1.contains s) = false → chosen s d (mergeOne gs a) = a.2 := by
  intro gs hg
  unfold mergeOne; split
  · rename_i hs
    induction gs with
    | nil => cases hs
    | cons g gs ih =>
      obtain ⟨ns, b⟩ := g
      simp only [List.any_cons, Bool.or_eq_false_iff] at hg
      simp only [List.map_cons]
      split
      · rename_i e
        have : (ns ++ a.1).contains s = true := List.contains_iff_mem.2 (List.mem_append_right _ (List.contains_iff_mem.1 h))
        simp only [chosen, this, ite_true]; exact oneSs_eq e
      · rename_i e
        simp only [chosen, hg.1, Bool.false_eq_true, ite_false]
        exact ih hg.2 (by simpa [e] using hs)
  · rename_i hs; clear hs
    induction gs with
    | nil => simp only [List.nil_append, chosen, h, ite_true]
    | cons g gs ih =>
      obtain ⟨ns, b⟩ := g
      simp only [List.any_cons, Bool.or_eq_false_iff] at hg
      simp only [List.cons_append, chosen, hg.1, Bool.false_eq_true, ite_false]; exact ih hg.2
/-- Each case is of one name, and no two of one. -/
def Single (as : List Arm) : Prop := (as.map (·.1)).Nodup ∧ ∀ a ∈ as, ∃ m, a.1 = [m]
theorem Single.tail {a as} (h : Single (a :: as)) : Single as := ⟨(List.nodup_cons.1 h.1).2, fun a h' => h.2 a (.tail _ h')⟩
theorem Single.rest {a as} (h : Single (a :: as)) (hs : a.1.contains s = true) : ∀ b ∈ as, b.1.contains s = false := by
  intro b hb
  obtain ⟨m, e⟩ := h.2 a (.head _); obtain ⟨m', e'⟩ := h.2 b (.tail _ hb)
  cases hc : b.1.contains s with
  | false => rfl
  | true =>
    rw [e] at hs; rw [e'] at hc; simp at hs hc; subst hs; subst hc
    exact absurd (List.mem_map_of_mem (f := (·.1)) hb) (by rw [e', ← e]; exact (List.nodup_cons.1 h.1).1)
theorem chosen_merge : ∀ {as : List Arm} {gs}, Single as → gs.any (·.1.contains s) = false → chosen s d (as.foldl mergeOne gs) = chosen s d as
  | [], gs, _, hg => chosen_out fun a h => by
      simp only [List.any_eq_false, Bool.not_eq_true] at hg; exact hg a h
  | a :: as, gs, h, hg => by
    rw [List.foldl_cons]
    cases hc : a.1.contains s with
    | true =>
      rw [merge_done _ (h.rest hc), merge_this hc hg]
      obtain ⟨ns, b⟩ := a; dsimp only at hc; rw [chosen, hc]; rfl
    | false =>
      rw [chosen_merge h.tail ((merge_other (d := d) hc gs).2.trans hg)]
      obtain ⟨ns, b⟩ := a; dsimp only at hc; rw [chosen, hc]; rfl
theorem chosen_filter : ∀ {as : List Arm}, Single as → chosen s d (as.filter fun a => !oneSs a.2 d) = chosen s d as
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.filter_cons]
    obtain ⟨ns, b⟩ := a
    split
    · simp only [chosen, chosen_filter h.tail]
    · rename_i e
      rw [chosen_filter h.tail, chosen]
      split
      · rename_i hc; rw [chosen_out (h.rest hc)]; exact (oneSs_eq (by simpa using e)).symm
      · rfl
theorem Single.filter {as : List Arm} (h : Single as) (p) : Single (as.filter p) :=
  ⟨h.1.sublist (List.filter_sublist.map _), fun a ha => h.2 a (List.mem_filter.1 ha).1⟩
end

variable [Verification.Lang] [JHost] [Hold] [Dy]

section
variable {M : Module} {σ : Env}
omit [Verification.Lang] [JHost] [Hold] in
theorem ss_one {s : S} {r} (h : Gives (stmt · M σ s) r) : Gives (stmts · M σ [s]) r := by
  cases r with
  | next => exact ss_cons h ss_nil
  | ret => exact ss_leave h nofun
  | cont => exact ss_leave h nofun
omit [Verification.Lang] [JHost] [Hold] in
/-- A test that names what it finds is no value. -/
theorem no_named {q v} (h : Evals M σ q v) : ∀ e ts y, q ≠ .isA e ts (some y) := by
  rintro e ts y rfl
  obtain ⟨n, h⟩ := h; have h := h (n + 1) (by omega); simp [eval] at h
end

/-! ## What is asked of a language -/

/-- `h.switch` writes the case that the value of `k` takes. -/
def SwitchOk (sw : Switch) (W : W) (R : String → Prop) (K : Calls) (M : Module) : Prop :=
  ∀ {r c k as d ss ρ σ s x}, Good W R K M r → sw r c k as d = some ss → State W R c ρ σ → DEv K ρ k (.str s) → Gives (stmts · M σ (chosen s d as)) x → Gives (stmts · M σ ss) x
/-- What is done to the proved tree first changes nothing that is asked of it. -/
structure BeforeOk (f : Cx → List JS → Option (List JS)) (W : W) (R : String → Prop) (K : Calls) : Prop where
  nil : ∀ c, f c [] = none
  ok : ∀ {c ss ss' N ρ σ o}, f c ss = some ss' → At W R N c ρ σ → DSs K ρ ss o → ∃ o', DSs K ρ ss' o' ∧
    ∀ {T last r}, Ok W R T last c (sets ss') (giving · ss') ρ o' r → Ok W R T last c (sets ss) (giving · ss) ρ o r
structure HowOk (h : How) (W : W) (R : String → Prop) (K : Calls) (M : Module) : Prop where
  before : BeforeOk h.before W R K
  switch : SwitchOk h.switch W R K M
  ifs : ∀ {x a b tt σ r}, Clear R σ → Evals M σ x (.bool tt) → Gives (stmts · M σ (if tt then a else b)) r → Gives (stmts · M σ (h.ifs x a b)) r := by exact fun _ h g => ss_one (st_if h (no_named h) g)
  given : ∀ {σ t x w v}, Evals M σ x v → Same W t w v → Evals M σ (h.given t x) v := by exact fun h _ => h
  typed : h.typed = none := by rfl

/-! ## Each -/

variable {wr : Wr} {how : How} {W : W} {R : String → Prop} {N : Names} {K : Calls} {M : Module} {c c' c1 : Cx} {ρ ρ' ρ1 : JEnv} {σ σ' : Env} {T t : Ty} {w : J} {v : Val} {x y : String}
  {last la : Bool} {b rest : List JS} {o : Out} {a a' ss more : List S}

/-- `ss` does what `b` does. -/
def Right (W : Dyn.W) (R : String → Prop) (N : Names) (K : Calls) (M : Module) (T : Ty) (last : Bool) (c : Cx) (b : List JS) (ss : List S) : Prop :=
  ∀ ρ σ o, At W R N c ρ σ → DSs K ρ b o → ∃ r, Gives (stmts · M σ ss) r ∧ Ok W R T last c (sets b) (giving · b) ρ o r

omit [Verification.Lang] [JHost] [Hold] [Dy] in
theorem gives_one_value {α} {f : Nat → Option α} {a b : α} (h : Gives f a) (h' : Gives f b) : a = b := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  have h := h (max n m) (by omega); rw [h' (max n m) (by omega)] at h; exact (Option.some.inj h).symm
theorem right_nil : Right W R N K M T last c [] [] := fun _ _ _ hs hd => by
  cases hd; exact ⟨_, ss_nil, .next ⟨⟨[], rfl⟩, hs.once, fun _ _ _ => rfl, hs.state.clear, fun x y t w _ a b d => hs.state.vars x y t w a (b.elim id (by simp [giving])) d⟩⟩
/-- `s`, in a scope of its own in the proved tree, and `rest`. -/
theorem sub_ok {s : JS} {b0 : List JS} {o1} {cr : Cx} (_hs : At W R N c ρ σ) (hb : DSel K ρ s b0) (hj : Joins K ρ rest o1 o)
    (hf : ∃ r, Gives (stmts · M σ a) r ∧ Ok W R T la c (sets b0) (giving · b0) ρ o1 r)
    (hl : la = true → last = true ∧ more = [])
    (hv : cr.vars = c.vars) (hu : ∀ x, c.unset.contains x = false → cr.unset.contains x = false)
    (hG : ∀ ρ', o1 = .next ρ' → ∀ x ∈ ρ.map (·.1), giving1 x s = true → cr.unset.contains x = false)
    (hat : ∀ ρ' σ', o1 = .next ρ' → After W R c (sets b0) (giving · b0) ρ (Verification.pop ρ ρ') σ' → (Verification.pop ρ ρ').map (·.1) = ρ.map (·.1) → Gives (stmts · M σ a) (.next σ') → At W R N cr (Verification.pop ρ ρ') σ')
    (hm : Right W R N K M T last cr rest more) :
    ∃ r, Gives (stmts · M σ (a ++ more)) r ∧ Ok W R T last c (sets (s :: rest)) (giving · (s :: rest)) ρ o r := by
  have sub : ∀ x ∈ sets b0, x ∈ sets (s :: rest) := fun x hx => by
    simp only [sets, List.mem_append]; exact .inl (dsel_sets hb x hx)
  have keep : ∀ {G S' r σ'}, After W R c S' G ρ r σ' → (∀ x ∈ S', x ∈ sets (s :: rest)) → ∀ {G'}, (∀ x, G' x = true → G x = true) → After W R c (sets (s :: rest)) G' ρ r σ' :=
    fun h h1 _ h2 => h.back ⟨[], rfl⟩ (fun _ _ _ => rfl) (fun x _ => h1 x) (fun _ _ _ h => h) fun x _ a => a.imp id (h2 x)
  obtain ⟨r, h1, h2⟩ := hf
  cases hj with
  | ret => cases h2 with | ret h2 => exact ⟨_, ss_append_leave h1 nofun, .ret h2⟩
  | cont =>
    cases h2 with
    | cont h2 => exact ⟨_, ss_append_leave h1 nofun, .cont (keep h2.pop sub fun _ h => h)⟩
    | last e h2 => obtain ⟨e1, e2⟩ := hl e; subst e2; exact ⟨_, by rw [List.append_nil]; exact h1, .last e1 (keep h2.pop sub fun _ h => h)⟩
  | next h' =>
    cases h2 with | next h2 =>
    have h3 := h2.pop
    have e := (jpop h2.ext h2.once).1
    obtain ⟨r, h4, h5⟩ := hm _ _ _ (hat _ _ rfl h3 e h1) h'
    refine ⟨r, ss_append h1 h4, h5.back ⟨[], by rw [e]; rfl⟩ (fun x hx hn => h3.same x hx fun h => hn (sub x h)) (fun x _ hx => ?_) (fun x p _ h => by rw [hv]; exact h) (fun x _ => hu x)
      fun x hx h => ?_⟩
    · simp only [sets, List.mem_append]; exact .inr hx
    · rcases giving_tail h with ⟨_, h⟩ | h
      · exact .inl (hG _ rfl x hx h)
      · exact .inr h
/-- After `s`, which isn't known more of than that it has been. -/
theorem past_ok {s : JS} {b0 : List JS} {o1} (hs : At W R N c ρ σ) (hb : DSel K ρ s b0) (hj : Joins K ρ rest o1 o)
    (hf : ∃ r, Gives (stmts · M σ a) r ∧ Ok W R T la c (sets b0) (giving · b0) ρ o1 r) (hl : la = true → last = true ∧ more = [])
    (hm : Right W R N K M T last (c.past s) rest more) : ∃ r, Gives (stmts · M σ (a ++ more)) r ∧ Ok W R T last c (sets (s :: rest)) (giving · (s :: rest)) ρ o r := by
  refine sub_ok (cr := c.past s) hs hb hj hf hl rfl (fun x h => ?_) (fun _ _ x hx h => past_unset (hs.only x hx) (.inr h)) (fun _ _ _ h e _ => h.past hs hb e) hm
  cases hc : (c.past s).unset.contains x with
  | false => rfl
  | true => rw [List.contains_iff_mem.2 (List.mem_filter.1 (List.contains_iff_mem.1 hc)).1] at h; cases h
omit [Lang] [JHost] [Dy] in
/-- What is known more where a statement chooses is of no matter where it ends. -/
theorem Ok.learned {e : JE} {tt S G r} (h : Ok W R T la (c.learn tt e) S G ρ o r) : Ok W R T la c S G ρ o r := by
  obtain ⟨a, _, b⟩ := learn_rest (e := e) (c := c) (b := tt)
  exact h.back ⟨[], rfl⟩ (fun _ _ _ => rfl) (fun _ _ h => h) (fun _ _ _ h => by rw [a]; exact h) (fun _ _ h => by rw [b]; exact h) fun _ _ h => .inr h
/-- A variable gets a value first. -/
theorem put_ok (hs : At W R N c ρ σ) {s : JS} (hF : Fit R N) (hN : ∃ t', N.lookup x = some (y, t')) (hl : ∀ z, z ≠ x → ρ1.lookup z = ρ.lookup z)
    (he : ∃ E, ρ1.map (·.1) = E ++ ρ.map (·.1)) (h1 : (ρ1.map (·.1)).Nodup) (h2 : ∀ z ∈ ρ1.map (·.1), z = x ∨ z ∈ ρ.map (·.1)) (hw : c1.w = c.w)
    (hf : c1.facts = (c.forget x).facts) (hn : c1.nots = (c.forget x).nots) (hv : ∀ z, z ≠ x → c1.vars.lookup z = c.vars.lookup z) (hx : c1.vars.lookup x = some (y, t))
    (hu : ∀ z, z ≠ x → c1.unset.contains z = c.unset.contains z) (hval : c1.unset.contains x = false → ∀ w, ρ1.lookup x = some w → Same W t w v)
    (hS : x ∈ ρ.map (·.1) → x ∈ sets1 s ∧ c1.unset.contains x = false ∧ c.vars.lookup x = some (y, t)) (hg : ∀ z, z ≠ x → giving1 z s = true → c.unset.contains z = false)
    {pre : List S} {σ1 : Env} (hst : Gives (stmts · M σ pre) (.next σ1)) (hσ : At W R N c1 ρ1 ((y, v) :: σ) → At W R N c1 ρ1 σ1) (hd : DSs K ρ1 rest o) (hm : Right W R N K M T last c1 rest more) :
    ∃ r, Gives (stmts · M σ (pre ++ more)) r ∧ Ok W R T last c (sets (s :: rest)) (giving · (s :: rest)) ρ o r := by
  obtain ⟨r, a, b⟩ := hm _ _ _ (hσ (hs.put hF hN hl h1 h2 hw hf hn hv hx (fun z hz h => by rw [← hu z hz]; exact h) hval)) hd
  refine ⟨r, ss_append hst a, b.back he (fun z hz h => hl z ?_) (fun z hz h => ?_) (fun z p hz h => ?_) (fun z hz h => ?_) fun z hz h => ?_⟩
  · rintro rfl; exact h (by simp only [sets, List.mem_append]; exact .inl (hS hz).1)
  · simp only [sets, List.mem_append]; exact .inr h
  · by_cases e : z = x
    · subst e; rw [(hS hz).2.2] at h; cases h; exact hx
    · rw [hv z e]; exact h
  · by_cases e : z = x
    · subst e; exact (hS hz).2.1
    · rw [hu z e]; exact h
  · by_cases e : z = x
    · subst e; exact .inl (hS hz).2.1
    · rcases giving_tail h with ⟨_, h⟩ | h
      · rw [hu z e]; exact .inl (hg z e h)
      · exact .inr h

/-! ## All -/

omit [Dy] in
theorem defaults_ok {k s} (hk : DEv K ρ k (.str s)) : ∀ (cs : List (String × List JS)) {c : Cx}, At W R N c ρ σ → cs.lookup s = none →
    let c' := cs.foldl (fun c (m, _) => c.learn false (.eqs k m)) c
    At W R N c' ρ σ ∧ ∀ {S G r}, Ok W R T la c' S G ρ o r → Ok W R T la c S G ρ o r
  | [], _, hs, _ => ⟨hs, id⟩
  | (m, b) :: cs, c, hs, h => by
    simp only [List.lookup] at h
    split at h
    · cases h
    rename_i hne
    have h1 : DEv K ρ (.eqs k m) (.bool false) := by
      have := DEv.eqs (s := m) hk; rwa [show decide (s = m) = false from by simpa using hne] at this
    obtain ⟨a, b⟩ := defaults_ok hk cs (hs.learn h1) h
    exact ⟨a, fun h => (b h).learned⟩
omit [Lang] [JHost] [Hold] [Dy] in
theorem arms_ok {k : JE} {f : Cx → List JS → Option (List S)} {s : String} {d : List S} : ∀ {cs : List (String × List JS)} {as : List Arm},
    cs.mapM (fun (m, b) => do some (([m], ← f (c.learn true (.eqs k m)) b) : Arm)) = some as →
    as.map (·.1) = cs.map (fun p => [p.1]) ∧ (∀ b0, cs.lookup s = some b0 → f (c.learn true (.eqs k s)) b0 = some (chosen s d as)) ∧ (cs.lookup s = none → chosen s d as = d)
  | [], _, h => by cases h; exact ⟨rfl, nofun, fun _ => rfl⟩
  | (m, b) :: cs, as, h => by
    rw [List.mapM_cons] at h
    obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨b', h0, e⟩ := Option.bind_eq_some_iff.1 h1
    cases e
    obtain ⟨i1, i2, i3⟩ := arms_ok h2
    refine ⟨by simp [i1], fun b0 h => ?_, fun h => ?_⟩
    all_goals simp only [List.lookup] at h; split at h
    · rename_i e; cases h; have e := eq_of_beq e; subst e; simpa [chosen] using h0
    · rename_i e; rw [chosen, show [m].contains s = false by simpa [Bool.beq_eq_decide_eq] using e]; exact i2 _ h
    · cases h
    · rename_i e; rw [chosen, show [m].contains s = false by simpa [Bool.beq_eq_decide_eq] using e]; exact i3 h
omit [Dy] in
theorem sts_nil (hH : BeforeOk how.before W R K) {n} (h : sts wr how n N T last c [] = some ss) : ss = [] := by
  cases n with
  | zero => cases h
  | succ n => simp only [sts, hH.nil, Option.getD_none, Option.some.injEq] at h; exact h.symm

variable (L : Laws wr W R K M) (hH : HowOk how W R K M) (hF : Fit R N)
include L hH hF
/-- **What `sts` writes for statements does what they do.** -/
theorem sts_ok : ∀ n {last c b ss}, sts wr how n N T last c b = some ss → Right W R N K M T last c b ss
  | 0, _, _, _, _, h => by cases h
  | n + 1, last, c, b, ss, h => fun ρ σ o hs hd => by
    have ih : ∀ {last c b ss}, sts wr how n N T last c b = some ss → Right W R N K M T last c b ss := @sts_ok n
    have ex_ok : Good W R K M (ex wr n) := @ex_does _ _ _ _ _ _ _ _ _ L n
    have lst : ∀ {b : List JS} {c' : Cx} {more : List S}, sts wr how n N T last c' b = some more → (last && b.isEmpty) = true → last = true ∧ more = [] := by
      intro b c' more hm h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨h1, rfl⟩ := h; exact ⟨h1, sts_nil hH.before hm⟩
    rw [sts] at h
    simp only [How.first, How.type, How.seq, hH.typed] at h
    generalize hb : (how.before c b).getD b = b' at h
    suffices hg : ∀ {o}, DSs K ρ b' o → ∃ r, Gives (stmts · M σ ss) r ∧ Ok W R T last c (sets b') (giving · b') ρ o r by
      cases hh : how.before c b with
      | none => rw [hh] at hb; cases hb; exact hg hd
      | some b2 =>
        rw [hh] at hb; cases hb
        obtain ⟨o', h1, h2⟩ := hH.before.ok hh hs hd
        obtain ⟨r, a, b⟩ := hg h1; exact ⟨r, a, h2 b⟩
    clear hd hb
    intro o hd
    split at h
    · cases h; exact right_nil _ _ _ hs hd
    · -- `const`
      rename_i x t' e b
      split at h
      · cases h
      rename_i hx
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨y, t⟩, hy, s, hs', more, hm, rfl⟩ := h
      cases hd with
      | const hw hd =>
        obtain ⟨v, hv, sv⟩ := ex_ok hs.state hs' hw
        simp only [Cx.has, Bool.or_eq_true, not_or, Bool.not_eq_true] at hx
        have hnew : x ∉ ρ.map (·.1) := fun h => by rw [hs.only x h] at hx; cases hx.1
        refine put_ok (x := x) (y := y) (t := t') hs hF ⟨t, hy⟩ (fun z hz => look_cons_ne hz) ⟨[x], rfl⟩ (List.nodup_cons.2 ⟨hnew, hs.once⟩) (fun z hz => by simpa using hz) ?_ ?_ ?_
          (fun z hz => look_cons_ne hz) look_cons_eq (fun z hz => ?_) (fun _ w' h => by rw [look_cons_eq] at h; cases h; exact sv) (fun h => absurd h hnew) (fun z _ h => by simp [giving1] at h)
          (ss_one (st_set (hH.given hv sv))) id hd (ih hm)
        · rfl
        · rfl
        · rfl
        · simp only [Cx.forget]; rw [Bool.eq_iff_iff]; simp [hz]
      | subRet h | subCont h | subNext h => cases h
    · -- `decl`
      rename_i x t' b
      split at h
      · cases h
      rename_i hx
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨y, t⟩, hy, more, hm, rfl⟩ := h
      cases hd with
      | decl hd =>
        simp only [Cx.has, Bool.or_eq_true, not_or, Bool.not_eq_true] at hx
        have hnew : x ∉ ρ.map (·.1) := fun h => by rw [hs.only x h] at hx; cases hx.1
        have hpre : ∃ σ1, Gives (stmts · M σ (if how.declares then [.decl y "" none] else [])) (.next σ1) ∧ ∀ {c1 ρ1}, c1.unset.contains x = true → At W R N c1 ρ1 ((y, .unset) :: σ) → At W R N c1 ρ1 σ1 := by
          cases how.declares
          · exact ⟨σ, ss_nil, fun hu h => h.none hs.state.clear hF hy hu⟩
          · exact ⟨_, ss_one st_none, fun _ h => h⟩
        obtain ⟨σ1, hpre, hσ⟩ := hpre
        refine put_ok (x := x) (y := y) (t := t') (v := .unset) hs hF ⟨t, hy⟩ (fun z hz => look_cons_ne hz) ⟨[x], rfl⟩ (List.nodup_cons.2 ⟨hnew, hs.once⟩) (fun z hz => by simpa using hz) ?_ ?_ ?_
          (fun z hz => look_cons_ne hz) look_cons_eq (fun z hz => ?_) (fun h => by simp at h) (fun h => absurd h hnew) (fun z _ h => by simp [giving1] at h)
          hpre (hσ (by simp)) hd (ih hm)
        · rfl
        · rfl
        · rfl
        · rw [Bool.eq_iff_iff]; simp [hz]
      | subRet h | subCont h | subNext h => cases h
    · -- `set`
      rename_i x e b
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨y, t⟩, hy, s, hs', more, hm, rfl⟩ := h
      cases hd with
      | @set _ _ _ w0 _ _ hw hd =>
        obtain ⟨v, hv, sv⟩ := ex_ok hs.state hs' hw
        have hn := jset_names (ρ := ρ) (x := x) (w := w0)
        refine put_ok (x := x) (y := y) (t := t) hs hF (hs.names _ _ _ hy) (fun z hz => by rw [jset_look, ite_eq_right hz]) ⟨[], by rw [hn]; rfl⟩ (by rw [hn]; exact hs.once) (fun z hz => by rw [hn] at hz; exact .inr hz) ?_ ?_ ?_
          (fun z hz => ?_) ?_ (fun z hz => ?_) (fun _ w' h => ?_) (fun _ => ⟨by simp [sets1], ?_, hy⟩) (fun z hz h => absurd (by simpa [giving1] using h) hz)
          (ss_one (st_set (hH.given hv sv))) id hd (ih hm)
        · rfl
        · rfl
        · rfl
        · rfl
        · exact hy
        · simp only [Cx.forget]; rw [Bool.eq_iff_iff]; simp [hz]
        · rw [jset_look, ite_eq_left rfl] at h; cases hl : ρ.lookup x with
          | none => rw [hl] at h; cases h
          | some _ => rw [hl] at h; cases h; exact sv
        · simp [Cx.forget]
      | subRet h | subCont h | subNext h => cases h
    · -- `return`
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨s, hs', rfl⟩ := h
      cases hd with
      | ret hw => obtain ⟨v, hv, sv⟩ := ex_ok hs.state hs' hw; exact ⟨_, ss_one (st_ret (hH.given hv sv)), .ret sv⟩
      | subRet h | subCont h | subNext h => cases h
    · -- `continue`
      cases h
      cases hd with
      | cont =>
        have : ∀ S, After W R c S (fun _ => false) ρ ρ σ := fun _ =>
          ⟨⟨[], rfl⟩, hs.once, fun _ _ _ => rfl, hs.state.clear, fun x y t w _ a b d => hs.state.vars x y t w a (b.elim id nofun) d⟩
        cases last
        · exact ⟨_, ss_one st_cont, .cont (this _)⟩
        · exact ⟨_, ss_nil, .last rfl (this _)⟩
      | subRet h | subCont h | subNext h => cases h
    · -- a block
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a, ha, more, hm, rfl⟩ := h
      obtain ⟨b0, o1, hsel, h1, hj⟩ := sub_inv (by exact trivial) hd
      cases hsel
      exact past_ok hs .block hj (ih ha _ _ _ hs h1) (lst hm) (ih hm)
    · -- `if`
      rename_i q a a' b
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, a1, h1, a2, h2, more, hm, rfl⟩ := h
      obtain ⟨b0, o1, hsel, h3, hj⟩ := sub_inv (by exact trivial) hd
      have hsel0 := hsel
      cases hsel with | @ifS _ _ tt _ _ hq =>
      have hv := bool_does ex_ok hs.state hx hq
      have hl : (last && b.isEmpty && !a'.isEmpty) = true → last = true ∧ more = [] := fun h => lst hm (Bool.and_eq_true_iff.1 h).1
      have hf : ∃ r, Gives (stmts · M σ (how.ifs x a1 a2)) r ∧ Ok W R T (last && b.isEmpty && !a'.isEmpty) c (sets (if tt then a else a')) (giving · (if tt then a else a')) ρ o1 r := by
        cases tt
        · obtain ⟨r, g, k⟩ := ih h2 _ _ _ (hs.learn hq) h3; exact ⟨r, hH.ifs hs.state.clear hv g, k.learned⟩
        · obtain ⟨r, g, k⟩ := ih h1 _ _ _ (hs.learn hq) h3; exact ⟨r, hH.ifs hs.state.clear hv g, k.learned⟩
      split at hm
      · rename_i hlv
        obtain ⟨hl1, he⟩ := Bool.and_eq_true_iff.1 hlv
        obtain rfl : a' = [] := List.isEmpty_iff.1 he
        obtain ⟨l1, _, l3⟩ := learn_rest (e := q) (c := c) (b := false)
        have tf : ∀ {ρ'}, o1 = .next ρ' → tt = false ∧ ρ' = ρ := by
          rintro ρ' rfl
          cases tt
          · cases h3; exact ⟨rfl, rfl⟩
          · exact absurd rfl (no_next h3 hl1)
        refine sub_ok hs hsel0 hj hf hl l1 (fun x h => by rw [l3]; exact h) (fun ρ' e x _ h => ?_) (fun ρ' σ' e _ _ g => ?_) (ih hm)
        · simp [giving1, giving] at h
        · obtain ⟨rfl, rfl⟩ := tf e
          have : σ' = σ := by
            cases h2' : n with
            | zero => rw [h2'] at h2; cases h2
            | succ m =>
              have := sts_nil hH.before h2; subst this
              exact (Ctl.next.inj (gives_one_value g (hH.ifs (tt := false) hs.state.clear hv ss_nil)))
          subst this
          rw [show Verification.pop ρ' ρ' = ρ' by simp [Verification.pop]]; exact hs.learn hq
      · exact past_ok hs hsel0 hj hf hl (ih hm)
    · -- `switch`
      rename_i k cs d b
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨dl, h1, arms, h2, h⟩ := h
      split at h
      · cases h
      rename_i hn
      have hn : (cs.map (·.1)).Nodup := by simpa using hn
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨sw, h3, more, hm, rfl⟩ := h
      obtain ⟨b0, o1, hsel, h4, hj⟩ := sub_inv (by exact trivial) hd
      have hsel0 := hsel
      cases hsel with | @switch _ _ s _ _ hk =>
      obtain ⟨i1, i2, i3⟩ := arms_ok (f := fun c b' => sts wr how n N T (last && b.isEmpty) c b') (s := s) (d := dl) h2
      have single : Single arms := ⟨by rw [i1]; exact (List.pairwise_map.1 hn).map _ fun a b h e => h (List.cons.inj e).1 |> fun h => by simp at h, fun a ha => by
        have := List.mem_map_of_mem (f := (·.1)) ha; rw [i1] at this
        obtain ⟨p, _, e⟩ := List.mem_map.1 this; exact ⟨p.1, e.symm⟩⟩
      have e : chosen s dl (merge (arms.filter fun a => !oneSs a.2 dl)) = chosen s dl arms := by
        rw [merge_eq, chosen_merge (single.filter _) rfl, chosen_filter single]
      refine past_ok (la := last && b.isEmpty) hs hsel0 hj ?_ (lst hm) (ih hm)
      suffices hg : ∃ r, Gives (stmts · M σ (chosen s dl arms)) r ∧ Ok W R T (last && b.isEmpty) c (sets ((cs.lookup s).getD d)) (giving · ((cs.lookup s).getD d)) ρ o1 r by
        obtain ⟨r, g, k⟩ := hg
        exact ⟨r, hH.switch ex_ok h3 hs.state hk (by rw [e]; exact g), k⟩
      cases hc : cs.lookup s with
      | none =>
        rw [hc] at h4
        obtain ⟨q1, q2⟩ := defaults_ok (la := last && b.isEmpty) hk cs hs hc
        obtain ⟨r, g, k⟩ := ih h1 _ _ _ q1 h4
        exact ⟨r, by rw [i3 hc]; exact g, q2 k⟩
      | some b0 =>
        rw [hc] at h4
        have := DEv.eqs (s := s) hk; rw [show decide (s = s) = true by simp] at this
        obtain ⟨r, g, k⟩ := ih (i2 _ hc) _ _ _ (hs.learn this) h4
        exact ⟨r, g, k.learned⟩
end Leanto.Backend.Dyn.Tree
