import Leanto.Backend.Dyn.ExprProof
import Leanto.Backend.Dyn.Stmts
import Leanto.Backend.Flow.FnProof
/-!
# What Python, Ruby and Java do alike in statements

`flow_ok`: what the shared proof of statements (Flow/StmtProof.lean) asks, where a language's way to write a `switch`, and what is
done to the tree first, do what is asked of them (`HowOk`).
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn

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

def down : Flow.Ctl Val → Ctl | .next σ => .next σ | .ret v => .ret v | .cont σ => .cont σ
/-- A language of these, where what is said of the whole file is `cx`. -/
def side (W : W) (R : String → Prop) (M : Module) (cx : Cx) (h : W.okTypes = true ∧ cx.w = W) : Flow.Side Val where
  Ev := Evals M
  Run σ ss r := Gives (stmts · M σ ss) (down r)
  nil := ss_nil
  app := ss_append
  stop h hr := ss_append_leave h fun σ1 e => by rename_i r; cases r <;> cases e; exact hr _ rfl
  cont := ss_one st_cont
  Same := Same W
  cx := cx
  R := R
  kinds := by rw [show cx.data = W.data from funext (data_w h.2)]; exact same_kinds h.1
  own := False

/-! ## What is asked of a language -/

/-- `h.switch` writes the case that the value of `k` takes. -/
def SwitchOk (sw : Switch) (W : W) (R : String → Prop) (K : Calls) (M : Module) : Prop :=
  ∀ {r c k as d ss ρ σ s x}, Good W R K M r → sw r c k as d = some ss → State W R c ρ σ → DEv K ρ k (.str s) → Gives (stmts · M σ (chosen s d as)) x → Gives (stmts · M σ ss) x
structure HowOk (h : How) (W : W) (R : String → Prop) (K : Calls) (M : Module) : Prop where
  before : ∀ {cx hW N}, Flow.BeforeOk (side W R M cx hW) N K h.before := by exact ⟨fun _ => rfl, nofun⟩
  switch : SwitchOk h.switch W R K M
  ifs : ∀ {x a b tt σ r}, Clear R σ → Evals M σ x (.bool tt) → Gives (stmts · M σ (if tt then a else b)) r → Gives (stmts · M σ (h.ifs x a b)) r := by exact fun _ h g => ss_one (st_if h (no_named h) g)
  given : ∀ {σ t x w v}, Evals M σ x v → Same W t w v → Evals M σ (h.given t x) v := by exact fun h _ => h
  typed : h.typed = none := by rfl

/-! ## All -/

variable {wr : Wr} {how : How} {W : W} {R : String → Prop} {N : Flow.Names} {K : Calls} {M : Module} {cx c : Cx} {hW : W.okTypes = true ∧ cx.w = W} {ρ : JEnv} {σ : Env} {T : Ty}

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
omit [Verification.Lang] [JHost] in
theorem state (hs : Flow.At (side W R M cx hW) N c ρ σ) : State W R c ρ σ :=
  ⟨(congrArg Cx.w hs.fixed).trans hW.2, hW.1, hs.clear, hs.vars, hs.knows⟩
theorem write_ok {r : Rec} (hr : Good W R K M r) : Flow.WriteOk (side W R M cx hW) N K (write r) := by
  intro c sure t e l p x ρ σ w h hs he
  obtain ⟨x, h, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  obtain ⟨v, hv, sv⟩ := hr (state hs) h he
  exact ⟨σ, v, ss_nil, fun _ h => h, fun _ _ => rfl, hs.clear, nofun, fun _ => ⟨rfl, rfl⟩, hv, sv⟩
/-- What was written, where these tests came out so. -/
theorem within_ok {go : Flow.Go} {last b ss} {qs : List (Bool × JE)} (hgo : Flow.GoOk (side W R M cx hW) N K T go) (h : go (qs.foldl (fun c (v, q) => c.learn v q) c) last b = some ss)
    (hq : ∀ p ∈ qs, DEv K ρ p.2 (.bool p.1)) : Flow.Right (side W R M cx hW) N K T c last b ρ ss := fun _ _ hs hd => by
  obtain ⟨a1, a2, a3, a4⟩ := hs.learns hq
  obtain ⟨r, g, k⟩ := hgo _ _ _ _ _ h _ _ a1 hd
  exact ⟨r, g, k.same a2 a3 a4 (fun _ _ => rfl) .refl⟩
theorem flow_ok (hH : HowOk how W R K M) (hF : Flow.Fit (side W R M cx hW) N) :
    Flow.HowOk (side W R M cx hW) N K T (fun ex => ∃ r, Good W R K M r ∧ ex = write r) how.flow where
  before := hH.before
  given := hH.given
  ret h _ := ss_one (st_ret h)
  set h _ _ := ⟨_, ss_one (st_set h), look_cons_eq, fun z hz => look_cons_ne hz, nofun⟩
  first := fun h _ _ hv _ a b => by
    simp only [How.flow, How.first, hH.typed] at h; cases h; exact ⟨_, ss_cons (st_set hv) a, b⟩
  decl := fun {go c last x y u t b ss ρ σ o} hgo h hx hN hs hd => by
    simp only [How.flow, How.type, hH.typed, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨more, hm, rfl⟩ := h
    cases hd with
    | decl hd =>
      have hpre : ∃ σ1, Gives (stmts · M σ (if how.declares then [.decl y "" none] else [])) (.next σ1) ∧ ∀ z, z ≠ y → σ1.lookup z = σ.lookup z := by
        cases how.declares
        · exact ⟨σ, ss_nil, fun _ _ => rfl⟩
        · exact ⟨_, ss_one st_none, fun z hz => look_cons_ne hz⟩
      obtain ⟨σ1, hpre, ho⟩ := hpre
      obtain ⟨r, a, b⟩ := Flow.new_ok (last := last) (t := u) (v := .unset) (c1 := { c.forget x with vars := (x, y, u) :: c.vars, unset := x :: c.unset }) hs hF (s := .decl x u) hN hx
        (fun h => h.elim (fun h => by simp at h) nofun) ho nofun (by rfl) (by rfl) (by rfl) (fun _ h => h) (by rfl) (fun z hz => by simp [hz]) (fun h => by simp at h) (fun _ => by simp [giving1]) hd (hgo _ _ _ _ _ hm)
      exact ⟨r, ss_append hpre a, b⟩
    | subRet h | subCont h | subNext h => cases h
  seq := fun h a b => by simp only [How.flow, How.seq, hH.typed] at h; cases h; exact ⟨_, _, rfl, a, b⟩
  within _ hgo h hq := within_ok hgo h hq
  test := fun {ex go c last q a a' b' l s ρ σ tt o} hx hgo h _ hb hs hq hd => by
    obtain ⟨r, hr, rfl⟩ := hx
    simp only [How.flow, reads_write, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, a1, h1, e⟩ := h
    cases e
    have hv := bool_does hr (state hs) hx hq
    refine ⟨fun _ h => h, ?_⟩
    cases tt
    · obtain ⟨r, g, k⟩ := hb rfl _ _ hs hd; exact ⟨r, hH.ifs hs.clear hv g, k⟩
    · obtain ⟨r, g, k⟩ := within_ok (qs := [(true, q)]) hgo h1 (fun p hp => by cases List.mem_singleton.1 hp; exact hq) _ _ hs hd; exact ⟨r, hH.ifs hs.clear hv g, k⟩
  switch := fun {ex go c last k cs d rest ss ρ σ o} hx hgo hnil h hs hd => by
    obtain ⟨r, hr, rfl⟩ := hx
    simp only [How.flow, reads_write, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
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
    obtain ⟨i1, i2, i3⟩ := arms_ok (f := fun c b' => go c (last && rest.isEmpty) b') (s := s) (d := dl) h2
    have single : Single arms := ⟨by rw [i1]; exact (List.pairwise_map.1 hn).map _ fun a b h e => h (List.cons.inj e).1, fun a ha => by
      have := List.mem_map_of_mem (f := (·.1)) ha; rw [i1] at this
      obtain ⟨p, _, e⟩ := List.mem_map.1 this; exact ⟨p.1, e.symm⟩⟩
    have e : chosen s dl (merge (arms.filter fun a => !oneSs a.2 dl)) = chosen s dl arms := by
      rw [merge_eq, chosen_merge (single.filter _) rfl, chosen_filter single]
    refine Flow.past_ok (la := last && rest.isEmpty) (l := c.taken) (fun _ h => h) hs hsel0 hj ?_ (fun h => ?_) fun _ _ => hgo _ _ _ _ _ hm
    · suffices hg : ∃ r, Gives (stmts · M σ (chosen s dl arms)) (down r) ∧ Flow.Ok (side W R M cx hW) T (last && rest.isEmpty) c (sets ((cs.lookup s).getD d)) (giving · ((cs.lookup s).getD d)) ρ σ o1 r by
        obtain ⟨r, g, k⟩ := hg
        exact ⟨r, hH.switch hr h3 (state hs) hk (by rw [e]; exact g), k⟩
      have test : ∀ m, DEv K ρ (.eqs k m) (.bool (decide (s = m))) := fun m => .eqs hk
      cases hc : cs.lookup s with
      | none =>
        rw [hc] at h4; rw [i3 hc]
        refine within_ok hgo h1 (fun p hp => ?_) _ _ hs h4
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
        have := test a.1; rwa [decide_eq_false] at this
        rintro rfl; rw [List.lookup_eq_none_iff] at hc; simpa using hc a ha
      | some b0 =>
        rw [hc] at h4
        refine within_ok (qs := [(true, .eqs k s)]) hgo (i2 _ hc) (fun p hp => ?_) _ _ hs h4
        cases List.mem_singleton.1 hp; simpa using test s
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨hl, rfl⟩ := h; exact ⟨hl, hnil _ _ _ hm⟩
end Leanto.Backend.Dyn.Tree
