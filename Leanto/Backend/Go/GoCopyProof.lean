import Leanto.Backend.Go.GoMakeProof
/-!
# A structure with some fields changed

`y := x` and `y.f = …` for each field that changes, before the statement; then `y`.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open RuntimeGo
open Check.Read Model
attribute [local instance] goLang

variable [JHost] {W : W} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t u : Ty} {d : Data} {e : JE} {w : J} {v : Val}
  {s : Out} {sure : Bool}

/-! ## Setting fields -/

section
omit [JHost]
theorem set_keys {x v} : ∀ {l : Model.Env}, (Model.set l x v).map (·.1) = l.map (·.1)
  | [] => rfl
  | (y, w) :: l => by
    unfold Model.set; split
    · rename_i h; simp [h]
    · simp [set_keys (l := l)]
theorem set_same {x v} : ∀ {l : Model.Env}, x ∈ l.map (·.1) → (Model.set l x v).lookup x = some v
  | (y, w) :: l, h => by
    unfold Model.set; split
    · simp [List.lookup]
    · rename_i hne
      have : (x == y) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hne e.symm
      simp only [List.lookup, this]
      refine set_same ?_
      rcases List.mem_cons.1 h with e | h; exact absurd e.symm hne; exact h
theorem set_other {x z v} (hz : z ≠ x) : ∀ {l : Model.Env}, (Model.set l x v).lookup z = l.lookup z
  | [] => rfl
  | (y, w) :: l => by
    unfold Model.set; split
    · rename_i h; subst h; simp only [List.lookup, beq_eq_false_iff_ne.2 hz]
    · simp only [List.lookup, set_other hz]
/-- `l` with the fields of `new` set, one after another. -/
def fieldSets (l : Model.Env) : List (String × Val) → Model.Env
  | [] => l | (f, v) :: new => fieldSets (Model.set l f v) new
theorem sets_keys : ∀ {new l}, (fieldSets l new).map (·.1) = l.map (·.1)
  | [], _ => rfl
  | (f, v) :: new, l => by rw [fieldSets, sets_keys, set_keys]
theorem sets_other {z} : ∀ {new l}, z ∉ new.map (·.1) → (fieldSets l new).lookup z = l.lookup z
  | [], _, _ => rfl
  | (f, v) :: new, l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [fieldSets, sets_other h.2, set_other h.1]
theorem sets_mem {z v} : ∀ {new l}, (new.map (·.1)).Nodup → (∀ y ∈ new.map (·.1), y ∈ l.map (·.1)) → (z, v) ∈ new → (fieldSets l new).lookup z = some v
  | (f, v') :: new, l, hn, hl, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [fieldSets]
    rcases List.mem_cons.1 h with e | h
    · cases e
      rw [sets_other hn.1, set_same (hl _ (.head _))]
    · exact sets_mem hn.2 (fun y hy => by rw [set_keys]; exact hl y (.tail _ hy)) h
theorem lookup_isSome {x} : ∀ {l : Model.Env}, x ∈ l.map (·.1) → (l.lookup x).isSome
  | (y, w) :: l, h => by
    simp only [List.lookup]; split
    · rfl
    · rename_i e
      rcases List.mem_cons.1 h with e' | h
      · subst e'; simp at e
      · exact lookup_isSome h
/-- The statements set the fields. -/
theorem sets_run {y T} : ∀ {new : List (String × X)} {vs : List Val} {l : Model.Env}, (∀ l, EvalsL M ((y, .data T l) :: σ) (new.map (·.2)) vs) → vs.mapM held = some vs →
    (∀ f ∈ new.map (·.1), f ∈ l.map (·.1)) →
    Runs M ((y, .data T l) :: σ) (new.map fun (f, x) => .setF y f x) ((y, .data T (fieldSets l ((new.map (·.1)).zip vs))) :: σ)
  | [], vs, l, h, _, _ => by simpa [fieldSets] using Runs.nil
  | (f, x) :: new, vs, l, h, hh, hf => by
    have split' : ∃ v vs', vs = v :: vs' ∧ (∀ l, Evals M ((y, .data T l) :: σ) x v) ∧ ∀ l, EvalsL M ((y, .data T l) :: σ) (new.map (·.2)) vs' := by
      cases vs with
      | nil => obtain ⟨n, h⟩ := h l; have := evals_length (h n (Nat.le_refl _)); simp at this
      | cons v vs' =>
        refine ⟨v, vs', rfl, fun l => ?_, fun l => ?_⟩
        all_goals
          obtain ⟨n, h⟩ := h l
          refine ⟨n, fun m hm => ?_⟩
          have h := h (m + 1) (by omega)
          dsimp only at h
          rw [List.map_cons, evals] at h
          obtain ⟨_, h1, h2⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨_, h3, e⟩ := Option.map_eq_some_iff.1 h2
          cases e
        · exact h1
        · exact h3
    obtain ⟨v, vs', rfl, h1, h2⟩ := split'
    have hv : held v = some v ∧ vs'.mapM held = some vs' := by
      rw [List.mapM_cons] at hh
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hh
      obtain ⟨a, ha, b, hb, e⟩ := hh
      cases e; exact ⟨ha, hb⟩
    simp only [List.map_cons, List.zip_cons_cons, fieldSets]
    refine .cons (σ₁ := (y, .data T (Model.set l f v)) :: σ) ?_ (sets_run h2 hv.2 fun g hg => by rw [set_keys]; exact hf g (.tail _ hg))
    obtain ⟨n, h1⟩ := h1 l
    refine ⟨n + 1, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 := h1 m (by omega); dsimp only at h1 ⊢
    rw [stmt]; simp only [h1, Option.bind_some, hv.1, List.lookup, beq_self_eq_true, lookup_isSome (hf f (.head _)), ite_true, Model.set]
/-- Two structures are one value if their fields are. -/
theorem sameL_of {g : String → String} : ∀ {fs : List (String × Ty)} {js : List J} {vs : List Val}, (fs.map (·.1)).Nodup → (fs.map (g ·.1)).Nodup → js.length = fs.length →
    vs.length = fs.length → (∀ f u, (f, u) ∈ fs → ∃ j v, ((fs.map (·.1)).zip js).lookup f = some j ∧ ((fs.map (g ·.1)).zip vs).lookup (g f) = some v ∧ Same W u j v) →
    SameL W (fs.map (·.2)) js vs
  | [], [], [], _, _, _, _, _ => .nil
  | (f, u) :: fs, j :: js, v :: vs, hn, hg, h1, h2, h => by
    simp only [List.map_cons, List.nodup_cons] at hn hg
    refine .cons ?_ (sameL_of (g := g) hn.2 hg.2 (by simpa using h1) (by simpa using h2) fun f' u' hm => ?_)
    · obtain ⟨j', v', a, b, e⟩ := h f u (.head _)
      simp at a b; subst a b; exact e
    · obtain ⟨j', v', a, b, e⟩ := h f' u' (.tail _ hm)
      have e1 : (f' == f) = false := by
        simp only [beq_eq_false_iff_ne]; rintro rfl; exact hn.1 (List.mem_map.2 ⟨_, hm, rfl⟩)
      have e2 : (g f' == g f) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; exact hg.1 (e ▸ List.mem_map.2 ⟨_, hm, rfl⟩)
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, e1, e2] at a b
      exact ⟨j', v', a, b, e⟩
end

/-! ## The copy -/

omit [JHost] in
theorem same_struct (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) (hs : d.shape = .struct) {k ts} (hc : d.ctors = [(k, ts)]) :
    ∃ js vs, SameL W (ts.map (·.2)) js vs ∧ w = .obj ((ts.map (·.1)).zip js) ∧ v = .data d.base ((ts.map (W.field ·.1)).zip vs) := by
  rcases same_plain hW h hd (plain_of hW hd (by rw [hs]; nofun)) (not_chars hW hd (by rw [hs]; nofun)) (not_bool hW hd (by rw [hs]; nofun)) with
    ⟨_, _, _, _, _, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, js, vs, _, h1, h2, h3, h4⟩ | ⟨_, _, _, _, e, _⟩
  · rw [hs] at e; cases e
  · rw [hs] at e; cases e
  · rw [hc] at h1; cases h1; exact ⟨js, vs, h2, h3, h4⟩
  · rw [hs] at e; cases e
/-- Each field with its expression and what that gives. -/
theorem triples : ∀ {fs : List String} {es ws}, DEvs K ρ es ws → es.length = fs.length →
    ∃ T : List (String × JE × J), T.map (·.1) = fs ∧ T.map (·.2.1) = es ∧ T.map (·.2.2) = ws ∧ ∀ p ∈ T, DEv K ρ p.2.1 p.2.2
  | [], _, _, .nil, _ => ⟨[], rfl, rfl, rfl, nofun⟩
  | f :: fs, _, _, .cons (e := e) (w := w) h hs, hl => by
    obtain ⟨T, rfl, rfl, rfl, h4⟩ := triples (fs := fs) hs (by simpa using hl)
    exact ⟨(f, e, w) :: T, rfl, rfl, rfl, fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; exact h; exact h4 p hp⟩
  | [], _, _, .cons .., hl => by simp at hl
  | _ :: _, _, _, .nil, hl => by simp at hl
theorem devs_of : ∀ {T : List (String × JE × J)}, (∀ p ∈ T, DEv K ρ p.2.1 p.2.2) → DEvs K ρ (T.map (·.2.1)) (T.map (·.2.2))
  | [], _ => .nil
  | p :: _, h => .cons (h p (.head _)) (devs_of fun q hq => h q (.tail _ hq))
omit [JHost] in
theorem sameL_mem {f : String × JE × J → Ty} {g : String → String} : ∀ {T : List (String × JE × J)} {vs}, SameL W (T.map f) (T.map (·.2.2)) vs → ∀ p ∈ T,
    ∃ v, (g p.1, v) ∈ (T.map (g ·.1)).zip vs ∧ Same W (f p) p.2.2 v
  | q :: T, _, .cons h hs, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, .head _, h⟩
    · obtain ⟨v, a, b⟩ := sameL_mem (g := g) hs p hp; exact ⟨v, .tail _ a, b⟩
omit [JHost] in
theorem zip_maps {α β γ} (f : α → β) (g : α → γ) : ∀ l : List α, (l.map f).zip (l.map g) = l.map fun a => (f a, g a)
  | [] => rfl
  | a :: l => by simp [zip_maps f g l]

theorem copy_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {ts : List (String × Ty)} {es ws k o} (hd : W.data t = some d)
    (hsh : d.shape = .struct) (hc : d.ctors = [(k, ts)]) (hk : (key e).isSome = true) (he : DEv K ρ e (.obj o)) (hw : DEvs K ρ es ws) (hlen : es.length = ts.length) :
    Gets M (exCopy r c sure t ts (ts.map (·.1)) es e) s σ (Same W t (.obj ((ts.map (·.1)).zip ws))) := by
  have F := W.fine hs.ok hd
  obtain ⟨n1, n2, _⟩ := F.names k ts (by simp [hc])
  have hp : plain d := plain_of hs.ok hd (by rw [hsh]; nofun)
  obtain ⟨T, hT1, rfl, rfl, hT⟩ := triples (fs := ts.map (·.1)) hw (by simpa using hlen)
  obtain ⟨kp, hk⟩ := Option.isSome_iff_exists.1 hk
  have hlk := (key_look he hk).2
  -- a field that isn't set has the value that it had
  have old : ∀ p ∈ T, isNew e (p.1, p.2.1) = false → o.lookup p.1 = some p.2.2 := by
    rintro ⟨f, e', w⟩ hm hn
    have h := hT _ hm
    dsimp only at h hn ⊢
    unfold isNew at hn; split at hn
    · rename_i e1; cases e1
      simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hn
      obtain ⟨rfl, hn⟩ := hn
      cases h with | mem h ho =>
      have := (key_look h (by rw [← hn]; exact hk)).2
      rw [hlk] at this; cases this; exact ho
    · cases hn
  have nT : (T.map (·.1)).Nodup := by rw [hT1]; exact n1
  have gT : T.map (W.field ·.1) = ts.map (W.field ·.1) := by
    have := congrArg (List.map W.field) hT1; rwa [List.map_map, List.map_map] at this
  have mT : ∀ f u, (f, u) ∈ ts → ∃ p ∈ T, p.1 = f := fun f u hm => by
    have : f ∈ T.map (·.1) := by rw [hT1]; exact List.mem_map.2 ⟨_, hm, rfl⟩
    exact List.mem_map.1 this
  have wT : ∀ p ∈ T, ((ts.map (·.1)).zip (T.map (·.2.2))).lookup p.1 = some p.2.2 := fun p hp => by
    rw [← hT1, zip_maps]
    exact lookup_of_mem (by rw [List.map_map]; exact nT) (List.mem_map.2 ⟨p, hp, rfl⟩)
  -- the new fields
  have hnew : ((ts.map (·.1)).zip (T.map (·.2.1))).filter (isNew e) = (T.filter fun p => isNew e (p.1, p.2.1)).map fun p => (p.1, p.2.1) := by
    rw [← hT1, zip_maps, List.filter_map]; rfl
  unfold exCopy; rw [hnew]; dsimp only
  generalize hN : (T.filter fun p => isNew e (p.1, p.2.1)) = N
  have hNT : ∀ p ∈ N, p ∈ T := fun p hp => by rw [← hN] at hp; exact (List.mem_filter.1 hp).1
  split
  · rename_i h0
    have h0 : N = [] := by simpa using h0
    refine (hr _ _ _ _ _ _ _ _ hs hl he).imp fun v sv => ?_
    obtain ⟨js, vs, h1, h2, rfl⟩ := same_struct hs.ok sv hd hsh hc
    cases h2
    have hL := h1.length; simp at hL
    refine .struct hd hp hsh hc (sameL_of (g := W.field) n1 n2 (by have := congrArg List.length hT1; simpa using this) (by omega) fun f u hm => ?_)
    obtain ⟨p, hp, rfl⟩ := mT f u hm
    have hn : isNew e (p.1, p.2.1) = false := by
      rw [Bool.eq_false_iff]; intro h
      have : p ∈ N := by rw [← hN]; exact List.mem_filter.2 ⟨hp, h⟩
      rw [h0] at this; cases this
    obtain ⟨j, v, a1, a2, a3⟩ := field_get (g := W.field) h1 n1 n2 (lookup_of_mem n1 hm)
    have := old p hp hn; rw [a1] at this; cases this
    exact ⟨_, v, wT p hp, a2, a3⟩
  refine (hr _ _ _ _ _ _ _ _ hs hl he).bind fun x v s₁ σ₁ h1 hx sv => ?_
  obtain ⟨hs₁, hl₁⟩ := hs.step hl h1
  have hd1 : DEvs K ρ ((N.map fun p => (p.1, p.2.1)).map (·.2)) (N.map (·.2.2)) := by
    rw [List.map_map]; exact devs_of fun p hp => hT p (hNT p hp)
  refine (all_does hr hs₁ hl₁ hd1).bind fun ys vn s₂ σ₂ h2 hy sy => ?_
  rw [List.map_map] at sy
  obtain ⟨js, v0, b1, b2, rfl⟩ := same_struct hs.ok sv hd hsh hc
  cases b2
  have hx := hx.step h2
  intro z s' e'
  obtain ⟨y, s₃, e1, e'⟩ := bind_eq.1 e'
  obtain ⟨_, s₄, e2, e'⟩ := bind_eq.1 e'
  obtain ⟨rfl, rfl⟩ := pure_eq.1 e'
  have hyn : c.other s₂.taken (c.hint e) ∉ s₂.taken := fun h => hs.free _ _ (.tail _ h)
  generalize hY : c.other s₂.taken (c.hint e) = Y at hyn
  have e1 : some (Y, { s₂ with taken := Y :: s₂.taken }) = some (y, s₃) := by rw [← hY]; exact e1
  cases e1; cases e2
  have hy_ : y ≠ "_" := by
    rintro rfl
    exact hyn (h2.taken _ (h1.taken _ (hl _ (hs.reserved _ (lits (by simp))))))
  have more : ∀ l : Model.Env, More s₂.taken σ₂ ((y, .data d.base l) :: σ₂) := fun l => ⟨[(y, .data d.base l)], rfl, by simpa using hyn⟩
  have hlen1 := hy.length; have hlen2 := sy.length; simp at hlen2
  -- the fields that are set, by their names in Go
  let new : List (String × X) := (N.map (W.field ·.1)).zip ys
  have hset : (((N.map fun p => (p.1, p.2.1)).map (·.1)).zip ys).map (fun (f, x) => S.setF y (c.field f) x) = new.map fun (f, x) => S.setF y f x := by
    have : new = (((N.map fun p => (p.1, p.2.1)).map (·.1)).zip ys).map fun q => (W.field q.1, q.2) := by
      simp only [new, List.map_map]
      rw [show (N.map (W.field ·.1)) = (N.map ((·.1) ∘ fun p : String × JE × J => (p.1, p.2.1))).map W.field by rw [List.map_map]; rfl, List.zip_map_left]; rfl
    rw [this, hs.field]; simp only [List.map_map]; rfl
  have k1 : new.map (·.1) = N.map (W.field ·.1) := List.map_fst_zip (by simp; omega)
  have k2 : new.map (·.2) = ys := List.map_snd_zip (by simp; omega)
  have hNk : ∀ f ∈ N.map (W.field ·.1), f ∈ ((ts.map (W.field ·.1)).zip v0).map (·.1) := fun f hf => by
    rw [List.map_fst_zip (by have := b1.length; simp at this ⊢; omega), ← gT]
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
    exact List.mem_map.2 ⟨p, hNT p hp, rfl⟩
  have run := sets_run (M := M) (σ := σ₂) (y := y) (T := d.base) (new := new) (vs := vn) (l := (ts.map (W.field ·.1)).zip v0)
    (fun l => by rw [k2]; exact hy _ (more l)) sy.held (by rw [k1]; exact hNk)
  rw [k1] at run
  generalize hR : fieldSets ((ts.map (W.field ·.1)).zip v0) ((N.map (W.field ·.1)).zip vn) = R at run
  have rk : R.map (·.1) = ts.map (W.field ·.1) := by
    rw [← hR, sets_keys, List.map_fst_zip (by have := b1.length; simp at this ⊢; omega)]
  have rz : R = (ts.map (W.field ·.1)).zip (R.map (·.2)) := by rw [← rk, zip_maps]; simp
  refine ⟨(y, .data d.base R) :: σ₂, .data d.base R, ⟨fun y hy => .tail _ hy, ⟨_, rfl, ?_⟩, more R⟩, fun σ' hm => ?_, ?_⟩
  · rw [hset]
    refine .cons (σ₁ := (y, .data d.base ((ts.map (W.field ·.1)).zip v0)) :: σ₂) ?_ run
    obtain ⟨n, h⟩ := hx.now
    refine ⟨n + 1, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h := h m (by omega); dsimp only at h ⊢
    rw [stmt]; simp only [h, Option.bind_some, held, Option.map_some, hy_, mentions_no hy_, Bool.false_eq_true, ite_false]
  · refine ev_var ?_ rfl
    rw [hm.lookup (.head _)]; simp [List.lookup]
  · rw [rz]
    have hNn : (N.map (W.field ·.1)).Nodup := by
      rw [← hN]; exact ((List.filter_sublist (l := T)).map _).nodup (by rw [gT]; exact n2)
    refine .struct hd hp hsh hc (sameL_of (g := W.field) n1 n2 (by have := congrArg List.length hT1; simpa using this)
      (by have := congrArg List.length rk; simpa using this) fun f u hm => ?_)
    obtain ⟨p, hp', rfl⟩ := mT f u hm
    have hu := lookup_of_mem n1 hm
    rw [← rz]
    by_cases hn : isNew e (p.1, p.2.1) = true
    · have hpN : p ∈ N := by rw [← hN]; exact List.mem_filter.2 ⟨hp', hn⟩
      obtain ⟨v, a1, a2⟩ := sameL_mem (g := W.field) sy p hpN
      refine ⟨_, v, wT p hp', ?_, by simpa [hu] using a2⟩
      rw [← hR]
      refine sets_mem ?_ ?_ a1
      · rw [List.map_fst_zip (by simp; omega)]; exact hNn
      · rw [List.map_fst_zip (by simp; omega)]; exact hNk
    · have hn : isNew e (p.1, p.2.1) = false := by simpa using hn
      obtain ⟨j, v, a1, a2, a3⟩ := field_get (g := W.field) b1 n1 n2 hu
      have := old p hp' hn; rw [a1] at this; cases this
      refine ⟨_, v, wT p hp', ?_, a3⟩
      rw [← hR, sets_other, a2]
      rw [List.map_fst_zip (by simp; omega)]
      intro hm'
      obtain ⟨q, hq, e⟩ := List.mem_map.1 hm'
      have : q = p := pick (f := fun p : String × JE × J => W.field p.1) e (l := T) (by rw [gT]; exact n2) (hNT q hq) hp'
      subst this
      rw [← hN] at hq
      have := (List.mem_filter.1 hq).2
      rw [hn] at this; cases this

end Leanto.Backend.Go.Tree
