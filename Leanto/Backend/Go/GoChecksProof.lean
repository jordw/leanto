import Leanto.Backend.Go.GoChecks
import Leanto.Backend.Go.GoStmtProof
import Leanto.Backend.Go.GoSwitchProof
/-!
# The checks of what a caller passes let through what they should

`Checked.passes`: a value that holds one of Lean's is let through. (That other values are refused is for the tests to say.)
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree
open Check.Read Model
open TypeScript (Ty.same Ty.same_eq)

structure Checked (W : Tree.W) (T : Checkers) (M : Module) : Prop where
  ok : W.ok = true
  builtin : ∀ b ∈ builtins, M.fns.find? (·.name == b) = none
  own : ∀ p ∈ T, ∃ g b, M.fns.find? (·.name == p.2) = some g ∧ g.params.map (·.1) = ["v"] ∧ checkBody W T p.1 = some b ∧ g.body = b ∧ p.2 ≠ "v" ∧ p.2 ≠ "i"

variable {W : Tree.W} {T : Checkers} {M : Module} {σ : Model.Env}

/-- No variable has the name of what the checks use. -/
def Apart (T : Checkers) (σ : Model.Env) : Prop := (∀ b ∈ builtins, σ.lookup b = none) ∧ ∀ p ∈ T, σ.lookup p.2 = none
/-- `t`'s check, of any code that gives `v`, gives `true`. -/
def Pass (T : Checkers) (M : Module) (t : Ty) (v : Val) : Prop :=
  ∀ ⦃e q σ⦄, ask T t e = some q → Apart T σ → Evals M σ e v → Evals M σ q (.bool true)

theorem ev_true (h : σ.lookup "true" = none) : Evals M σ (.id "true") (.bool true) := ev_name h (by simp [global])
theorem ev_false (h : σ.lookup "false" = none) : Evals M σ (.id "false") (.bool false) := ev_name h (by simp [global])
theorem ev_nil (h : σ.lookup "nil" = none) : Evals M σ (.id "nil") .nil := ev_name h (by simp [global])
theorem ev_not {q b} (h : Evals M σ q (.bool b)) : Evals M σ (.un "!" q) (.bool !b) := ev_un (by decide) h (by simp [unop])
theorem ev_foldT {xs : List X} {a} (h : Evals M σ a (.bool true)) (hs : ∀ x ∈ xs, Evals M σ x (.bool true)) : Evals M σ (xs.foldl (.bin "&&") a) (.bool true) := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih => exact ih (ev_and h (fun _ => hs _ (.head _)) nofun) fun x hx => hs x (.tail _ hx)
theorem ev_ands {xs : List X} (ht : σ.lookup "true" = none) (hs : ∀ x ∈ xs, Evals M σ x (.bool true)) : Evals M σ (ands xs) (.bool true) := by
  cases xs with
  | nil => exact ev_true ht
  | cons x xs => exact ev_foldT (hs _ (.head _)) fun x hx => hs x (.tail _ hx)
/-- One is true, and each other is true or false. -/
theorem ev_ors {xs : List X} {x} (hx : x ∈ xs) (h : Evals M σ x (.bool true)) (hs : ∀ x ∈ xs, ∃ b, Evals M σ x (.bool b)) : Evals M σ (ors xs) (.bool true) := by
  have go : ∀ (xs : List X) (a : X) (b : Bool), Evals M σ a (.bool b) → (b = true ∨ x ∈ xs) → (∀ x ∈ xs, ∃ b, Evals M σ x (.bool b)) → Evals M σ (xs.foldl (.bin "||") a) (.bool true) := by
    intro xs
    induction xs with
    | nil => intro a b ha hb _; rcases hb with rfl | hb; exact ha; cases hb
    | cons y xs ih =>
      intro a b ha hb hs
      cases b with
      | true => exact ih _ true (ev_or ha nofun fun _ => rfl) (.inl rfl) fun x hx => hs x (.tail _ hx)
      | false =>
        rcases hb with hb | hb
        · cases hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ih _ true (ev_or ha (fun _ => h) nofun) (.inl rfl) fun x hx => hs x (.tail _ hx)
        · obtain ⟨b, hy⟩ := hs y (.head _)
          exact ih _ b (ev_or ha (fun _ => hy) nofun) (.inr hb) fun x hx => hs x (.tail _ hx)
  cases xs with
  | nil => cases hx
  | cons a xs =>
    obtain ⟨b, ha⟩ := hs a (.head _)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact go xs _ true h (.inl rfl) fun x hx => hs x (.tail _ hx)
    · exact go xs a b ha (.inr hx) fun x hx => hs x (.tail _ hx)

/-! ### Statements -/

theorem leave_same {σ' : Model.Env} (h : σ'.length = σ.length) : Ctl.leave σ (.next σ') = .next σ' := by simp [Ctl.leave, Model.pop, h]
theorem run_ifF {q : X} {a : List S} (hq : ∀ e ts y, q ≠ .isA e ts (some y)) (h : Evals M σ q (.bool false)) : Gives (stmt · M σ (.ifS q a [])) (.next σ) := by
  refine (h.bind (k := fun n v => match v with
    | .bool true => (stmts n M σ a).map (Ctl.leave σ) | .bool false => (stmts n M σ []).map (Ctl.leave σ) | _ => none) ?_).succ fun _ => by
    rw [stmt]
    · rfl
    · exact hq
  have := Gives.map (k := Ctl.leave σ) (gives_nil (M := M) (σ := σ))
  rwa [leave_same rfl] at this
theorem run_ifT {q : X} {a : List S} {v} (hq : ∀ e ts y, q ≠ .isA e ts (some y)) (h : Evals M σ q (.bool true)) (h' : Gives (stmts · M σ a) (.ret v)) : Gives (stmt · M σ (.ifS q a [])) (.ret v) := by
  refine (h.bind (k := fun n v => match v with
    | .bool true => (stmts n M σ a).map (Ctl.leave σ) | .bool false => (stmts n M σ []).map (Ctl.leave σ) | _ => none) ?_).succ fun _ => by
    rw [stmt]
    · rfl
    · exact hq
  exact Gives.map (k := Ctl.leave σ) h'
theorem ss_next {s : S} {ss σ' r} (h : Gives (stmt · M σ s) (.next σ')) (h' : Gives (stmts · M σ' ss) r) : Gives (stmts · M σ (s :: ss)) r := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  refine ⟨max n m + 1, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have h := h i (by omega); have h' := h' i (by omega); dsimp only at h h' ⊢
  rw [stmts, h]; exact h'
theorem run_loop {b : List S} {v} (h : Gives (loop · M σ b) v) : Gives (stmt · M σ (.loop b)) (.ret v) := (Gives.map (k := Ctl.ret) h).succ fun _ => by rw [stmt]
theorem loop_ret {b : List S} {v} (h : Gives (stmts · M σ b) (.ret v)) : Gives (loop · M σ b) v := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 1, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have h := h i (by omega); dsimp only at h ⊢
  rw [loop, h]; rfl
theorem loop_next {b : List S} {σ' v} (hl : σ'.length = σ.length) (h : Gives (stmts · M σ b) (.next σ')) (h' : Gives (loop · M σ' b) v) : Gives (loop · M σ b) v := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  refine ⟨max n m + 1, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have h := h i (by omega); have h' := h' i (by omega); dsimp only at h h' ⊢
  rw [loop, h, Option.map_some, leave_same hl]; exact h'

/-! ### Values -/

theorem apart_of (H : Checked W T M) (h : ∀ y ∈ σ.map (·.1), y = "v" ∨ y = "i") : Apart T σ := by
  have none : ∀ b : String, b ≠ "v" → b ≠ "i" → σ.lookup b = none := fun b hv hi => look_none fun hm => (h b hm).elim hv hi
  refine ⟨fun b hb => none b ?_ ?_, fun p hp => ?_⟩
  · rintro rfl; revert hb; decide
  · rintro rfl; revert hb; decide
  · obtain ⟨_, _, _, _, _, _, a, b⟩ := H.own p hp; exact none _ a b
theorem kept (h : ∀ y ∈ σ.map (·.1), y = "v" ∨ y = "i") {b : String} (hv : b ≠ "v") (hi : b ≠ "i") : σ.lookup b = none := look_none fun hm => (h b hm).elim hv hi

/-- What a type's function gives, its check gives. -/
theorem pass_of (H : Checked W T M) {t v} (hs : t ≠ .str) (hc : t ≠ .char) (hh : held v = some v)
    (h : ∀ b, checkBody W T t = some b → Gives (stmts · M [("v", v)] b) (.ret (.bool true))) : Pass T M t v := by
  intro e q σ hq hσ he
  have hq : (T.find? fun p => Ty.same p.1 t).map (fun p => if isMap t then X.call (.mem e "Asked") [.id p.2] else .call (.id p.2) [e]) = some q := by
    unfold ask at hq; split at hq
    · exact absurd rfl hs
    · exact absurd rfl hc
    · exact hq
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hq
  have hm := List.mem_of_find?_eq_some hp
  have e' := Ty.same_eq (a := p.1) (b := t) (by simpa using List.find?_some hp); subst e'
  obtain ⟨g, b, hg, hps, hb, rfl, _, _⟩ := H.own p hm
  suffices hc : Gives (Model.call · M p.2 [v]) (.bool true) by
    split
    · exact ev_asked he (hσ.2 p hm) hh hc
    · exact ev_call (EvalsL.dots (evl_one he)) (evl_one he) (hc.imp fun n hc k hk => by
        have := hc k hk; dsimp only at this ⊢
        simp only [callId, hσ.2 p hm, hg, Option.isSome_some, ite_true, List.mapM_cons, List.mapM_nil, hh, Option.pure_def, Option.bind_eq_bind, Option.bind_some, this])
  obtain ⟨n, h⟩ := h _ hb
  refine ⟨n + 1, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have h := h i (by omega); dsimp only at h ⊢
  have hl : g.params.length = 1 := by have := congrArg List.length hps; simpa using this
  simp only [Model.call, hg, hl, hps,
    List.length_cons, List.length_nil, ne_eq, not_true_eq_false, ite_false, List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil, List.nil_append, h]

theorem zip_at {fs : List String} : ∀ {vs : List Val} {k : Nat} {f v}, fs.Nodup → fs[k]? = some f → vs[k]? = some v → (fs.zip vs).lookup f = some v := by
  induction fs with
  | nil => intro _ _ _ _ _ h; cases h
  | cons g fs ih =>
    intro vs k f v hn hf hv
    cases vs with
    | nil => cases hv
    | cons u vs =>
      cases k with
      | zero => cases hf; cases hv; simp
      | succ k =>
        have : f ≠ g := fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_of_getElem? hf)
        rw [List.zip_cons_cons, List.lookup_cons, beq_eq_false_iff_ne.2 this]; exact ih (List.nodup_cons.1 hn).2 hf hv
/-- Each part passes. -/
def Parts (T : Checkers) (M : Module) (ts : List Ty) (vs : List Val) : Prop := ∀ (k : Nat) (t : Ty) (v : Val), ts[k]? = some t → vs[k]? = some v → Pass T M t v
theorem asks_pass {e : X} {u : Val} {fs : List (String × Ty)} {vs} (hσ : Apart T σ) (he : Evals M σ e u) (hu : ∀ f, field u f = ((fs.map (W.field ·.1)).zip vs).lookup f)
    (hn : (fs.map (W.field ·.1)).Nodup) (hl : fs.length = vs.length) (h : Parts T M (fs.map (·.2)) vs) : ∀ q ∈ asks W T e fs, Evals M σ q (.bool true) := by
  intro q hq
  obtain ⟨⟨f, t⟩, hm, hq⟩ := List.mem_filterMap.1 hq
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
  have hk' : k < vs.length := by have := (List.getElem?_eq_some_iff.1 hk).1; omega
  have hv := List.getElem?_eq_getElem hk'
  exact h k t vs[k] (by rw [List.getElem?_map, hk]; rfl) hv hq hσ (ev_field he (by rw [hu]; exact zip_at hn (by rw [List.getElem?_map, hk]; rfl) hv))

theorem ret_true {q : X} (h : Evals M σ q (.bool true)) : Gives (stmts · M σ [.ret q]) (.ret (.bool true)) := gives_one (run_ret h rfl)
theorem isNil {v : Val} (hv : σ.lookup "v" = some v) (hn : σ.lookup "nil" = none) (h : v = .nil ∨ ∃ u, v = .ptr u) : Evals M σ (.bin "==" vX (.id "nil")) (.bool (v matches .nil)) := by
  rcases h with rfl | ⟨u, rfl⟩
  · exact ev_bin (by decide) (ev_var hv rfl) (ev_nil hn) (by simp [binop, like, plainEq])
  · exact ev_bin (by decide) (ev_var hv rfl) (ev_nil hn) (by simp [binop, like, plainEq])

theorem nat_of {k : Nat} (hk : k < 2) : Model.rt "NatOf" [.lit k] = some (.nat k) := by
  have : (k : Int) < 18446744073709551616 := by omega
  simp [Model.rt, this]
theorem array_passes (H : Checked W T M) {a : Ty} {vs : List Val} {q : X} (hq : ask T a (.idx vX (meth (.id "i") "Int")) = some q) (h : ∀ v ∈ vs, Pass T M a v) :
    Gives (stmts · M [("v", .arr vs)] [.decl "i" "" (some (rt "NatOf" [.int 0])),
     .loop [.ifS (.un "!" (meth (.id "i") "Lt" [rt "Len" [vX]])) [.ret (.id "true")] [],
            .ifS (.un "!" q) [.ret (.id "false")] [],
            .set "i" (meth (.id "i") "Add" [rt "NatOf" [.int 1]])]]) (.ret (.bool true)) := by
  have near1 : ∀ y ∈ ([("v", Val.arr vs)] : Model.Env).map (·.1), y = "v" ∨ y = "i" := by simp
  have near2 : ∀ i, ∀ y ∈ ([("i", Val.nat i), ("v", Val.arr vs)] : Model.Env).map (·.1), y = "v" ∨ y = "i" := by simp
  have bi : ∀ {σ : Model.Env}, (∀ y ∈ σ.map (·.1), y = "v" ∨ y = "i") → ∀ {f : String}, "rt." ++ f ∈ builtins → Builtin M σ ("rt." ++ f) := fun hσ _ hf =>
    ⟨(apart_of H hσ).1 _ hf, H.builtin _ hf⟩
  have one : ∀ {σ : Model.Env}, (∀ y ∈ σ.map (·.1), y = "v" ∨ y = "i") → ∀ k : Nat, k < 2 → Evals M σ (rt "NatOf" [.int k]) (.nat k) := fun hσ k hk =>
    ev_rt (bi hσ (by decide)) (by decide) (evl_one ev_int) (nat_of hk)
  refine ss_next (run_decl (one near1 0 (by omega)) rfl (by decide)) (gives_one (run_loop ?_))
  suffices ∀ (k i : Nat), i + k = vs.length → Gives (loop · M [("i", .nat i), ("v", .arr vs)] _) (.bool true) from this vs.length 0 (by omega)
  intro k
  induction k with
  | zero =>
    intro i e
    have hσ := near2 i
    refine loop_ret (gives_end (r' := .ret (.bool true)) (fun _ => nofun) (run_ifT (fun _ _ _ h => by cases h) ?_ (ret_true (ev_true (kept hσ (by decide) (by decide))))))
    refine ev_not (b := false) (ev_method (v := .nat i) (vs := [.nat vs.length]) (ev_var rfl rfl) (evl_one (ev_rt (bi hσ (by decide)) (by decide) (evl_one (ev_var rfl rfl)) (by simp [Model.rt]))) ?_)
    simp [Model.method]; omega
  | succ k ih =>
    intro i e
    have hσ := near2 i
    have hi : i < vs.length := by omega
    refine loop_next (σ' := [("i", .nat (i + 1)), ("v", .arr vs)]) rfl ?_ (ih (i + 1) (by omega))
    refine ss_next (run_ifF (fun _ _ _ h => by cases h) (ev_not (b := true) (ev_method (v := .nat i) (vs := [.nat vs.length]) (ev_var rfl rfl)
      (evl_one (ev_rt (bi hσ (by decide)) (by decide) (evl_one (ev_var rfl rfl)) (by simp [Model.rt]))) (by simp [Model.method, hi])))) ?_
    refine ss_next (run_ifF (fun _ _ _ h => by cases h) (ev_not (b := true) (h vs[i] (List.getElem_mem hi) hq (apart_of H hσ)
      (ev_index (ev_var rfl rfl) (ev_method (v := .nat i) (vs := []) (ev_var rfl rfl) evl_nil (by simp [Model.method])) ⟨i, .inl rfl, List.getElem?_eq_getElem hi⟩)))) ?_
    exact gives_one (run_set (v := .nat (i + 1)) (ev_method (v := .nat i) (vs := [.nat 1]) (ev_var rfl rfl) (evl_one (one hσ 1 (by omega))) (by simp [Model.method])) rfl rfl)

theorem case_at (hW : W.ok = true) {t d} (hd : W.data t = some d) {k : String} {vs : List (String × Val)} {F : String × List (String × Ty) → List S} {dl} :
    ∀ {cs : List (String × List (String × Ty))} {fs}, (∀ p ∈ cs, p ∈ d.ctors) → k ∈ d.ctors.map (·.1) → cs.lookup k = some fs →
      caseOf (.data (W.ctor d k) vs) (cs.map fun p => ([.id (W.ctor d p.1)], none, F p)) dl = some (F (k, fs)) := by
  intro cs
  induction cs with
  | nil => intro _ _ _ h; cases h
  | cons c cs ih =>
    intro fs hs hk h
    obtain ⟨c, gs⟩ := c
    rw [List.lookup_cons] at h
    simp only [List.map_cons, caseOf, isOf, List.filterMap_cons, labelOf, List.filterMap_nil, Option.bind_some, List.contains_cons, List.contains_nil, Bool.or_false]
    split at h
    · rename_i e; have e := eq_of_beq e; subst e; cases h; simp
    · rename_i e
      have hne : W.ctor d k ≠ W.ctor d c := fun e' => by
        have := ctor_inj hW hd hk (List.mem_map_of_mem (f := (·.1)) (hs _ (.head _))) e'
        subst this; simp at e
      rw [beq_eq_false_iff_ne.2 hne]; exact ih (fun p hp => hs p (.tail _ hp)) hk h

theorem leave_ret {f : Nat → Option Ctl} {v} (h : Gives f (Ctl.leave σ (.ret v))) : Gives f (.ret v) := h
/-- What a type's function is, by what is known of the type. -/
theorem body_at {t d} (hd : W.data t = some d) : checkBody W T t = match d.kind with
    | .list | .chars => none
    | .opt => match d.ctors with
      | [_, (_, [(_, a)])] => (ask T a (.un "*" vX)).map fun q => [.ret (orNil q)]
      | _ => none
    | .map => match d.ctors with
      | [_, (_, fs)] => some [.ret (orNil (ands (asks W T vX fs)))]
      | _ => none
    | _ => plainBody W T d := by
  unfold checkBody; split
  · cases hd
  · rw [hd]; rfl
theorem plain_body (hW : W.ok = true) {t d} (hd : W.data t = some d) (hp : plain d) (hs : d.shape ≠ .nul) : checkBody W T t = plainBody W T d := by
  have hc := not_chars hW hd hs
  rw [body_at hd]; split <;> first | rfl | (rename_i e; first | exact absurd e hc | exact absurd e hp.1 | exact absurd e hp.2.1 | exact absurd e hp.2.2)

/-- A value that holds one of Lean's passes. -/
theorem Checked.passes (H : Checked W T M) {t w v} (h : Same W t w v) : Pass T M t v := by
  have ap : ∀ v, Apart T [("v", v)] := fun v => apart_of H (by simp)
  have ap2 : ∀ v u, Apart T [("v", v), ("v", u)] := fun v u => apart_of H (by simp)
  have no : ∀ {t v} (d : Data), W.data t = some d → (d.kind = .list ∨ d.kind = .chars) → held v = some v → Pass T M t v := fun d hd hk hh => by
    refine pass_of H (by rintro rfl; cases hd) (by rintro rfl; cases hd) hh fun b hb => ?_
    unfold checkBody at hb
    split at hb
    · cases hd
    · rw [hd, Option.bind_some] at hb; rcases hk with hk | hk <;> rw [hk] at hb <;> cases hb
  have nils : ∀ {t} (d : Data), W.data t = some d → (d.kind = .opt ∨ d.kind = .map) → Pass T M t .nil := fun d hd hk => by
    refine pass_of H (by rintro rfl; cases hd) (by rintro rfl; cases hd) rfl fun b hb => ?_
    have go : ∀ q, Gives (stmts · M [("v", .nil)] [.ret (orNil q)]) (.ret (.bool true)) := fun q => ret_true (ev_or (t := true) (isNil rfl rfl (.inl rfl)) nofun fun _ => rfl)
    rw [body_at hd] at hb
    rcases hk with hk | hk <;> rw [hk] at hb <;> dsimp only at hb <;> split at hb
    · obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.1 hb; exact go q
    · cases hb
    · cases hb; exact go _
    · cases hb
  refine Same.rec (motive_1 := fun t w v _ => Pass T M t v) (motive_2 := fun ts ws vs _ => Parts T M ts vs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro n; exact pass_of H nofun nofun rfl fun b hb => by simp [checkBody, Tree.W.data] at hb
  · intro n; exact pass_of H nofun nofun rfl fun b hb => by simp [checkBody, Tree.W.data] at hb
  · intro s e q σ hq hσ he; cases hq
    exact ev_rt ⟨hσ.1 _ (by decide), H.builtin _ (by decide)⟩ (by decide) (evl_one he) (by simp [Model.rt])
  · intro n hn e q σ hq hσ he; cases hq
    exact ev_rt ⟨hσ.1 _ (by decide), H.builtin _ (by decide)⟩ (by decide) (evl_one he) (by simp [Model.rt, hn])
  · intro w n _; exact pass_of H nofun nofun rfl fun b hb => by simp [checkBody, Tree.W.data] at hb
  · intro b; refine pass_of H nofun nofun rfl fun b hb => ?_
    change checkBody W T (.data "Bool") = some b at hb
    cases hd : W.data (.data "Bool") with
    | none => simp [checkBody, hd] at hb
    | some d =>
      obtain ⟨hs, hp⟩ := (W.fine H.ok hd).bool rfl
      rw [plain_body H.ok hd hp (by rw [hs]; nofun)] at hb; unfold plainBody at hb; rw [hs] at hb; cases hb
  · intro k a r; exact pass_of H nofun nofun rfl fun b hb => by simp [checkBody, Tree.W.data] at hb
  · intro t js vs hs ih
    refine pass_of H nofun nofun rfl fun b hb => ?_
    simp only [checkBody] at hb
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hb
    refine array_passes H hq fun v hv => ?_
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hv
    have hl := (SameL.length hs).2
    have : k < js.length := by have := (List.getElem?_eq_some_iff.1 hk).1; omega
    exact ih k t v (by simp [this]) hk
  · intro t d hd hk; exact no d hd (.inr hk) rfl
  · intro t d n k j a cs hd hk _ _ _ _; exact no d hd (.inr hk) rfl
  · intro t d hd hk; exact no d hd (.inl hk) rfl
  · intro t d n k a h x j v hd hk _ _ _ _ _; exact no d hd (.inl hk) rfl
  · intro t d hd hk; exact nils d hd (.inl hk)
  · intro t d n k f u j v hd hk hc hs ih
    refine pass_of H (by rintro rfl; cases hd) (by rintro rfl; cases hd) rfl fun b hb => ?_
    rw [body_at hd, hk] at hb; dsimp only at hb; rw [hc] at hb; dsimp only at hb
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hb
    refine ret_true (ev_or (t := false) (isNil rfl rfl (.inr ⟨v, rfl⟩)) (fun _ => ih hq (ap _) (ev_un (by decide) (ev_var rfl rfl) rfl)) nofun)
  · intro t d hd hk; exact nils d hd (.inr hk)
  · intro t d n k fs js vs hd hk hc hs ih
    refine pass_of H (by rintro rfl; cases hd) (by rintro rfl; cases hd) rfl fun b hb => ?_
    rw [body_at hd, hk] at hb; dsimp only at hb; rw [hc] at hb; cases hb
    have F := W.fine H.ok hd
    exact ret_true (ev_or (t := false) (isNil rfl rfl (.inr ⟨_, rfl⟩)) (fun _ => ev_ands rfl
      (asks_pass (ap _) (ev_var rfl rfl) (fun _ => rfl) (F.names k fs (by rw [hc]; simp)).2.1 (by have := SameL.length hs; simp at this; omega) ih)) nofun)
  · intro t d k fs js vs hd hp hsh hc hs ih
    refine pass_of H (by rintro rfl; cases hd) (by rintro rfl; cases hd) rfl fun b hb => ?_
    obtain ⟨_, a, b', e⟩ := (W.fine H.ok hd).pair hp hsh
    rw [hc] at e; cases e
    rw [plain_body H.ok hd hp (by rw [hsh]; nofun)] at hb; unfold plainBody at hb; rw [hsh] at hb; dsimp only at hb; rw [hc] at hb; cases hb
    cases hs with | cons s1 hs =>
    cases hs with | cons s2 hs =>
    cases hs
    refine ret_true (ev_ands rfl fun x hx => ?_)
    simp only [List.mem_append, Option.mem_toList] at hx
    rcases hx with hx | hx
    · exact ih 0 _ _ rfl rfl hx (ap _) (ev_field (ev_var rfl rfl) (by simp [field]))
    · exact ih 1 _ _ rfl rfl hx (ap _) (ev_field (ev_var rfl rfl) (by simp [field, List.lookup]))
  · intro t d s hd hp hsh hm
    refine pass_of H (by rintro rfl; cases hd) (by rintro rfl; cases hd) rfl fun b hb => ?_
    rw [plain_body H.ok hd hp (by rw [hsh]; nofun)] at hb; unfold plainBody at hb; rw [hsh] at hb; dsimp only at hb
    split at hb <;> cases hb
    rename_i hv
    simp only [Names.has_eq, List.contains_eq_mem, Bool.not_eq_true, decide_eq_false_iff_not] at hv
    have each : ∀ k ∈ d.ctors.map (·.1), Evals M [("v", .data (W.ctor d s) [])] (.bin "==" vX (.id (W.ctor d k))) (.bool (decide (W.ctor d s = W.ctor d k))) := fun k hk => by
      have hne : W.ctor d k ≠ "v" := fun e => hv (e ▸ List.mem_map.2 (by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk; exact ⟨p, hp, rfl⟩))
      have own := (W.fine H.ok hd).own hp (.inl hsh) k hk
      refine ev_bin (by decide) (ev_var rfl rfl) (ev_name (v := .data (W.ctor d k) []) (by simp [List.lookup, beq_eq_false_iff_ne.2 hne]) ?_) (by simp [binop, like, plainEq])
      simp only [isOwn, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_cons, not_or] at own
      simp only [global, own.1.2.2.2.2.2.1, own.1.2.2.2.2.2.2.1, own.1.2.2.2.2.2.2.2.1, ite_false]
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hm
    refine ret_true (ev_ors (x := .bin "==" vX (.id (W.ctor d p.1))) (List.mem_map_of_mem hp') (by have := each _ hm; rwa [decide_eq_true rfl] at this) fun x hx => ?_)
    obtain ⟨p', hx', rfl⟩ := List.mem_map.1 hx
    exact ⟨_, each _ (List.mem_map_of_mem (f := (·.1)) hx')⟩
  · intro t d k fs js vs hd hp hsh hc hs ih
    refine pass_of H (by rintro rfl; cases hd) (by rintro rfl; cases hd) rfl fun b hb => ?_
    rw [plain_body H.ok hd hp (by rw [hsh]; nofun)] at hb; unfold plainBody at hb; rw [hsh] at hb; dsimp only at hb; rw [hc] at hb; cases hb
    have F := W.fine H.ok hd
    exact ret_true (ev_ands rfl (asks_pass (ap _) (ev_var rfl rfl) (fun _ => rfl) (F.names k fs (by rw [hc]; simp)).2.1 (by have := SameL.length hs; simp at this; omega) ih))
  · intro t d k fs js vs hd hp hsh hc hs ih
    refine pass_of H (by rintro rfl; cases hd) (by rintro rfl; cases hd) rfl fun b hb => ?_
    rw [plain_body H.ok hd hp (by rw [hsh]; nofun)] at hb; unfold plainBody at hb; rw [hsh] at hb; dsimp only at hb; cases hb
    have F := W.fine H.ok hd
    have hm := lookup_mem hc
    have hn := (F.names k fs hm).2.1
    have hl : fs.length = vs.length := by have := SameL.length hs; simp at this; omega
    refine gives_one (leave_ret (run_switch (ev_var rfl rfl) (case_at H.ok hd (fun _ h => h) (List.mem_map_of_mem (f := (·.1)) hm) hc) ?_))
    dsimp only
    split
    · exact ss_next (run_decl (v := .data (W.ctor d k) ((fs.map (W.field ·.1)).zip vs)) (ev_var rfl rfl) rfl (by decide)) (ret_true (ev_ands rfl (asks_pass (ap2 _ _) (ev_var rfl rfl) (fun _ => rfl) hn hl ih)))
    · exact ret_true (ev_ands rfl (asks_pass (ap _) (ev_var rfl rfl) (fun _ => rfl) hn hl ih))
  · intro k t v h; cases h
  · intro t ts j js v vs _ _ ih ih2 k u w hu hw
    cases k with
    | zero => cases hu; cases hw; exact ih
    | succ k => exact ih2 k u w hu hw
end Leanto.Backend.Go.Tree
