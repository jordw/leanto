import Leanto.Backend.Flow.BodyStmts
/-!
# Functions and loops do what the proved tree's do, in any language
-/
namespace Leanto.Backend.Body
open Flow.Body (Lang Env Ctl)
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend.Tree

variable {V β : Type} {L : Side V β} {c : Cx β} {ρ : JEnv} {σ : Env V} {t : Ty}

/-- Nothing is known but the variables, which all have their values. -/
structure Plain (c : Cx β) : Prop where
  unset : c.unset = []
  facts : c.facts = []
  nots : c.nots = []
theorem Plain.declare (h : Plain c) {x} : Plain (c.declare x t).1 := by
  obtain ⟨a, b, d⟩ := h; constructor <;> simp [Cx.declare, Cx.forget, a, b, d]
theorem Plain.past (h : Plain c) {s} : c.past s = c := by
  obtain ⟨a, b, d⟩ := h; cases c; simp_all [Cx.past]
/-- What a file is written with, before the first name of a function. -/
structure Base (L : Side V β) (c : Cx β) : Prop where
  w : L.Of c
  free : ∀ l x, c.free l x ∉ l ∧ (L.Keep l → ¬ L.R (c.free l x))
  keeps : L.Keep c.taken
  vars : c.vars = []
  plain : Plain c
theorem Base.state (h : Base L c) : State L c [] [] := by
  refine ⟨h.w, h.free, h.keeps, fun _ _ => rfl, ?_, ?_, .nil, nofun, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [h.vars, h.plain.facts, h.plain.nots]
inductive Sames (L : Side V β) : List Ty → List J → List V → Prop where
  | nil : Sames L [] [] []
  | cons {t ts w ws v vs} : L.Same t w v → Sames L ts ws vs → Sames L (t :: ts) (w :: ws) (v :: vs)

theorem params_ok : ∀ {xs : List String} {ts js vs c ρ σ}, State L c ρ σ → Plain c → (∀ x ∈ xs, x ∉ ρ.map (·.1) ∧ c.vars.lookup x = none) → xs.Nodup → Sames L ts js vs → xs.length = js.length →
    State L (params c (xs.zip ts)).1 (ρ ++ xs.zip js) (((params c (xs.zip ts)).2.zip vs).reverse ++ σ) ∧ Plain (params c (xs.zip ts)).1 ∧ (params c (xs.zip ts)).2.length = vs.length ∧
      (params c (xs.zip ts)).2.Nodup ∧ ∀ y ∈ (params c (xs.zip ts)).2, y ∉ c.taken ∧ ¬ L.R y
  | [], _, _, _, _, _, _, hs, hp, _, _, h, hl => by
    cases h with
    | nil => simpa [params] using ⟨hs, hp⟩
    | cons => simp at hl
  | x :: xs, _, _, _, c, ρ, σ, hs, hp, hx, hn, h, hl => by
    cases h with
    | nil => simp at hl
    | @cons t ts j js v vs h1 h2 =>
    obtain ⟨hx0, hv⟩ := hx x (.head _)
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    have hl' : ∀ z, z ≠ x → (ρ ++ [(x, j)]).lookup z = ρ.lookup z := fun z hz => by
      rw [lookup_append, look_cons_ne hz]; simp
    have hd := state_declare (t := t) (v := v) (ρ' := ρ ++ [(x, j)]) (U := (c.declare x t).1.unset) hs hv hl'
      (by rw [List.map_append]; exact List.nodup_append.2 ⟨hs.once, by simp, by rintro a ha b hb rfl; simp at hb; exact hx0 (hb ▸ ha)⟩)
      (fun z hz h => by simp [hp.unset] at h)
      (fun _ w hw => by rw [lookup_append, look_none hx0, look_cons_eq] at hw; cases hw; exact h1) (fun z hz h => by simp [hp.declare.unset] at h)
    have hx' : ∀ z ∈ xs, z ∉ (ρ ++ [(x, j)]).map (·.1) ∧ (c.declare x t).1.vars.lookup z = none := fun z hz => by
      have ne : z ≠ x := fun e => n1 (e ▸ hz)
      obtain ⟨b1, b2⟩ := hx z (.tail _ hz)
      refine ⟨by simp only [List.map_append, List.mem_append, not_or]; exact ⟨b1, by simp [ne]⟩, ?_⟩
      exact (look_cons_ne ne).trans b2
    obtain ⟨a1, a2, a3, a4, a5⟩ := params_ok hd hp.declare hx' n2 h2 (by simpa using hl)
    rw [List.append_assoc] at a1
    refine ⟨?_, a2, by simp only [List.zip_cons_cons, params, List.length_cons, a3], ?_, ?_⟩
    · simp only [List.zip_cons_cons, params, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact a1
    · exact List.nodup_cons.2 ⟨fun h => (a5 _ h).1 (.head _), a4⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨(hs.free _ _).1, hs.fresh (x := x) (t := t)⟩
      · exact ⟨fun h => (a5 y hy).1 (.tail _ h), (a5 y hy).2⟩

variable [Verification.Lang] [JHost] {K : Calls} {T : Ty} {go : Go L} {b : L.B} {w : J}

/-- `Go σ b P`: `b`, over and over from `σ`, returns what `P` says. -/
structure Loops (L : Side V β) (Go : Env V → L.B → (V → Prop) → Prop) : Prop where
  done : ∀ {σ b P}, L.Runs σ b (fun r => ∃ v, r = .ret v ∧ P v) → Go σ b P
  again : ∀ {σ b P}, L.Runs σ b (fun r => ∃ σ1, (r = .cont σ1 ∨ r = .val L.unit σ1) ∧ ∀ σ2, Flow.Body.Left σ σ1 σ2 → Go σ2 b P) → Go σ b P

omit [Verification.Lang] [JHost] in
theorem ghost_state (hs : State L c ρ σ) : Ghost L c ρ σ [] := ⟨hs, nofun⟩
theorem loop_ok {Go} (hL : Loops L Go) (hG : GoOk L K T go) (hp : Plain c) (free : ∀ b, L.Free [] b) {body} (h : go c .round body done = some b) {ρ} (hl : DLoop K ρ body w) :
    ∀ {σ}, State L c ρ σ → Go σ b (L.Same T w) := by
  induction hl with
  | @done _ body _ hd =>
    exact fun hs => hL.done (hG.does (S := sets body) (.start (ghost_state hs)) (fun _ => rfl) (fun _ h => h) done_normal h (free _) hd fun v hv => ⟨⟨v, rfl, hv⟩, nofun⟩)
  | @again ρ' body ρ1 w hd _ ih =>
    intro σ hs
    have next : ∀ σ1, Since L (sets body) c ρ' σ ρ1 σ1 → ∀ σ2, Flow.Body.Left σ σ1 σ2 → Go σ2 b (L.Same T w) := fun σ1 hS σ2 h2 => by
      have hP := ghost_past (s := .block body) (ghost_state hs) hS (fun x hx => by simpa only [sets1] using hx)
        (fun x y t w a _ d => hS.vals x y t w a (by rw [hp.unset]; rfl) d) h2
      rw [hp.past] at hP
      exact ih h hP.state
    exact hL.again (hG.does (S := sets body) (.start (ghost_state hs)) (fun _ => rfl) (fun _ h => h) done_normal h (free _) hd fun σ1 h => ⟨⟨σ1, .inl rfl, next σ1 h⟩, fun _ => ⟨σ1, .inr rfl, next σ1 h⟩⟩)

/-- **What `fnBody` writes gives what the function of the proved tree gives,** where its parameters have their values. -/
theorem fn_at {Go} (hL : Loops L Go) (hG : GoOk L K T go) (free : ∀ b, L.Free [] b) (hB : Base L c) {f : JFn} {ts ps} (h : fnBody go c f ts = some (ps, b)) (hn : f.params.Nodup)
    {ws vs} (hv : Sames L ts ws vs) (hr : DRuns K f ws w) : ps.length = vs.length ∧ ps.Nodup ∧ (∀ y ∈ ps, ¬ L.R y) ∧ ∀ σ : Env V, (∀ y, σ.lookup y = (ps.zip vs).reverse.lookup y) →
      if f.loop then Go σ b (L.Same T w) else L.Runs σ b fun r => ∃ v, (r = .ret v ∨ ∃ σ1, r = .val v σ1) ∧ L.Same T w v := by
  obtain ⟨hl, hr⟩ := hr
  simp only [fnBody, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨b, h, rfl, rfl⟩ := h
  obtain ⟨hs, hp, hlen, hnd, hR⟩ := params_ok hB.state hB.plain (fun x _ => ⟨nofun, by rw [hB.vars]; rfl⟩) hn hv hl
  simp only [List.nil_append, List.append_nil] at hs
  refine ⟨hlen, hnd, fun y hy => (hR y hy).2, fun σ hσ => ?_⟩
  replace hs := hs.congr hσ
  split at hr <;> rename_i hlp <;> simp only [hlp, ite_true, Bool.false_eq_true, ite_false] at h ⊢
  · exact loop_ok hL hG hp free h hr hs
  · exact hG.does (S := sets f.body) (.start (ghost_state hs)) (fun _ => rfl) (fun _ h => h) done_normal h (free _) hr fun v hv => ⟨⟨v, .inl rfl, hv⟩, fun _ σ1 => ⟨v, .inr ⟨σ1, rfl⟩, hv⟩⟩
theorem fn_ok {Go} (hL : Loops L Go) (hG : GoOk L K T go) (free : ∀ b, L.Free [] b) (hB : Base L c) {f : JFn} {ts ps} (h : fnBody go c f ts = some (ps, b)) (hn : f.params.Nodup)
    {ws vs} (hv : Sames L ts ws vs) (hr : DRuns K f ws w) : ps.length = vs.length ∧ ps.Nodup ∧ (∀ y ∈ ps, ¬ L.R y) ∧
      if f.loop then Go (ps.zip vs).reverse b (L.Same T w) else L.Runs (ps.zip vs).reverse b fun r => ∃ v, (r = .ret v ∨ ∃ σ1, r = .val v σ1) ∧ L.Same T w v :=
  let ⟨a, b, d, e⟩ := fn_at hL hG free hB h hn hv hr
  ⟨a, b, d, e _ fun _ => rfl⟩
end Leanto.Backend.Body
