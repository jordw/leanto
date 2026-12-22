import Leanto.Backend.Go.GoScope
import Leanto.Backend.Go.GoFuel
import Leanto.Backend.Branch
/-!
# Statements, one after another, and tests

`Right`: some Go does what statements of the proved tree do. `GoOk`: what is asked of the function that writes the statements in a
statement, and those after it; here it is taken for granted.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Leanto.Backend.TypeScript (leaves leavesS leavesC)
open Check.Read Model
attribute [local instance] goLang

/-- Go's statements. -/
abbrev Code := List S
variable [JHost] {W : W} {N : Names} {K : Calls} {M : Module} {c c' c1 : Cx} {ρ ρ' ρ1 : JEnv} {σ σ' σ1 : Model.Env} {T t : Ty} {w : J} {v : Val} {x y : String}
  {S S1 S2 : List String} {G G1 : String → Bool} {last : Bool} {b rest : List JS} {o o' : Verification.Out} {r r' : Ctl} {ss a : Code}

/-- How statements end in both; at the end of a loop's body, Go doesn't write `continue`. -/
inductive Ok (W : Tree.W) (T : Ty) (last : Bool) (c : Cx) (S : List String) (G : String → Bool) (ρ : JEnv) (σ : Model.Env) : Verification.Out → Ctl → Prop where
  | ret {w : J} {v : Val} : Same W T w v → Ok W T last c S G ρ σ (.ret w) (.ret v)
  | next {ρ' : JEnv} {σ' : Model.Env} : After W c S G ρ σ ρ' σ' → Ok W T last c S G ρ σ (.next ρ') (.next σ')
  | cont {ρ' : JEnv} {σ' : Model.Env} : After W c S (fun _ => false) ρ σ ρ' σ' → Ok W T last c S G ρ σ (.cont ρ') (.cont σ')
  | last {ρ' : JEnv} {σ' : Model.Env} : last = true → After W c S (fun _ => false) ρ σ ρ' σ' → Ok W T last c S G ρ σ (.cont ρ') (.next σ')
/-- `ss` does what `b` does, wherever what `c` says is so. -/
def Right (W : Tree.W) (N : Names) (K : Calls) (M : Module) (T : Ty) (c : Cx) (last : Bool) (b : List JS) (ρ : JEnv) (ss : Code) : Prop :=
  ∀ σ o, At W N c ρ σ → DSs K ρ b o → ∃ r, Gives (stmts · M σ ss) r ∧ Ok W T last c (sets b) (giving · b) ρ σ o r
def GoOk (W : Tree.W) (N : Names) (K : Calls) (M : Module) (T : Ty) (go : Go) : Prop :=
  ∀ c last b ss ρ, go c last b = some ss → Right W N K M T c last b ρ ss

section
omit [JHost]
theorem Ok.leave (h : Ok W T last c S G ρ σ o r) : Ok W T last c S G ρ σ o (Ctl.leave σ r) := by
  cases h with
  | ret h => exact .ret h
  | next h => exact .next h.popG
  | cont h => exact .cont h.popG
  | last e h => exact .last e h.popG
theorem Ok.imp (h : Ok W T last c S G ρ σ o r) (hS : ∀ x ∈ S, x ∈ S1) (hG : ∀ x, G1 x = true → G x = true) : Ok W T last c S1 G1 ρ σ o r := by
  cases h with
  | ret h => exact .ret h
  | next h => exact .next (h.imp hS hG)
  | cont h => exact .cont (h.imp hS fun _ h => h)
  | last e h => exact .last e (h.imp hS fun _ h => h)
/-- What came before is counted too. -/
theorem After.ok {G' : String → Bool} (h : After W c S1 G' ρ σ ρ1 σ1) (h' : Ok W T last c1 S2 G1 ρ1 σ1 o r) (hu : Under c c1 ρ S G G1) (hu' : Under c c1 ρ S (fun _ => false) fun _ => false)
    (h1 : ∀ x ∈ ρ.map (·.1), x ∈ S1 → x ∈ S) (h2 : ∀ x ∈ ρ.map (·.1), x ∈ S2 → x ∈ S) : Ok W T last c S G ρ σ o r := by
  cases h' with
  | ret h => exact .ret h
  | next h' => exact .next (h.trans h' hu h1 h2)
  | cont h' => exact .cont (h.trans h' hu' h1 h2)
  | last e h' => exact .last e (h.trans h' hu' h1 h2)

/-! ## Running -/

theorem gives_nil : Gives (stmts · M σ []) (.next σ) := (Gives.const rfl).succ fun _ => by rw [stmts]
theorem gives_app {b : Code} (h : Gives (stmts · M σ a) (.next σ1)) (h' : Gives (stmts · M σ1 b) r) : Gives (stmts · M σ (a ++ b)) r := by
  obtain ⟨n, h⟩ := h
  replace h := h n (Nat.le_refl _)
  induction a generalizing σ n with
  | nil =>
    cases n with
    | zero => simp [stmts] at h
    | succ n => simp only [stmts, Option.some.injEq, Ctl.next.injEq] at h; subst h; exact h'
  | cons s a ih =>
    cases n with
    | zero => simp [stmts] at h
    | succ n =>
      simp only [stmts] at h
      cases hs : stmt n M σ s with
      | none => rw [hs] at h; cases h
      | some r0 =>
        rw [hs] at h
        cases r0 with
        | ret => cases h
        | cont => cases h
        | next σ2 => exact stmts_cons (once_gives (fun n => (up n).st _ _) hs) (ih _ h)
/-- What doesn't come to its end does the same with more after it. -/
theorem gives_stop {b : Code} (hr : ∀ σ1, r ≠ .next σ1) (h : Gives (stmts · M σ a) r) : Gives (stmts · M σ (a ++ b)) r := by
  obtain ⟨n, h⟩ := h
  replace h := h n (Nat.le_refl _)
  refine once_gives (n := n) (fun n => (up n).sts _ _) ?_
  induction a generalizing σ n with
  | nil =>
    cases n with
    | zero => simp [stmts] at h
    | succ n => simp only [stmts, Option.some.injEq] at h; exact absurd h.symm (hr _)
  | cons s a ih =>
    cases n with
    | zero => simp [stmts] at h
    | succ n =>
      simp only [stmts, List.cons_append] at h ⊢
      cases hs : stmt n M σ s with
      | none => rw [hs] at h; cases h
      | some r0 =>
        rw [hs] at h
        cases r0 with
        | ret => exact h
        | cont => exact h
        | next σ2 => exact ih _ h
theorem gives_one {s : Check.Read.S} (h : Gives (stmt · M σ s) r) : Gives (stmts · M σ [s]) r := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 2, fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h := h (m + 1) (by omega); dsimp only at h ⊢; rw [stmts, h]; cases r <;> simp [stmts]
end

/-! ## What is after a statement -/

section
omit [JHost]
theorem past_has {s : JS} (h : c.has x = true) : (c.past s).has x = true := by
  unfold Cx.has at h ⊢
  cases hx : (c.vars.lookup x).isSome with
  | true => rw [show (c.past s).vars = c.vars from rfl, hx]; rfl
  | false =>
    rw [hx, Bool.false_or] at h
    rw [show (c.past s).unset.contains x = true from List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.contains_iff_mem.1 h, by simp [hx]⟩), Bool.or_true]
theorem past_other {s : JS} {k : List String} (h : (!(sets1 s).any fun x => k.getLast? == some x) = true) {x} (hx : k.getLast? = some x) : x ∉ sets1 s := by
  intro hm
  simp only [Bool.not_eq_true', List.any_eq_false] at h
  exact h x hm (by simp [hx])
theorem past_unset {s : JS} (hx : (c.vars.lookup x).isSome) (h : c.unset.contains x = false ∨ giving1 x s = true) : (c.past s).unset.contains x = false := by
  cases hc : (c.past s).unset.contains x with
  | false => rfl
  | true =>
    have := List.mem_filter.1 (List.contains_iff_mem.1 hc)
    rcases h with h | h
    · rw [List.contains_iff_mem.2 this.1] at h; cases h
    · simp [h, hx] at this
end
theorem past_less {s : JS} {b : List JS} (hb : DSel K ρ s b) : Less c (c.past s) (sets b) (giving · b) where
  w := rfl
  free := rfl
  vars := rfl
  taken := rfl
  has := fun _ => past_has
  unset := fun x hx h => by
    cases hc : c.unset.contains x with
    | false => exact .inl rfl
    | true =>
      refine .inr (dsel_giving hb ?_)
      cases hg : giving1 x s with
      | true => rfl
      | false => rw [show (c.past s).unset.contains x = true from List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.contains_iff_mem.1 hc, by simp [hg]⟩)] at h; cases h
  facts := fun f hf => ⟨(List.mem_filter.1 hf).1, fun x hx hm => past_other (List.mem_filter.1 hf).2 hx (dsel_sets hb x hm)⟩
  nots := fun f hf => ⟨(List.mem_filter.1 hf).1, fun x hx hm => past_other (List.mem_filter.1 hf).2 hx (dsel_sets hb x hm)⟩
omit [JHost] in
theorem past_under {s : JS} : Under c (c.past s) ρ (sets (s :: rest)) (giving · (s :: rest)) (giving · rest) where
  vars := fun _ _ h => h
  facts := fun p t k y hm ⟨x, _, hp, hs⟩ => List.mem_filter.2 ⟨hm, by
    simp only [Bool.not_eq_true', List.any_eq_false]
    intro z hz h; simp [hp] at h; subst h; exact hs (by simp only [sets, List.mem_append]; exact .inl hz)⟩
  unset := fun x hx h => by
    rcases h with h | h
    · exact .inl (past_unset hx (.inl h))
    · rcases giving_tail h with ⟨_, h⟩ | h
      · exact .inl (past_unset hx (.inr h))
      · exact .inr h
omit [JHost] in
theorem past_under' {s : JS} : Under c (c.past s) ρ (sets (s :: rest)) (fun _ => false) fun _ => false :=
  { past_under with unset := fun x hx h => .inl (past_unset hx (.inl (h.elim id nofun))) }
def isSub : JS → Prop | .block _ | .ifS .. | .switch .. => True | _ => False
/-- How `s` and `rest` end, where the statements that `s` chooses end so. -/
inductive Joins (K : Calls) (ρ : JEnv) (rest : List JS) : Verification.Out → Verification.Out → Prop where
  | ret {w : J} : Joins K ρ rest (.ret w) (.ret w)
  | cont {ρ' : JEnv} : Joins K ρ rest (.cont ρ') (.cont (Verification.pop ρ ρ'))
  | next {ρ' : JEnv} {o} : DSs K (Verification.pop ρ ρ') rest o → Joins K ρ rest (.next ρ') o
theorem sub_inv {s : JS} (hs : isSub s) (hd : DSs K ρ (s :: rest) o) : ∃ b o1, DSel K ρ s b ∧ DSs K ρ b o1 ∧ Joins K ρ rest o1 o := by
  cases hd with
  | subRet hb h => exact ⟨_, _, hb, h, .ret⟩
  | subCont hb h => exact ⟨_, _, hb, h, .cont⟩
  | subNext hb h h' => exact ⟨_, _, hb, h, .next h'⟩
  | _ => exact hs.elim
/-- `s`, in a scope of its own in the proved tree, and `rest`. -/
theorem sub_ok {s : JS} {b0 : List JS} {o1} {more : Code} (hs : At W N c ρ σ) (hb : DSel K ρ s b0) (hj : Joins K ρ rest o1 o)
    (hf : ∃ r, Gives (stmts · M σ a) r ∧ Ok W T false c (sets b0) (giving · b0) ρ σ o1 r)
    (hm : ∀ ρ', o1 = .next ρ' → (Verification.pop ρ ρ').map (·.1) = ρ.map (·.1) → Right W N K M T (c.past s) last rest (Verification.pop ρ ρ') more) :
    ∃ r, Gives (stmts · M σ (a ++ more)) r ∧ Ok W T last c (sets (s :: rest)) (giving · (s :: rest)) ρ σ o r := by
  have sub : ∀ x ∈ sets b0, x ∈ sets (s :: rest) := fun x hx => by
    simp only [sets, List.mem_append]; exact .inl (dsel_sets hb x hx)
  obtain ⟨r, h1, h2⟩ := hf
  cases hj with
  | ret => cases h2 with | ret h2 => exact ⟨_, gives_stop (by intro _ e; cases e) h1, .ret h2⟩
  | cont =>
    cases h2 with
    | cont h2 => exact ⟨_, gives_stop (by intro _ e; cases e) h1, .cont (h2.popJ.imp sub fun _ h => h)⟩
    | last e => cases e
  | next h' =>
    cases h2 with | next h2 =>
    have h3 := h2.popJ
    obtain ⟨r, h4, h5⟩ := hm _ rfl (jpop h2.ext h2.once).1 _ _ (h3.at hs (jpop h2.ext h2.once).1 (past_less hb)) h'
    refine ⟨r, gives_app h1 h4, h3.ok h5 past_under past_under' (fun x _ => sub x) fun x _ hx => ?_⟩
    simp only [sets, List.mem_append]; exact .inr hx
theorem right_nil : Right W N K M T c last [] ρ [] := fun _ _ hs hd => by
  cases hd; exact ⟨_, gives_nil, .next (.refl hs fun _ h => by simp [giving] at h)⟩
theorem sequence_ok {s : JS} {b0 : List JS} {o1} {more : Code} (hs : At W N c ρ σ) (hb : DSel K ρ s b0) (hj : Joins K ρ rest o1 o)
    (hf : ∃ r, Gives (stmts · M σ a) r ∧ Ok W T false c (sets b0) (giving · b0) ρ σ o1 r)
    (hm : ∀ ρ', o1 = .next ρ' → (Verification.pop ρ ρ').map (·.1) = ρ.map (·.1) → Right W N K M T (c.past s) last rest (Verification.pop ρ ρ') more) :
    ∃ r, Gives (stmts · M σ (sequence a more)) r ∧ Ok W T last c (sets (s :: rest)) (giving · (s :: rest)) ρ σ o r := by
  unfold sequence; split
  · obtain ⟨r, h1, h2⟩ := hf
    exact sub_ok (a := [.block a]) hs hb hj ⟨_, gives_one ((Gives.map h1).succ fun _ => by rw [stmt]), h2.leave⟩ hm
  · exact sub_ok hs hb hj hf hm

/-! ## A name more, or one fewer -/

omit [JHost] in
theorem After.new {new : Model.Env} (hs : At W N c ρ σ) (hn : ∀ y ∈ new.map (·.1), y ∉ c.taken) : After W c [] (fun _ => false) ρ σ ρ (new ++ σ) := by
  have old : ∀ y ∈ c.taken, (new ++ σ).lookup y = σ.lookup y := fun y hy => look_app fun h => hn y h hy
  refine ⟨⟨[], rfl⟩, hs.state.once, fun _ _ _ => rfl, ⟨new.map (·.1), by rw [List.map_append], fun y hy => ⟨fun h => hn y hy ?_, fun h => hn y hy (hs.state.reserved y h)⟩⟩, ?_, ?_, ?_⟩
  · rcases h with ⟨x, t, h⟩ | ⟨p, t, k, h, _⟩
    · exact (hs.state.used _ _ _ h).1
    · exact (hs.state.still _ _ _ _ h).1
  · intro p t k y hm _; exact old y (hs.state.still _ _ _ _ hm).1
  · intro x y t h; rw [old y (hs.state.used _ _ _ h).1]; exact hs.bound x y t h
  · intro x y t w a b d; rw [old y (hs.state.used _ _ _ a).1]; exact hs.state.vars x y t w a (b.elim id nofun) d
omit [JHost] in
theorem At.more (hs : At W N c ρ σ) (h : More c.taken σ σ') : At W N c ρ σ' := by
  refine ⟨hs.state.more h, hs.fit, fun x y t hx => ?_⟩
  rw [h.lookup (hs.state.used _ _ _ hx).1]; exact hs.bound x y t hx
omit [JHost] in
theorem Under.same (hv : c1.vars = c.vars) (hu : c1.unset = c.unset) (hf : ∀ f ∈ c.facts, f ∈ c1.facts) : Under c c1 ρ S G G :=
  ⟨fun x p h => by rw [hv]; exact h, fun p t k y h _ => hf _ h, fun x _ h => by rw [hu]; exact h⟩
omit [JHost] in
/-- Names were added first. -/
theorem Ok.new {new : Model.Env} (hs : At W N c ρ σ) (hn : ∀ y ∈ new.map (·.1), y ∉ c.taken) (h : Ok W T last c1 S G ρ (new ++ σ) o r)
    (hv : c1.vars = c.vars) (hu : c1.unset = c.unset) (hf : ∀ f ∈ c.facts, f ∈ c1.facts) : Ok W T last c S G ρ σ o r :=
  (After.new hs hn).ok h (.same hv hu hf) (.same hv hu hf) (fun _ _ => nofun) fun _ _ h => h

omit [JHost] in
theorem Skip.names {m} (h : Skip y m σ σ') : ∃ A B : List String, σ.map (·.1) = A ++ y :: B ∧ σ'.map (·.1) = A ++ B ∧ B.length = m := by
  induction h with
  | here h => exact ⟨[], _, rfl, rfl, by simpa using h⟩
  | @cons p _ _ _ ih => obtain ⟨A, B, a, b, d⟩ := ih; exact ⟨p.1 :: A, B, by simp [a], by simp [b], d⟩
omit [JHost] in
theorem After.skip (h : After W c S G ρ σ ρ' σ1) (hk : Skip y σ.length σ1 σ') : After W c S G ρ σ ρ' σ' := by
  obtain ⟨E, e, hE⟩ := h.ext'
  obtain ⟨A, B, a, b, l⟩ := hk.names
  have e' : A ++ [y] = E ∧ B = σ.map (·.1) := by
    refine List.append_inj' ?_ (by simp [l]); rw [← e, a]; simp
  obtain ⟨rfl, rfl⟩ := e'
  have hy := hE y (by simp)
  have old : ∀ z, Held c S ρ z → σ'.lookup z = σ1.lookup z := fun z hz => (hk.lookup fun e => hy.1 (e ▸ hz)).symm
  exact { h with
    ext' := ⟨A, b, fun z hz => hE z (List.mem_append_left _ hz)⟩
    still := fun p t k y hm hx => by rw [old y (.inr ⟨p, t, k, hm, hx⟩)]; exact h.still p t k y hm hx
    bound := fun x y t hx => by rw [old y (.inl ⟨x, t, hx⟩)]; exact h.bound x y t hx
    vals := fun x y t w a b d => by rw [old y (.inl ⟨x, t, a⟩)]; exact h.vals x y t w a b d }
omit [JHost] in
/-- What doesn't use a new name does the same without it. -/
theorem unused_ok (hu : usesS y ss = false) (hp : putsS y ss = false) (h : Gives (stmts · M ((y, v) :: σ) ss) r) (hr : Ok W T last c S G ρ σ o r) :
    ∃ r', Gives (stmts · M σ ss) r' ∧ Ok W T last c S G ρ σ o r' := by
  obtain ⟨n, h⟩ := h
  have e := h n (Nat.le_refl _)
  have := (without (y := y) (m := σ.length) (M := M) n).sts (.here (v := v) rfl) hu hp
  dsimp only at e; rw [e] at this
  generalize e' : stmts n M σ ss = b at this
  have up' : ∀ r', b = some r' → Gives (stmts · M σ ss) r' := fun r' e1 => once_gives (fun n => (up n).sts _ _) (e'.trans e1)
  cases this with
  | ret => exact ⟨_, up' _ rfl, hr⟩
  | next hk => refine ⟨_, up' _ rfl, ?_⟩; cases hr with
    | next h => exact .next (h.skip hk)
    | last e h => exact .last e (h.skip hk)
  | cont hk => refine ⟨_, up' _ rfl, ?_⟩; cases hr with | cont h => exact .cont (h.skip hk)

end Leanto.Backend.Go.Tree
