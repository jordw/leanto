import Leanto.Backend.Rust.BodySide
import Leanto.Backend.Rust.RustSwitchProof
import Leanto.Backend.Flow.BodyBranch
/-!
# `if` in Rust: a test that can name the fields of what it tells of
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Read (RE St B Pat blockLike)
open Model
attribute [local instance] rustLang

/-- `body`, where `q` came out as `v`. -/
def settled (r : Rec) (c : Cx) (v : Bool) (q : JE) (body : Cx → Option B) : Option B := settle (on r) c (c.learn v q) [] (told c v q) body

/-- `body`, where each of the tests `qs` came out as said. -/
def assumed (r : Rec) (c : Cx) (qs : List (Bool × JE)) (body : Cx → Option B) : Option B :=
  settle (on r) c (learnAll c qs) [] (qs.flatMap fun (v, q) => told c v q) body
/-- The arm for `n`, where `b` is to be done. -/
def caseArm (c : Cx) (data : Data) (value : Option JE) (n : String) (b : Cx → Option B) : Option Arm :=
  match value with
  | some e => do let (b, p, names) ← naming c e n b; some (n, [p], b, names)
  | none => do some (n, [Pat.path (c.ctor data n)], ← b c, false)
/-- The last arm, for the constructors `others`. -/
def caseLast (c : Cx) (data : Data) (value : Option JE) (other : B) (b : String → Cx → Option B) (others : List String) : Option (List (List Pat × B × Bool)) :=
  match others, value with
  | [], _ => some []
  | [n], some _ => do let (_, p, b, _) ← caseArm c data value n (b n); some [(p, b, true)]
  | [n], none => some [([Pat.path (c.ctor data n)], other, false)]
  | _, _ => some [([Pat.wild], other, false)]
/-- `match key`, and then `more`. -/
def casesOf (r : Rec) (c : Cx) (la : Body.Tail) (key : JE) (cs : List (String × (Cx → Option B))) (d : Cx → Option B) (more : B) : Option B := do
  let other ← assumed r c (cs.map fun p => (false, .eqs key p.1)) d
  let (e, value) := keyOf key
  let data ← (ty c e).bind c.data
  if cs.any fun p => !(data.ctors.map (·.1)).contains p.1 then none else
  let all ← cs.mapM fun p => caseArm c data value p.1 p.2
  let x ← on r c e
  let arms := all.filter fun (_, _, b, names) => names || !Model.agreesB b other
  if arms.isEmpty then some (andThen other more) else
  let final ← caseLast c data value other (fun n => (cs.lookup n).getD d) ((data.ctors.map (·.1)).filter fun n => !arms.any (·.1 == n))
  some (matchOf la x (merge (arms.map (·.2)) ++ final) more)
/-- `if q yes else no`, and then `bm`. -/
def branchOf (r : Rec) (c : Cx) (q : JE) (yes no : Cx → Option B) (bm : B) : Option B := match c.test (norm c q) with
    | some (e, n, true) => do
      let x ← on r c e
      let (a, p, names) ← naming c e n yes
      some (after (← testOf names p x (r c boolTy q) a (orElse (← settled r c false q no))) bm)
    | some (e, n, false) => do
      let x ← on r c e
      let a ← settled r c true q yes
      let (b, p, names) ← naming c e n no
      some (after (← testOf names p x (r c boolTy (.not q)) b (orElse a)) bm)
    | none => do some (after (.run (.ifE (← r c boolTy q) (← settled r c true q yes) (orElse (← settled r c false q no)))) bm)
/-- `if q yes`, which leaves, and otherwise `no`. -/
def guardOf (r : Rec) (c : Cx) (q : JE) (yes no : Cx → Option B) : Option B := match c.test (norm c q) with
    | some (e, n, true) => do
      let x ← on r c e
      let (a, p, names) ← naming c e n yes
      some (after (← testOf names p x (r c boolTy q) a none) (← settled r c false q no))
    | some (e, n, false) => do
      let x ← on r c e
      let a ← settled r c true q yes
      let (b, p, names) ← naming c e n no
      let test ← r c boolTy q
      some (after (if names then .letElse p x a else .run (.ifE test a none)) b)
    | none => do some (after (.run (.ifE (← r c boolTy q) (← settled r c true q yes) none)) (← settled r c false q no))
def splits : Body.Splits (List (String × String)) code := ⟨branchOf, guardOf, casesOf⟩

variable [JHost] {W : W} {K : Calls} {M : Module} {cx c c1 : Cx} {ρ : JEnv} {σ σ1 γ γ1 : Model.Env}
omit [JHost] in
theorem ghost_in (hW : W.ok = true ∧ cx.w = W) (h : Body.Ghost (bodySide W M cx) c ρ σ γ) : Ghost W c ρ σ γ := ⟨body_state hW h.state, h.clear⟩
omit [JHost] in
theorem state_out (hW : W.ok = true ∧ cx.w = W) (s : State W c ρ σ) : Body.State (bodySide W M cx) c ρ σ :=
  have hd : ∀ t, cx.data t = W.data t := fun t => by rw [← hW.2]; cases t <;> rfl
  { s with
    w := s.w
    free := fun l x => ⟨s.free l x, fun k h => s.free l x (k _ h)⟩
    keeps := fun y hy => (s.reserved y hy).1
    reserved := fun y hy => (s.reserved y hy).2
    facts := fun p t k ns a w v d b e => s.facts p t k ns a w v d b ((hd t).symm.trans e)
    named := fun p t k ns a w d b e => s.named p t k ns a w d b ((hd t).symm.trans e)
    still := fun p t k ns a y hy => by obtain ⟨⟨f, y⟩, hm, rfl⟩ := List.mem_map.1 hy; exact s.still p t k ns a f y hm
    nots := fun p t k a w v d b e => s.nots p t k a w v d b ((hd t).symm.trans e) }
omit [JHost] in
theorem at_out (hW : W.ok = true ∧ cx.w = W) (h : At W [] c ρ σ c1 ρ σ1 γ1) : Body.At (bodySide W M cx) [] c ρ σ c1 ρ σ1 γ1 := by
  exact ⟨⟨state_out hW h.state, h.ghost.clear⟩,
    ⟨h.since.ext, h.since.once, h.since.same, h.since.ext', h.since.same', h.since.vals,
      fun y hy => by have := (h.state.reserved y hy).2; rw [lookup_append, Option.or_eq_none_iff] at this; exact this.2⟩, ⟨h.under.vars, h.under.taken, h.under.unset, h.under.fresh⟩, h.used⟩
omit [JHost] in
theorem settled_normal {r : Rec} {v q body b} (hb : ∀ c b, body c = some b → Normal b) (h : settled r c v q body = some b) : Normal b := settle_normal hb h
theorem settled_ok (hW : W.ok = true ∧ cx.w = W) {r : Rec} (hr : Good W K M r) (hg : Ghost W c ρ σ γ) {v q} (hq : DEv K ρ q (.bool v)) {body b} (hb : ∀ c b, body c = some b → Normal b)
    {P} (hD : Body.Does (bodySide W M cx) c ρ σ body P) (h : settled r c v q body = some b) (hf : Free (Model.names γ) (usesB · b)) : (bodySide W M cx).Runs σ b P := by
  have hA := (At.start (S := []) hg).learn hq
  refine settle_ok hr hb (c2 := c.learn v q) hg.state.data (fun c1 b1 σ1 γ1 h1 hA1 hf1 _ hv _ => hD c1 b1 σ1 γ1 h1 (at_out hW hA1) (hv.trans learn_rest.1) hf1)
    hA .refl rfl rfl (told_ok hg.state hq) h hf
omit [JHost] in
/-- What comes after a branch, as it is told and as Rust's model has it. -/
theorem after_go {bm : B} {Q : Flow.Body.Ctl Val → Prop} {r : Ctl} (h : Body.After σ (Flow.Body.Then (bm = .mk [] none) Val.unit (fun σ => (bodySide W M cx).Runs σ bm Q) Q) (asTold r)) :
    Go' M bm (fun r => Q (asTold r)) (r.leave σ) := by
  cases r with
  | ret => exact h
  | cont => exact h _ (.inr rfl)
  | val v σ1 =>
    have h : Flow.Body.Then _ _ _ _ (.val v (Model.pop σ σ1)) := h _ (.inr rfl)
    rcases h with ⟨e, hq⟩ | ⟨e | e, hq⟩
    · subst e; exact hq
    · subst e; exact go_unit hq
    · unfold Go'; simp only [Ctl.leave]; rw [ite_eq_right fun e' => e (empty_eq e')]; exact hq
/-- A branch that gets names: `naming_ok`, for what is asked of it. -/
theorem branch_names (hW : W.ok = true ∧ cx.w = W) (hg : Ghost W c ρ σ γ) {e n body b p nm w t v} (h : naming c e n body = some (b, p, nm)) (he : DEv K ρ e w) (ht : ty c e = some t)
    {d : Data} (hd : W.data t = some d) (hw : Same W t w v) (tg : tagged d) {P} (hD : Body.Does (bodySide W M cx) c ρ σ body P) (hi : Is d n w) (hf : Free (Model.names γ) (usesB · b)) :
    ∃ new, Pat.run v p = some (some new) ∧ (nm = false → new = []) ∧ (bodySide W M cx).Runs (new ++ σ) b P := by
  obtain ⟨new, γ', c1, p1, p2, p3, p4, p5, _, p7, _⟩ := (naming_ok (.start (S := []) hg) h he ht hd hw tg).2 hi
  exact ⟨new, p1, p2, hD _ _ _ _ p3 (at_out hW p4) p7 (p5 hf)⟩

omit [JHost] in
theorem branch_normal {r c q yes no} {bm b : B} (h : branchOf r c q yes no bm = some b) (hb : Normal bm) : Normal b := by
    simp only [branchOf] at h; split at h <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    · obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact normal_after hb
    · obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact normal_after hb
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact normal_after hb
omit [JHost] in
theorem branch_free {r c q yes no} {bm b : B} {D} (h : branchOf r c q yes no bm = some b) (hf : Free D (usesB · b)) : Free D (usesB · bm) := by
    simp only [branchOf] at h; split at h <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    · obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact (free_after.1 hf).2
    · obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact (free_after.1 hf).2
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact (free_after.1 hf).2
omit [JHost] in
theorem guard_normal {r c q yes no} {b : B} (h : guardOf r c q yes no = some b) (hb : ∀ c b, no c = some b → Normal b) : Normal b := by
    simp only [guardOf] at h; split at h <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    · obtain ⟨_, _, _, _, _, _, _, h, rfl⟩ := h; exact normal_after (settled_normal hb h)
    · obtain ⟨_, _, _, _, _, h, _, _, rfl⟩ := h; exact normal_after (naming_normal hb h)
    · obtain ⟨_, _, _, _, _, h, rfl⟩ := h; exact normal_after (settled_normal hb h)
variable {Q : Flow.Body.Ctl Val → Prop} {tt : Bool}
theorem branch_ok (hW : W.ok = true ∧ cx.w = W) {r c q yes no} {bm b : B} (hr : Good W K M r) (h : branchOf r c q yes no bm = some b) (hb : Normal bm) (ny : ∀ c b, yes c = some b → Normal b)
    (nn : ∀ c b, no c = some b → Normal b) (hg : Ghost W c ρ σ γ) (hf : Free (Model.names γ) (usesB · b)) (hq : DEv K ρ q (.bool tt))
    (hD : Body.Does (bodySide W M cx) c ρ σ (if tt then yes else no) (Body.After σ (Flow.Body.Then (bm = .mk [] none) Val.unit (fun σ => (bodySide W M cx).Runs σ bm Q) Q))) : (bodySide W M cx).Runs σ b Q := by
    have hA := At.start (S := []) hg
    simp only [branchOf] at h; split at h <;> rename_i ht <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    · rename_i e n
      obtain ⟨x, hx, ⟨a, p, nm⟩, ha, a', ha', s, hs, rfl⟩ := h
      obtain ⟨f1, f2⟩ := free_after.1 hf
      obtain ⟨w, v, t, hw, hty, sv, hv, hd⟩ := tested hr hA hq ht hx
      obtain ⟨d, hdt⟩ := name_data hg.state ha hty
      obtain ⟨tg, hi⟩ := hd d hdt
      obtain ⟨s, rfl, hl⟩ := test_like hs
      refine after_run hb hl (testOf_ok hs (D := Model.names γ) (by simpa only [uses1] using f1) hv (fun _ hq' hf => bool_ev hW.1 hg hr hq' hf hq)
        (fun hu => (naming_ok hA ha hw hty hdt sv tg).1 fun h => by rw [hi.1 h] at hu; cases hu) (fun hu fa => ?_) fun hu fb => else_runs ?_) <;> subst hu
      · obtain ⟨new, p1, p2, p3⟩ := branch_names hW hg ha hw hty hdt sv tg hD (hi.2 rfl) fa
        exact ⟨new, p1, p2, p3.imp fun r h => after_go h⟩
      · exact (settled_ok hW hr hg hq nn hD ha' (by simpa only [uses_else] using fb)).imp fun r h => after_go h
    · rename_i e n
      obtain ⟨x, hx, a, ha, ⟨a', p, nm⟩, ha', s, hs, rfl⟩ := h
      obtain ⟨f1, f2⟩ := free_after.1 hf
      obtain ⟨w, v, t, hw, hty, sv, hv, hd⟩ := tested hr hA hq ht hx
      obtain ⟨d, hdt⟩ := name_data hg.state ha' hty
      obtain ⟨tg, hi⟩ := hd d hdt
      obtain ⟨s, rfl, hl⟩ := test_like hs
      refine after_run hb hl (testOf_ok (u := !tt) hs (D := Model.names γ) (by simpa only [uses1] using f1) hv (fun _ hq' hf => bool_ev hW.1 hg hr hq' hf (.not hq))
        (fun hu => (naming_ok hA ha' hw hty hdt sv tg).1 fun h => by rw [hi.1 h] at hu; cases hu) (fun hu fa => ?_) fun hu fb => else_runs ?_)
      · obtain rfl : tt = false := by simpa using hu
        obtain ⟨new, p1, p2, p3⟩ := branch_names hW hg ha' hw hty hdt sv tg hD (hi.2 rfl) fa
        exact ⟨new, p1, p2, p3.imp fun r h => after_go h⟩
      · obtain rfl : tt = true := by simpa using hu
        exact (settled_ok hW hr hg hq ny hD ha (by simpa only [uses_else] using fb)).imp fun r h => after_go h
    · obtain ⟨x, hx, a, ha, a', ha', rfl⟩ := h
      obtain ⟨f1, f2⟩ := free_after.1 hf
      simp only [uses1, uses, uses_else] at f1
      obtain ⟨f1, f4⟩ := Free.or.1 f1; obtain ⟨f1, f3⟩ := Free.or.1 f1
      refine after_run hb rfl (if_runs (bool_ev hW.1 hg hr hx f1 hq) (fun hu => ?_) fun hu => else_runs ?_) <;> subst hu
      · exact (settled_ok hW hr hg hq ny hD ha f3).imp fun r h => after_go h
      · exact (settled_ok hW hr hg hq nn hD ha' f4).imp fun r h => after_go h
theorem guard_ok (hW : W.ok = true ∧ cx.w = W) {r c q yes no} {b : B} (hr : Good W K M r) (h : guardOf r c q yes no = some b) (ny : ∀ c b, yes c = some b → Normal b)
    (nn : ∀ c b, no c = some b → Normal b) (hg : Ghost W c ρ σ γ) (hf : Free (Model.names γ) (usesB · b)) (hq : DEv K ρ q (.bool tt))
    (h1 : tt = true → Body.Does (bodySide W M cx) c ρ σ yes fun r => (∀ v σ1, r ≠ .val v σ1) ∧ Body.After σ Q r) (h2 : tt = false → Body.Does (bodySide W M cx) c ρ σ no Q) :
    (bodySide W M cx).Runs σ b Q := by
    have hA := At.start (S := []) hg
    have gone : ∀ {r : Ctl}, ((∀ v σ1, asTold r ≠ .val v σ1) ∧ Body.After σ Q (asTold r)) → (∀ v σ1, r ≠ .val v σ1) ∧ Q (asTold (r.leave σ)) := fun {r} h => by
      cases r with
      | ret => exact ⟨nofun, h.2⟩
      | cont => exact ⟨nofun, h.2 _ (.inr rfl)⟩
      | val v σ1 => exact absurd rfl (h.1 v σ1)
    have go : ∀ {bm} {r : Ctl}, (∀ v σ1, r ≠ .val v σ1) ∧ Q (asTold (r.leave σ)) → Go' M bm (fun r => Q (asTold r)) (r.leave σ) := fun {bm r} h => by
      cases r with
      | ret | cont => exact h.2
      | val v σ1 => exact absurd rfl (h.1 v σ1)
    simp only [guardOf] at h; split at h <;> rename_i ht <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    · rename_i e n
      obtain ⟨x, hx, ⟨a, p, nm⟩, ha, s, hs, a', ha', rfl⟩ := h
      obtain ⟨f1, f2⟩ := free_after.1 hf
      obtain ⟨w, v, t, hw, hty, sv, hv, hd⟩ := tested hr hA hq ht hx
      obtain ⟨d, hdt⟩ := name_data hg.state ha hty
      obtain ⟨tg, hi⟩ := hd d hdt
      obtain ⟨s, rfl, hl⟩ := test_like hs
      refine after_run (settled_normal nn ha') hl (testOf_ok hs (D := Model.names γ) (by simpa only [uses1] using f1) hv (fun _ hq' hf => bool_ev hW.1 hg hr hq' hf hq)
        (fun hu => (naming_ok hA ha hw hty hdt sv tg).1 fun h => by rw [hi.1 h] at hu; cases hu) (fun hu fa => ?_) fun hu _ => ?_) <;> subst hu
      · obtain ⟨new, p1, p2, p3⟩ := branch_names hW hg ha hw hty hdt sv tg (h1 rfl) (hi.2 rfl) fa
        exact ⟨new, p1, p2, p3.imp fun r h => go (gone h)⟩
      · exact go_unit (settled_ok hW hr hg hq nn (h2 rfl) ha' f2)
    · rename_i e n
      obtain ⟨x, hx, a, ha, ⟨a', p, nm⟩, ha', q', hq', rfl⟩ := h
      obtain ⟨f1, f2⟩ := free_after.1 hf
      obtain ⟨w, v, t, hw, hty, sv, hv, hd⟩ := tested hr hA hq ht hx
      obtain ⟨d, hdt⟩ := name_data hg.state ha' hty
      obtain ⟨tg, hi⟩ := hd d hdt
      have hn := naming_normal nn ha'
      dsimp only at f1 f2 ⊢
      split at f1 <;> rename_i hnm
      · rw [ite_eq_left hnm]
        simp only [uses1] at f1
        obtain ⟨f1, f3⟩ := Free.or.1 f1
        cases tt with
        | true => exact after_leaves hn (hv f1) ((naming_ok hA ha' hw hty hdt sv tg).1 fun h => by cases hi.1 h) ((settled_ok hW hr hg hq ny (h1 rfl) ha f3).imp fun r h => gone h)
        | false => obtain ⟨new, p1, _, p3⟩ := branch_names hW hg ha' hw hty hdt sv tg (h2 rfl) (hi.2 rfl) f2; exact after_else hn (hv f1) p1 p3
      · rw [ite_eq_right hnm]
        simp only [uses1, uses] at f1
        obtain ⟨f1, _⟩ := Free.or.1 f1; obtain ⟨f1, f3⟩ := Free.or.1 f1
        refine after_run hn rfl (if_runs (bool_ev hW.1 hg hr hq' f1 hq) (fun hu => ?_) fun hu => ?_) <;> subst hu
        · exact (settled_ok hW hr hg hq ny (h1 rfl) ha f3).imp fun r h => go (gone h)
        · obtain ⟨new, _, p2, p3⟩ := branch_names hW hg ha' hw hty hdt sv tg (h2 rfl) (hi.2 rfl) f2
          rw [p2 (by simpa using hnm)] at p3; exact go_unit p3
    · obtain ⟨x, hx, a, ha, a', ha', rfl⟩ := h
      obtain ⟨f1, f2⟩ := free_after.1 hf
      simp only [uses1, uses] at f1
      obtain ⟨f1, _⟩ := Free.or.1 f1; obtain ⟨f1, f3⟩ := Free.or.1 f1
      refine after_run (settled_normal nn ha') rfl (if_runs (bool_ev hW.1 hg hr hx f1 hq) (fun hu => ?_) fun hu => ?_) <;> subst hu
      · exact (settled_ok hW hr hg hq ny (h1 rfl) ha f3).imp fun r h => go (gone h)
      · exact go_unit (settled_ok hW hr hg hq nn (h2 rfl) ha' f2)
omit [JHost] in
theorem after_stay {bm : B} {Q : Flow.Body.Ctl Val → Prop} {r : Ctl} (h : Body.After σ (Flow.Body.Then (bm = .mk [] none) Val.unit (fun σ => (bodySide W M cx).Runs σ bm Q) Q) (asTold r)) :
    Go' M bm (fun r => Q (asTold r)) r := by
  cases r with
  | ret => exact h
  | cont => exact h _ (.inl rfl)
  | val v σ1 =>
    have h : Flow.Body.Then _ _ _ _ (.val v σ1) := h _ (.inl rfl)
    rcases h with ⟨e, hq⟩ | ⟨e | e, hq⟩
    · subst e; exact hq
    · subst e; exact go_unit hq
    · unfold Go'; dsimp only; rw [ite_eq_right fun e' => e (empty_eq e')]; exact hq
end Leanto.Backend.Rust.Tree
