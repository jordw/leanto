import Leanto.Backend.Dyn.FnProof
import Leanto.Backend.Dyn.Values
/-!
# What the proofs of the operations use, for Python, Ruby and Java
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn

variable [Verification.Lang] [JHost] [Dy] [Hold] {W : W} {R : String → Prop} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Dyn.Env} {t u : Ty} {d : Data} {e : JE} {w j k : J} {v a b : Val}
  {x y : X} {f : String} {xs : List X} {vs : List Val}

section
omit [Verification.Lang] [JHost] [Hold]
/-- An argument that has a value is no function that is written out. -/
theorem withFn_none (h : EvalsL M σ xs vs) : withFn xs = none := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons f xs =>
      simp only [withFn, Option.map_eq_none_iff]
      cases hl : lambda f with
      | none => rfl
      | some p =>
        obtain ⟨n, h⟩ := h; have h := h (n + 3) (by omega); dsimp only at h
        unfold lambda at hl; split at hl <;> try cases hl
        exfalso
        rw [evals.eq_def] at h; dsimp only at h
        split at h
        · rename_i he; cases he
        · rename_i e _ _ he; cases he
          obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
          split at h
          · obtain ⟨_, h, _⟩ := Option.map_eq_some_iff.1 h
            rw [evals.eq_def] at h; dsimp only at h
            obtain ⟨_, h, _⟩ := Option.bind_eq_some_iff.1 h
            rw [eval] at h <;> first | cases h | (intros; contradiction)
          · cases h
        · rename_i he; cases he
          obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨_, h, _⟩ := Option.map_eq_some_iff.1 h
          rw [evals.eq_def] at h; dsimp only at h
          obtain ⟨_, h, _⟩ := Option.bind_eq_some_iff.1 h
          rw [eval] at h <;> first | cases h | (intros; contradiction)
omit [Dy] in
theorem gives_eq {α} {f g : Nat → Option α} {r} (h : Gives f r) (e : ∀ n, g n = f n) : Gives g r := by rwa [show g = f from funext e]
end
/-- Two arguments of one type. -/
theorem two_does (hr : Good W R K M r) (hs : State W R c ρ σ) {o : String} (ho : o ≠ "&&" ∧ o ≠ "||") {e1 e2 : JE} {ws} (h : two r c o t e1 e2 = some x) (hw : DEvs K ρ [e1, e2] ws) :
    ∃ j k a b, ws = [j, k] ∧ Same W t j a ∧ Same W t k b ∧ ∀ v, Dy.binop o a b = some v → Evals M σ x v := by
  simp only [two, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 =>
  cases h3
  obtain ⟨a, ha, sa⟩ := hr hs hx h1
  obtain ⟨b, hb, sb⟩ := hr hs hy h2
  exact ⟨_, _, a, b, rfl, sa, sb, fun v hv => ev_bin ho ha hb hv⟩
theorem one_does (hr : Good W R K M r) (hs : State W R c ρ σ) {e1 : JE} {ws} (h : r c t e1 = some x) (hw : DEvs K ρ [e1] ws) : ∃ j a, ws = [j] ∧ Same W t j a ∧ Evals M σ x a := by
  cases hw with | cons h1 h2 =>
  cases h2
  obtain ⟨a, ha, sa⟩ := hr hs h h1; exact ⟨_, a, rfl, sa, ha⟩
theorem on_one (hr : Good W R K M r) (hs : State W R c ρ σ) {e1 : JE} {ws p} (h : on r c e1 = some p) (hw : DEvs K ρ [e1] ws) : ty c e1 = some p.1 ∧ ∃ j a, ws = [j] ∧ Same W p.1 j a ∧ Evals M σ p.2 a := by
  cases hw with | cons h1 h2 =>
  cases h2
  obtain ⟨ht, a, ha, sa⟩ := on_does hr hs h h1; exact ⟨ht, _, a, rfl, sa, ha⟩

/-! ## Arguments, by their number -/

section
omit [Verification.Lang] [JHost] [Dy]
theorem args1 {ws} (h : SameL W [t] ws vs) : ∃ j a, ws = [j] ∧ vs = [a] ∧ Same W t j a := by
  cases h with | cons a b => cases b; exact ⟨_, _, rfl, rfl, a⟩
theorem args2 {ws} (h : SameL W [t, u] ws vs) : ∃ j k a b, ws = [j, k] ∧ vs = [a, b] ∧ Same W t j a ∧ Same W u k b := by
  cases h with | cons a b => cases b with | cons b c => cases c; exact ⟨_, _, _, _, rfl, rfl, a, b⟩
theorem args3 {t3 ws} (h : SameL W [t, u, t3] ws vs) : ∃ j k l a b d, ws = [j, k, l] ∧ vs = [a, b, d] ∧ Same W t j a ∧ Same W u k b ∧ Same W t3 l d := by
  cases h with | cons a b => cases b with | cons b c => cases c with | cons c d => cases d; exact ⟨_, _, _, _, _, _, rfl, rfl, a, b, c⟩
theorem alls_mem {u js vs} (h : Alls W u js vs) : ∀ v ∈ vs, ∃ j, Same W u j v :=
  Alls.ind (P := fun _ vs => ∀ v ∈ vs, ∃ j, Same W u j v) nofun (fun a _ b v hv => by rcases List.mem_cons.1 hv with rfl | hv; exact ⟨_, a⟩; exact b v hv) h
end

/-! ## Types -/

omit [Verification.Lang] [JHost] [Dy] [Hold] in
/-- What `t` is, where the operation says. -/
theorem ty_is {o : Op} {es : List JE} (hl : loose (.prim o es) = false) (ht : loose (.prim o es) = true ∨ ty c (.prim o es) = some t) {u} (hu : ty c (.prim o es) = some u) : t = u := by
  rcases ht with h | h
  · rw [hl] at h; cases h
  · rw [hu] at h; cases h; rfl
section
omit [Verification.Lang] [JHost] [Dy]
theorem list_ty (hW : W.okTypes = true) (hc : c.w = W) (h : elemOf c t = some u) {l v} (hs : Same W t l v) :
    ∃ js vs, l.list? = some js ∧ v = ofItems vs ∧ Alls W u js vs := by
  obtain ⟨d, n, k, hd, hc', hk⟩ := elem_of hc hW h; exact list_each hW hd hk hc' hs
theorem ty_list (hW : W.okTypes = true) (hc : c.w = W) (h : elemOf c t = some u) {js vs l r} (hs : Alls W u js vs) (hr : Same W t l r) :
    Same W t (js.foldr (fun h t => .obj [("head", h), ("tail", t)]) l) (ofItems vs r) := by
  obtain ⟨d, n, k, hd, hc', hk⟩ := elem_of hc hW h; exact Dyn.Tree.list_of (js := js) (vs := vs) (l := l) (r := r) hd hk hc' hs hr
theorem ty_nil (hW : W.okTypes = true) (hc : c.w = W) (h : elemOf c t = some u) : Same W t .null .nil := by
  obtain ⟨d, n, k, hd, hc', hk⟩ := elem_of hc hW h; exact null_list hW hd hk
end
omit [Verification.Lang] [JHost] [Dy] [Hold] in
theorem arr_of (h : arrOf t = some u) : t = .arr u := by unfold arrOf at h; split at h <;> cases h; rfl

/-! ## Names in a list -/

omit [Lang] [JHost] [Dy] [Hold] in
theorem contains_one {s n : String} : [n].contains s = decide (s = n) := by
  by_cases h : s = n
  · subst h; simp
  · simp [h]
omit [Lang] [JHost] [Dy] [Hold] in
theorem any_is {α} {f : String → α} {p : α → Bool} {k : String} : ∀ {ns : List String}, (∀ n ∈ ns, p (f n) = decide (k = n)) → (ns.map f).any p = ns.contains k
  | [], _ => rfl
  | n :: ns, h => by
    rw [List.map_cons, List.any_cons, h n (.head _), any_is fun n hn => h n (.tail _ hn), List.contains_cons, Bool.beq_eq_decide_eq]
omit [Verification.Lang] [JHost] [Hold] in
theorem isOf_self {t : String} {fs} (_h : (M.cls t).isSome = true) : isOf M (.data t fs) t = true := by simp [isOf]
omit [Lang] [JHost] [Dy] [Hold] in
theorem mapM_length {α β} {f : α → Option β} : ∀ {xs : List α} {ys}, xs.mapM f = some ys → xs.length = ys.length
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; exact congrArg (· + 1) (mapM_length h2)
omit [Lang] [JHost] [Dy] [Hold] in
theorem mapM_some {α β} {f : α → Option β} : ∀ {xs : List α} {ys}, xs.mapM f = some ys → ∀ x ∈ xs, ∃ y, f x = some y
  | x :: xs, _, h, z, hz => by
    rw [List.mapM_cons] at h
    obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, h2, h⟩ := Option.bind_eq_some_iff.1 h
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨y, h1⟩
    · exact mapM_some h2 z hz
end Leanto.Backend.Dyn.Tree
