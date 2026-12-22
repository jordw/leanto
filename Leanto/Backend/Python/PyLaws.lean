import Leanto.Backend.Dyn.FnProof
import Leanto.Backend.Dyn.Values
import Leanto.Backend.Python.PyModel
import Leanto.Backend.Python.PyFile
import Leanto.Backend.Python.PartsProof
/-!
# Python's way of writing is what Dyn/ExprProof.lean asks

`laws`: what PyTree.lean writes gives, in the model, what the proved tree gives.
-/
namespace Leanto.Backend.Python.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn Leanto.Backend.Dyn.Tree Leanto.Backend.Python.Model
open Correctness.Runtime.Python
attribute [local instance] pyLang pyDy pyHold

/-- What is asked of the files: `R`, the names that aren't variables. -/
structure Env' (W : W) (R : String → Prop) (M : Module) : Prop where
  types : W.okTypes = true
  builtin : ∀ f, f ∈ builtins → R f ∧ M.fns.find? (·.name == f) = none
  /-- the variable of a check that is written out -/
  lambda : ¬ R "v"
  noClass : ∀ f, f ∈ builtins → M.cls f = none
  /-- the classes: what they check of the values of the fields is so -/
  classes : ∀ {t f fs js vs}, Class W t f fs → SameL W (fs.map (·.2)) js vs → R f ∧ M.fns.find? (·.name == f) = none ∧ (M.cls f).isSome = true ∧
    Gives (make · M f vs) (.data f ((fs.map (W.field ·.1)).zip vs))
  /-- no class of a union is a kind of another -/
  kinds : ∀ {t d k}, W.data t = some d → d.shape = .union → k ∈ d.ctors.map (·.1) → ∀ c, M.cls (W.ctor d k) = some c → c.kinds = []

variable [JHost] {W : W} {R : String → Prop} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Dyn.Env} {t u : Ty} {d : Data} {e : JE} {w j k : J} {v a b : Val} {x y : X} {f : String} {xs : List X} {vs : List Val}

/-! ## Functions of the runtime -/

section
omit [JHost]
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
theorem fn_ev (hE : Env' W R M) (hc : Clear R σ) (hf : f ∈ builtins) (h : EvalsL M σ xs vs) (hv : Model.fn f vs = some v) : Evals M σ (.call (.id f) xs) v :=
  ev_fn (withFn_none h) h (hc _ (hE.builtin f hf).1) (hE.builtin f hf).2 (hE.noClass f hf) hv
end

/-- `None`, `True` and `False` -/
theorem word_ev (hE : Env' W R M) (hc : Clear R σ) (hf : f ∈ builtins) (hv : Model.global f = some v) : Evals M σ (.id f) v :=
  ev_name (hc _ (hE.builtin f hf).1) hv
theorem none_ev (hE : Env' W R M) (hc : Clear R σ) : Evals M σ (.id "None") .nil := word_ev hE hc (by decide) rfl

/-! ## Operators -/

section
omit [JHost]
theorem b_and {a b : Int} : Model.binop "&" (.int a) (.int b) = if isMask b then some (.int (HostPyBitAnd a b)) else none := rfl
theorem b_xor {a b : Int} : Model.binop "^" (.int a) (.int b) = if 0 ≤ a ∧ 0 ≤ b then some (.int (a.toNat ^^^ b.toNat : Nat)) else none := rfl
theorem b_shr {a b : Int} : Model.binop ">>" (.int a) (.int b) = if 0 ≤ a ∧ 0 ≤ b then some (.int (a.toNat >>> b.toNat : Nat)) else none := rfl
theorem b_div {a b : Int} (h : b ≠ 0) : Model.binop "//" (.int a) (.int b) = some (.int (HostPyFloorDiv a b)) := ite_eq_right h
theorem b_mod {a b : Int} (h : b ≠ 0) : Model.binop "%" (.int a) (.int b) = some (.int (HostPyFloorMod a b)) := ite_eq_right h
theorem p_index (vs : List Val) (n : Nat) : Model.index (.tup vs) (.int n) = vs[n]? := ite_eq_left (by omega)
theorem p_slice (n m : Nat) : Model.slice (.tup vs) (.int n) (.int m) = some (.tup ((vs.drop n).take (m - n))) := ite_eq_left ⟨by omega, by omega⟩
theorem mask_ok (w : Nat) : isMask ((2 ^ w - 1 : Nat) : Int) = true := by
  have h : 0 < 2 ^ w := Nat.two_pow_pos w
  simp only [isMask, decide_eq_true_eq]
  rw [show (((2 ^ w - 1 : Nat) : Int) + 1).toNat = 2 ^ w by omega, Nat.log2_two_pow]
  have : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  omega
theorem mask_and (w : Nat) (i : Int) : HostPyBitAnd i ((2 ^ w - 1 : Nat) : Int) = i % 2 ^ w := by
  have h : 0 < 2 ^ w := Nat.two_pow_pos w
  have : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  unfold HostPyBitAnd; rw [show ((2 ^ w - 1 : Nat) : Int) + 1 = 2 ^ w by omega]
theorem int_ev {n : Nat} : Evals M σ (.int n) (.int n) := ev_int rfl
theorem low_ev {i : Int} (h : Evals M σ x (.int i)) (w) : Evals M σ (low w x) (.int (i % 2 ^ w)) :=
  ev_bin ⟨by decide, by decide⟩ h int_ev (by show Model.binop _ _ _ = _; simp only [Model.binop, mask_ok, ite_true, mask_and])
theorem ev_op {o : String} (ho : o ≠ "&&" ∧ o ≠ "||") (ha : Evals M σ x a) (hb : Evals M σ y b) (h : Model.binop o a b = some v) : Evals M σ (.bin o x y) v := ev_bin ho ha hb h
end
/-- Two arguments of one type. -/
theorem two_does (hr : Good W R K M r) (hs : State W R c ρ σ) {o : String} (ho : o ≠ "&&" ∧ o ≠ "||") {e1 e2 : JE} {ws} (h : two r c o t e1 e2 = some x) (hw : DEvs K ρ [e1, e2] ws) :
    ∃ j k a b, ws = [j, k] ∧ Same W t j a ∧ Same W t k b ∧ ∀ v, Model.binop o a b = some v → Evals M σ x v := by
  simp only [two, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 =>
  cases h3
  obtain ⟨a, ha, sa⟩ := hr hs hx h1
  obtain ⟨b, hb, sb⟩ := hr hs hy h2
  exact ⟨_, _, a, b, rfl, sa, sb, fun v hv => ev_op ho ha hb hv⟩
theorem one_does (hr : Good W R K M r) (hs : State W R c ρ σ) {e1 : JE} {ws} (h : r c t e1 = some x) (hw : DEvs K ρ [e1] ws) : ∃ j a, ws = [j] ∧ Same W t j a ∧ Evals M σ x a := by
  cases hw with | cons h1 h2 =>
  cases h2
  obtain ⟨a, ha, sa⟩ := hr hs h h1; exact ⟨_, a, rfl, sa, ha⟩
theorem on_one (hr : Good W R K M r) (hs : State W R c ρ σ) {e1 : JE} {ws p} (h : on r c e1 = some p) (hw : DEvs K ρ [e1] ws) : ty c e1 = some p.1 ∧ ∃ j a, ws = [j] ∧ Same W p.1 j a ∧ Evals M σ p.2 a := by
  cases hw with | cons h1 h2 =>
  cases h2
  obtain ⟨ht, a, ha, sa⟩ := on_does hr hs h h1; exact ⟨ht, _, a, rfl, sa, ha⟩
theorem fn_does (hE : Env' W R M) (hr : Good W R K M r) (hs : State W R c ρ σ) {ts : List Ty} {es : List JE} {ws} (h : (do some (rt f (← all (r c) ts es))) = some x) (hf : "rt." ++ f ∈ builtins) (hw : DEvs K ρ es ws) :
    ∃ vs, SameL W ts ws vs ∧ ∀ v, Model.fn ("rt." ++ f) vs = some v → Evals M σ x v := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨xs, hx, rfl⟩ := h
  obtain ⟨vs, hv, sv, _⟩ := all_does hr hs hx hw
  exact ⟨vs, sv, fun v h => fn_ev hE hs.clear hf hv.list h⟩

/-! ## Values of numbers -/

section
omit [JHost]
theorem nat_same {i : Int} (h : 0 ≤ i) : Same W .nat (.big i) (.int i) := by
  have : i = ((i.toNat : Nat) : Int) := by omega
  rw [this]; exact .nat
theorem u_same {k n : Nat} {i : Int} (h : n < 2 ^ k) (e : i = n) : Same W (.u k) (.num n) (.int i) := by subst e; exact .u h
theorem chr_same {n : Nat} {i : Int} (h : n.isValidChar) (e : i = n) : Same W .char (.num n) (.int i) := by subst e; exact .chr h
theorem args1 {ws} (h : SameL W [t] ws vs) : ∃ j a, ws = [j] ∧ vs = [a] ∧ Same W t j a := by
  cases h with | cons a b => cases b; exact ⟨_, _, rfl, rfl, a⟩
theorem args2 {ws} (h : SameL W [t, u] ws vs) : ∃ j k a b, ws = [j, k] ∧ vs = [a, b] ∧ Same W t j a ∧ Same W u k b := by
  cases h with | cons a b => cases b with | cons b c => cases c; exact ⟨_, _, _, _, rfl, rfl, a, b⟩
theorem args3 {t3 ws} (h : SameL W [t, u, t3] ws vs) : ∃ j k l a b d, ws = [j, k, l] ∧ vs = [a, b, d] ∧ Same W t j a ∧ Same W u k b ∧ Same W t3 l d := by
  cases h with | cons a b => cases b with | cons b c => cases c with | cons c d => cases d; exact ⟨_, _, _, _, _, _, rfl, rfl, a, b, c⟩
theorem ofItems_eq (vs : List Val) (r) : Model.ofItems vs r = Dyn.Tree.ofItems vs r := rfl
theorem items_of : ∀ vs : List Val, Model.items (Dyn.Tree.ofItems vs) = some vs
  | [] => rfl
  | v :: vs => by show Model.items (.tup [v, Dyn.Tree.ofItems vs]) = _; rw [Model.items, items_of vs]; rfl
theorem chars_of : ∀ {cs : List Nat}, (∀ a ∈ cs, Nat.isValidChar a) → chars? (cs.map Hold.chr) = some cs
  | [], _ => rfl
  | c :: cs, h => by
    show chars? (.int c :: cs.map Hold.chr) = _
    rw [chars?, ite_eq_left ⟨by omega, by simpa using h c (.head _)⟩, chars_of fun a ha => h a (.tail _ ha)]; rfl
end

/-! ## The operations -/

/-- What `t` is, where the operation says. -/
theorem ty_is {o : Op} {es : List JE} (hl : loose (.prim o es) = false) (ht : loose (.prim o es) = true ∨ ty c (.prim o es) = some t) {u} (hu : ty c (.prim o es) = some u) : t = u := by
  rcases ht with h | h
  · rw [hl] at h; cases h
  · rw [hu] at h; cases h; rfl
theorem list_ty (hW : W.okTypes = true) (hc : c.w = W) (h : elemOf c t = some u) {l v} (hs : Same W t l v) :
    ∃ js vs, l.list? = some js ∧ v = Dyn.Tree.ofItems vs ∧ Alls W u js vs := by
  obtain ⟨d, n, k, hd, hc', hk⟩ := elem_of hc hW h; exact list_each hW hd hk hc' hs
theorem ty_list (hW : W.okTypes = true) (hc : c.w = W) (h : elemOf c t = some u) {js vs l r} (hs : Alls W u js vs) (hr : Same W t l r) :
    Same W t (js.foldr (fun h t => .obj [("head", h), ("tail", t)]) l) (Dyn.Tree.ofItems vs r) := by
  obtain ⟨d, n, k, hd, hc', hk⟩ := elem_of hc hW h; exact Dyn.Tree.list_of (js := js) (vs := vs) (l := l) (r := r) hd hk hc' hs hr
theorem ty_nil (hW : W.okTypes = true) (hc : c.w = W) (h : elemOf c t = some u) : Same W t .null .nil := by
  obtain ⟨d, n, k, hd, hc', hk⟩ := elem_of hc hW h; exact null_list hW hd hk
theorem pos_ev (hr : Good W R K M r) (hs : State W R c ρ σ) {e : JE} {j} (h : positive e = true) (hw : DEv K ρ e j) : ∃ i, j = .big i ∧ 0 < i := by
  unfold positive at h; split at h
  · rename_i i nat
    simp only [decide_eq_true_eq] at h
    cases hw; cases nat
    · exact ⟨i, rfl, h⟩
    · exact ⟨i, congrArg J.big (show ((i.toNat : Nat) : Int) = i by omega), h⟩
  · cases h
theorem ofNat_does (hr : Good W R K M r) (hs : State W R c ρ σ) {k : Nat} {e : JE} {j} (h : exOfNat r c k e = some x) (hw : DEv K ρ e j) (ho : pyop (.uOfNat k) [j] = some w) :
    ∃ n : Nat, n < 2 ^ k ∧ w = .num n ∧ Evals M σ x (.int n) := by
  have lt : ∀ n : Nat, n % 2 ^ k < 2 ^ k := fun n => Nat.mod_lt _ (Nat.two_pow_pos k)
  have low' : ∀ {n : Nat} {x}, Evals M σ x (.int n) → Evals M σ (low k x) (.int (n % 2 ^ k : Nat)) := fun {n x} h => by
    have := low_ev h k; rwa [show (n : Int) % 2 ^ k = ((n % 2 ^ k : Nat) : Int) by simp] at this
  have small : ∀ {n : Nat} {x b}, n < 2 ^ b → Evals M σ x (.int n) → (if b ≤ k then x else low k x) = x → Evals M σ x (.int (n % 2 ^ k : Nat)) ∨ ¬ b ≤ k := fun {n x b} hn hx _ => by
    by_cases hb : b ≤ k
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hb))]; exact .inl hx
    · exact .inr hb
  have fit : ∀ {n : Nat} {x b}, n < 2 ^ b → Evals M σ x (.int n) → Evals M σ (if b ≤ k then x else low k x) (.int (n % 2 ^ k : Nat)) := fun {n x b} hn hx => by
    by_cases hb : b ≤ k
    · rw [ite_eq_left hb]; exact (small hn hx (ite_eq_left hb)).resolve_right (fun h => h hb)
    · rw [ite_eq_right hb]; exact low' hx
  unfold exOfNat at h; split at h
  · rename_i m; cases h; cases hw
    have ho : some (J.num (HostPyBitAnd ((m.toNat : Nat) : Int) (2 ^ k - 1)).toNat) = some w := ho
    cases ho
    exact ⟨_, lt _, congrArg J.num (low_bits _ _), int_ev⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    cases hw with | prim h1 h2 =>
    obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs hy h1
    obtain ⟨n, hn, rfl, rfl⟩ := same_u sa
    cases h2; simp only [pyop, Option.some.injEq] at ho; subst ho
    exact ⟨_, lt n, congrArg J.num (low_bits _ _), fit hn ha⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    cases hw with | prim h1 h2 =>
    obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs hy h1
    obtain ⟨n, hn, rfl, rfl⟩ := same_chr sa
    cases h2; simp only [pyop, Option.some.injEq] at ho; subst ho
    exact ⟨_, lt n, congrArg J.num (low_bits _ _), fit (b := 32) (by rcases hn with h | h <;> omega) ha⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨_, ha, sa⟩ := hr hs hy hw
    obtain ⟨n, rfl, rfl⟩ := same_nat sa
    simp only [pyop, Option.some.injEq] at ho; subst ho
    exact ⟨_, lt n, congrArg J.num (low_bits _ _), low' ha⟩
theorem by_does (hr : Good W R K M r) (hs : State W R c ρ σ) {k : Nat} (hk : ToJS.width k = true) {e : JE} {m : Nat} (h : exBy r c k e = some x) (hw : DEv K ρ e (.num m)) : Evals M σ x (.int (m % k : Nat)) := by
  unfold exBy at h; split at h
  · split at h <;> cases h
    rename_i e; subst e
    generalize hj : J.num m = j at hw
    cases hw with | prim h1 h2 =>
    cases h1 with | cons h1 h3 =>
    cases h3; cases h1
    rename_i b v n
    have h2 : some (J.num (HostPyBitAnd ((n.toNat : Nat) : Int) (2 ^ v - 1)).toNat) = some _ := h2
    cases h2; cases hj
    rw [low_bits]; exact int_ev
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨_, ha, sa⟩ := hr hs hy hw
    obtain ⟨n, _, e, rfl⟩ := same_u sa; cases e
    refine ev_op ⟨by decide, by decide⟩ ha int_ev ?_
    have : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 := by simpa [ToJS.width, or_assoc] using hk
    have e : isMask ((k - 1 : Nat) : Int) = true := by rcases this with rfl | rfl | rfl | rfl <;> decide
    have h1 : ((k - 1 : Nat) : Int) + 1 = k := by omega
    refine b_and.trans ?_
    rw [ite_eq_left e, HostPyBitAnd, h1]; simp
theorem arr_of (h : arrOf t = some u) : t = .arr u := by unfold arrOf at h; split at h <;> cases h; rfl
set_option hygiene false in
macro "two_nats" : tactic => `(tactic| (obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb))
set_option hygiene false in
macro "two_ints" : tactic => `(tactic| (obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, rfl, rfl⟩ := same_int sa; obtain ⟨m, rfl, rfl⟩ := same_int sb))
set_option hygiene false in
macro "two_strs" : tactic => `(tactic| (obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, rfl, rfl⟩ := same_str sa; obtain ⟨m, rfl, rfl⟩ := same_str sb))
theorem op_does (hE : Env' W R M) (hr : Good W R K M r) (hs : State W R c ρ σ) {o : Op} {es : List JE} {ws} (ht : loose (.prim o es) = true ∨ ty c (.prim o es) = some t) (h : op r c t o es = some x)
    (hw : DEvs K ρ es ws) (ho : pyop o ws = some w) : ∃ v, Evals M σ x v ∧ Same W t w v := by
  rw [op.eq_def] at h; dsimp only at h
  split at h
  · cases ty_is rfl ht rfl; two_nats; cases ho; exact ⟨_, hx _ rfl, nat_same (by omega)⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ rfl, .int⟩
  · cases ty_is rfl ht rfl; two_nats; cases ho; exact ⟨_, hx _ rfl, nat_same (Int.mul_nonneg (by omega) (by omega))⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ rfl, .int⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ rfl, .int⟩
  · cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
    obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb
    cases ho; exact ⟨_, hx _ rfl, by rw [rt_nat_sub_eq]; exact .nat⟩
  · -- natDiv
    cases ty_is rfl ht rfl
    split at h
    · rename_i hp
      have hp := fun {j} => pos_ev (j := j) hr hs hp
      two_nats
      cases hw with | cons _ h2 => cases h2 with | cons h2 _ =>
      obtain ⟨i, e, hi⟩ := hp h2; cases e
      cases ho
      refine ⟨_, hx _ (b_div (by omega)), ?_⟩
      have := rt_nat_div_eq n m; unfold rt_nat_div at this ⊢; rw [ite_eq_right (by omega)] at this ⊢; rw [this]; exact .nat
    · obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
      obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb
      cases ho; exact ⟨_, hx _ rfl, by rw [rt_nat_div_eq]; exact .nat⟩
  · -- natMod
    cases ty_is rfl ht rfl
    split at h
    · rename_i hp
      have hp := fun {j} => pos_ev (j := j) hr hs hp
      two_nats
      cases hw with | cons _ h2 => cases h2 with | cons h2 _ =>
      obtain ⟨i, e, hi⟩ := hp h2; cases e
      cases ho
      refine ⟨_, hx _ (b_mod (by omega)), ?_⟩
      have := rt_nat_mod_eq n m; unfold rt_nat_mod at this ⊢; rw [ite_eq_right (by omega)] at this ⊢; rw [this]; exact .nat
    · obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
      obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb
      cases ho; exact ⟨_, hx _ rfl, by rw [rt_nat_mod_eq]; exact .nat⟩
  · -- intDiv
    cases ty_is rfl ht rfl
    split at h
    · rename_i hp
      have hp := fun {j} => pos_ev (j := j) hr hs hp
      two_ints
      cases hw with | cons _ h2 => cases h2 with | cons h2 _ =>
      obtain ⟨i, e, hi⟩ := hp h2; cases e
      cases ho
      refine ⟨_, hx _ (b_div (by omega)), ?_⟩
      rw [rt_int_div_eq, HostPyFloorDiv, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; exact .int
    · obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
      obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_int sa; obtain ⟨m, rfl, rfl⟩ := same_int sb
      cases ho; exact ⟨_, hx _ rfl, .int⟩
  · -- intMod
    cases ty_is rfl ht rfl
    split at h
    · rename_i hp
      have hp := fun {j} => pos_ev (j := j) hr hs hp
      two_ints
      cases hw with | cons _ h2 => cases h2 with | cons h2 _ =>
      obtain ⟨i, e, hi⟩ := hp h2; cases e
      cases ho
      refine ⟨_, hx _ (b_mod (by omega)), ?_⟩
      rw [rt_int_mod_eq, HostPyFloorMod, Int.fmod_eq_emod_of_nonneg _ (by omega)]; exact .int
    · obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
      obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_int sa; obtain ⟨m, rfl, rfl⟩ := same_int sb
      cases ho; exact ⟨_, hx _ rfl, .int⟩
  · cases ty_is rfl ht rfl; two_nats; cases ho; exact ⟨_, hx _ rfl, .bool⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ rfl, .bool⟩
  · cases ty_is rfl ht rfl; two_nats; cases ho; exact ⟨_, hx _ rfl, .bool⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ rfl, .bool⟩
  · cases ty_is rfl ht rfl; two_nats; cases ho; exact ⟨_, hx _ rfl, .bool⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ rfl, .bool⟩
  · cases ty_is rfl ht rfl; two_strs; cases ho; exact ⟨_, hx _ rfl, .bool⟩
  · cases ty_is rfl ht rfl; two_strs; cases ho; exact ⟨_, hx _ rfl, .bool⟩
  · cases ty_is rfl ht rfl; two_strs; cases ho; exact ⟨_, hx _ rfl, .str⟩
  · -- intOfNat
    cases ty_is rfl ht rfl; obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs h hw
    obtain ⟨n, rfl, rfl⟩ := same_nat sa; cases ho; exact ⟨_, ha, .int⟩
  · -- charToNat
    cases ty_is rfl ht rfl; obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs h hw
    obtain ⟨n, _, rfl, rfl⟩ := same_chr sa; cases ho; exact ⟨_, ha, .nat⟩
  · -- uToNat
    cases ty_is rfl ht rfl; obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs h hw
    obtain ⟨n, _, rfl, rfl⟩ := same_u sa; cases ho; exact ⟨_, ha, .nat⟩
  · -- intToNat
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
    obtain ⟨_, _, rfl, rfl, sa⟩ := args1 sv; obtain ⟨n, rfl, rfl⟩ := same_int sa
    cases ho; refine ⟨_, hx _ rfl, ?_⟩
    rw [show (if n < 0 then 0 else n) = if n > 0 then n else 0 by split <;> split <;> omega]
    exact nat_same (by split <;> omega)
  · -- uOfNat
    cases ty_is rfl ht rfl
    split at h
    · cases hw with | cons h1 h2 =>
      cases h2
      obtain ⟨n, hn, rfl, hx⟩ := ofNat_does hr hs h h1 ho; exact ⟨_, hx, .u hn⟩
    · cases h
  · -- uAdd
    rename_i k _ _
    cases ty_is rfl ht rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, h, rfl⟩ := h
    obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, _, rfl, rfl⟩ := same_u sa; obtain ⟨m, _, rfl, rfl⟩ := same_u sb
    cases ho
    exact ⟨_, low_ev (hx _ rfl) k, u_same (Nat.mod_lt _ (Nat.two_pow_pos k)) (by simp)⟩
  · -- uSub
    rename_i k _ _
    cases ty_is rfl ht rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, h, rfl⟩ := h
    obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, _, rfl, rfl⟩ := same_u sa; obtain ⟨m, _, rfl, rfl⟩ := same_u sb
    cases ho
    have pw : (0 : Int) < 2 ^ k := by have := Nat.two_pow_pos k; have e : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
                                      omega
    have h1 := Int.emod_nonneg ((n : Int) - m) (Int.ne_of_gt pw)
    have h2 := Int.emod_lt_of_pos ((n : Int) - m) pw
    refine ⟨_, low_ev (hx _ rfl) k, u_same ?_ (by omega)⟩
    have e : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
    omega
  · -- uMul
    rename_i k _ _
    cases ty_is rfl ht rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, h, rfl⟩ := h
    obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, _, rfl, rfl⟩ := same_u sa; obtain ⟨m, _, rfl, rfl⟩ := same_u sb
    cases ho
    exact ⟨_, low_ev (hx _ rfl) k, u_same (Nat.mod_lt _ (Nat.two_pow_pos k)) (by simp)⟩
  · -- uXor
    cases ty_is rfl ht rfl
    obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, hn, rfl, rfl⟩ := same_u sa; obtain ⟨m, hm, rfl, rfl⟩ := same_u sb
    cases ho
    exact ⟨_, hx _ (b_xor.trans (ite_eq_left ⟨by omega, by omega⟩)), u_same (Nat.xor_lt_two_pow hn hm) (by simp)⟩
  · -- uShr
    cases ty_is rfl ht rfl
    split at h
    · rename_i hk
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 =>
      cases h3
      obtain ⟨_, ha, sa⟩ := hr hs hx h1
      obtain ⟨n, hn, rfl, rfl⟩ := same_u sa
      rename_i j
      cases j <;> try (cases ho; done)
      rename_i m
      cases ho
      refine ⟨_, ev_op ⟨by decide, by decide⟩ ha (by_does hr hs hk hy h2) (b_shr.trans (ite_eq_left ⟨by omega, by omega⟩)), u_same (shr_lt _ hn) rfl⟩
    · cases h
  · -- strChars
    have ht := ty_is rfl ht rfl; subst ht
    split at h
    · rename_i hl
      obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
      obtain ⟨_, _, rfl, rfl, sa⟩ := args1 sv; obtain ⟨a, rfl, rfl⟩ := same_str sa
      cases ho
      refine ⟨_, hx _ rfl, ?_⟩
      have := ty_list hE.types hs.w hl (alls_chars (W := W) (cs := a.toList.map Char.toNat) (by simp only [List.mem_map]; rintro _ ⟨c, _, rfl⟩; exact valid_char c)) (ty_nil hE.types hs.w hl)
      simp only [List.map_map] at this
      exact this
    · cases h
  · -- strOfChars
    cases ty_is rfl ht rfl
    split at h
    · rename_i hl
      obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
      obtain ⟨l, _, rfl, rfl, sa⟩ := args1 sv
      obtain ⟨js, vs, h1, rfl, s1⟩ := list_ty hE.types hs.w hl sa
      obtain ⟨cs, rfl, rfl, hc⟩ := chars_alls s1
      have ho : (do let ns ← J.nums? (← l.list?); if ns.all fun n => decide n.isValidChar then some (J.str (String.ofList (ns.map Char.ofNat))) else none) = some w := ho
      rw [h1] at ho
      simp only [Option.bind_eq_bind, Option.bind_some, nums_of] at ho
      split at ho <;> cases ho
      refine ⟨_, hx _ ?_, .str⟩
      show ((Model.items _).bind fun vs => (chars? vs).map _) = _
      rw [items_of, Option.bind_some, chars_of hc]; rfl
    · cases h
  · -- natRepr
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
    obtain ⟨_, _, rfl, rfl, sa⟩ := args1 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa
    cases ho; exact ⟨_, hx _ (ite_eq_left (by omega)), .str⟩
  · -- charOfNat
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
    obtain ⟨_, _, rfl, rfl, sa⟩ := args1 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa
    cases ho; exact ⟨_, hx _ (ite_eq_left (by omega)), .chr (by rw [rt_char_of_nat_eq]; exact valid_char _)⟩
  · -- arrEmpty
    cases ty_is rfl ht rfl; cases h; cases hw; cases ho; exact ⟨_, ev_tup evl_nil, .arr .nil⟩
  · -- arrSize
    cases ty_is rfl ht rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    split at h <;> cases h
    rename_i ha
    obtain ⟨_, _, _, rfl, sa, he⟩ := on_one hr hs hp hw
    obtain ⟨u, ha⟩ := Option.isSome_iff_exists.1 ha
    rw [arr_of ha] at sa
    obtain ⟨js, vs, rfl, rfl, sv⟩ := same_arr sa
    cases ho; exact ⟨_, fn_ev hE hs.clear (by decide) (evl_cons he (not_dots he) evl_nil) rfl, by rw [sv.length]; exact .nat⟩
  · -- arrGet
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    split at h <;> try (cases h; done)
    rename_i ha
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 =>
    cases h3
    obtain ⟨hty, _, he, sa⟩ := on_does hr hs hp h1
    obtain ⟨u, ha⟩ := Option.isSome_iff_exists.1 ha
    cases ty_is (u := u) rfl ht (by rw [ty.eq_def]; simp only [hty, Option.bind_some, ha])
    rw [arr_of ha] at sa
    obtain ⟨js, vs, rfl, rfl, sv⟩ := same_arr sa
    obtain ⟨_, hi, si⟩ := hr hs hy h2
    obtain ⟨n, rfl, rfl⟩ := same_nat si
    have ho : js[n]? = some w := ho
    obtain ⟨v, h1, h2⟩ := sv.get ho
    exact ⟨v, ev_index he hi (by show (if (0 : Int) ≤ (n : Int) then vs[(n : Int).toNat]? else none) = _; rw [ite_eq_left (by omega)]; exact h1), h2⟩
  · -- arrSet
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, ha, h⟩ := h
    cases arr_of ha
    obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs (by simpa only [Option.bind_eq_bind, Option.bind_eq_some_iff] using h) (by decide) hw
    obtain ⟨_, _, _, _, _, _, rfl, rfl, sa, sb, sc⟩ := args3 sv
    obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
    obtain ⟨n, rfl, rfl⟩ := same_nat sb
    have ho : (if n < js.length then some (J.arr (js.set n _)) else none) = some w := ho
    split at ho <;> cases ho
    rename_i hn
    have hn' : n < vs.length := by rw [← s1.length]; exact hn
    exact ⟨_, hx _ (ite_eq_left ⟨by omega, by simpa using hn'⟩), .arr (by have := Alls.set sc n s1; simpa [Alls] using this)⟩
  · -- arrPush
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, ha, h⟩ := h
    cases arr_of ha
    obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs (by simpa only [Option.bind_eq_bind, Option.bind_eq_some_iff] using h) (by decide) hw
    obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv
    obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
    cases ho; exact ⟨_, hx _ rfl, .arr (s1.append (.cons sb .nil))⟩
  · -- arrAppend
    split at h
    · rename_i ha; obtain ⟨u, ha⟩ := Option.isSome_iff_exists.1 ha
      cases arr_of ha
      obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw
      obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
      obtain ⟨js', vs', rfl, rfl, s2⟩ := same_arr sb
      cases ho; exact ⟨_, hx _ rfl, .arr (s1.append s2)⟩
    · cases h
  · -- arrSlice
    split at h
    · rename_i ha; obtain ⟨u, ha⟩ := Option.isSome_iff_exists.1 ha
      cases arr_of ha
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
      cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 => cases h3 with | cons h3 h4 =>
      cases h4
      obtain ⟨_, e1, sa⟩ := hr hs hx h1
      obtain ⟨_, e2, sb⟩ := hr hs hy h2
      obtain ⟨_, e3, sc⟩ := hr hs hz h3
      obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
      obtain ⟨n, rfl, rfl⟩ := same_nat sb
      obtain ⟨m, rfl, rfl⟩ := same_nat sc
      cases ho
      exact ⟨_, ev_slice (w := .tup ((vs.drop n).take (m - n))) e1 e2 e3 (p_slice n m), .arr ((s1.drop n).take (m - n))⟩
    · cases h
  · -- listRevAppend
    split at h
    · cases h
    · rename_i hl
      obtain ⟨u, hl⟩ := Option.isSome_iff_exists.1 (by cases hx : elemOf c t with | none => simp [hx] at hl | some _ => rfl : (elemOf c t).isSome = true)
      cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 =>
      cases h3
      rename_i l k
      have ho : (do some (jlist ((← l.list?).reverse ++ (← k.list?)))) = some w := ho
      split at h
      · cases h2; rw [ite_eq_left rfl] at h
        obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) (.cons h1 .nil)
        obtain ⟨_, _, e, rfl, sa⟩ := args1 sv; cases e
        obtain ⟨js, vs, e1, rfl, s0⟩ := list_ty hE.types hs.w hl sa
        rw [e1] at ho; cases ho
        refine ⟨_, hx _ (by show (Model.items _).map _ = _; rw [items_of]; rfl), ?_⟩
        rw [List.append_nil]; exact ty_list hE.types hs.w hl s0.reverse (ty_nil hE.types hs.w hl)
      · rw [ite_eq_right (by decide)] at h
        obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) (.cons h1 (.cons h2 .nil))
        obtain ⟨_, _, _, _, e, rfl, sa, sb⟩ := args2 sv; cases e
        obtain ⟨js, vs, e1, rfl, s1⟩ := list_ty hE.types hs.w hl sa
        obtain ⟨js', vs', e2, rfl, s2⟩ := list_ty hE.types hs.w hl sb
        rw [e1, e2] at ho; cases ho
        refine ⟨_, hx _ (by show (Model.items _).map _ = _; rw [items_of]; rfl), ?_⟩
        rw [jlist, List.foldr_append]
        exact ty_list hE.types hs.w hl s1.reverse (ty_list hE.types hs.w hl s2 (ty_nil hE.types hs.w hl))
  · -- arrOfList of `null`
    split at h
    · rename_i ha; obtain ⟨u, ha⟩ := Option.isSome_iff_exists.1 ha
      cases arr_of ha; cases h
      cases hw with | cons h1 h2 =>
      cases h2; cases h1; cases ho
      exact ⟨_, fn_ev hE hs.clear (by decide) (evl_cons (none_ev hE hs.clear) (not_dots (none_ev hE hs.clear)) evl_nil) rfl, .arr .nil⟩
    · cases h
  · -- arrOfList
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    split at h <;> cases h
    rename_i ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ha.2
    cases arr_of hu
    obtain ⟨_, l, _, rfl, sa, he⟩ := on_one hr hs hp hw
    obtain ⟨js, vs, e1, rfl, s0⟩ := list_ty hE.types hs.w (ha.1.trans hu) sa
    have ho : l.list?.map J.arr = some w := ho
    rw [e1] at ho; cases ho
    exact ⟨_, fn_ev hE hs.clear (by decide) (evl_cons he (not_dots he) evl_nil) (by show (Model.items _).map _ = _; rw [items_of]; rfl), .arr s0⟩
  · -- arrToList
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, ha, h⟩ := h
    obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs (by simpa only [Option.bind_eq_bind, Option.bind_eq_some_iff] using h) (by decide) hw
    obtain ⟨_, _, rfl, rfl, sa⟩ := args1 sv
    obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
    cases ho; exact ⟨_, hx _ rfl, ty_list hE.types hs.w ha s1 (ty_nil hE.types hs.w ha)⟩
  · cases h

/-- `!=`, `>=` and `>` are the opposites. -/
theorem unlike_does (hr : Good W R K M r) (hs : State W R c ρ σ) {o : Op} {es : List JE} {ws} (h : unlike r c o es = some (some x)) (hw : DEvs K ρ es ws) (ho : pyop o ws = some w) :
    ∃ b, w = .bool b ∧ Evals M σ x (.bool !b) := by
  rw [unlike.eq_def] at h
  split at h <;> try cases h
  all_goals rename_i a b; replace h := Option.some.inj h
  · two_nats; cases ho; exact ⟨_, rfl, hx _ rfl⟩
  · two_ints; cases ho; exact ⟨_, rfl, hx _ rfl⟩
  · two_strs; cases ho; exact ⟨_, rfl, hx _ rfl⟩
  · two_nats; cases ho; exact ⟨_, rfl, hx _ (by show some (Val.bool _) = _; rw [← decide_not]; exact congrArg (fun b => some (Val.bool b)) (decide_eq_decide.2 (by omega)))⟩
  · two_ints; cases ho; exact ⟨_, rfl, hx _ (by show some (Val.bool _) = _; rw [← decide_not]; exact congrArg (fun b => some (Val.bool b)) (decide_eq_decide.2 (by omega)))⟩
  · two_nats; cases ho; exact ⟨_, rfl, hx _ (by show some (Val.bool _) = _; rw [← decide_not]; exact congrArg (fun b => some (Val.bool b)) (decide_eq_decide.2 (by omega)))⟩
  · two_ints; cases ho; exact ⟨_, rfl, hx _ (by show some (Val.bool _) = _; rw [← decide_not]; exact congrArg (fun b => some (Val.bool b)) (decide_eq_decide.2 (by omega)))⟩

/-! ## What the host gives -/

theorem bad_ok (hE : Env' W R M) (hc : Clear R σ) {q : X} {what} (h : badHost t = some (q, what)) (hv : Same W t w v) : Evals M (("v", v) :: σ) q (.bool false) := by
  have hc' : Clear R (("v", v) :: σ) := fun y hy => by
    rw [look_cons_ne (by rintro rfl; exact hE.lambda hy)]; exact hc y hy
  have hx : Evals M (("v", v) :: σ) (.id "v") v := ev_var look_cons_eq (same_held hv)
  have isn : ∀ {t}, typeIs v t = true → isOf M v t = Dy.isA v t → Evals M (("v", v) :: σ) (.un "!" (.isA (.id "v") [t] none)) (.bool false) := fun {t} h h' =>
    ev_un (ev_is hx) (by rw [List.any_cons, List.any_nil, h']; show Model.unop _ (.bool (typeIs v t || false)) = _; rw [h]; rfl)
  unfold badHost at h; split at h <;> cases h
  · obtain ⟨n, rfl, rfl⟩ := same_nat hv
    exact ev_or (isn rfl rfl) (fun _ => ev_op ⟨by decide, by decide⟩ hx int_ev (by show some (Val.bool _) = _; simp)) (by simp)
  · obtain ⟨n, rfl, rfl⟩ := same_int hv; exact isn rfl rfl
  · obtain ⟨n, rfl, rfl⟩ := same_str hv; exact fn_ev hE hc' (by decide) (evl_cons hx (not_dots hx) evl_nil) rfl
  · obtain ⟨n, hn, rfl, rfl⟩ := same_chr hv; exact fn_ev hE hc' (by decide) (evl_cons hx (not_dots hx) evl_nil) (by exact congrArg (fun b => some (Val.bool !b)) (decide_eq_true ⟨Int.natCast_nonneg n, hn⟩))
  · rename_i k
    obtain ⟨n, hn, rfl, rfl⟩ := same_u hv
    have e : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
    refine ev_or (isn rfl rfl) (fun _ => ev_un (v := .bool true) (ev_and (t := true) (ev_op ⟨by decide, by decide⟩ int_ev hx (by show some (Val.bool _) = _; simp)) (fun _ => ev_op ⟨by decide, by decide⟩ hx (ev_int rfl) ?_) (by simp)) rfl) (by simp)
    exact congrArg (fun b => some (Val.bool b)) (decide_eq_true (by omega))
  · obtain ⟨b, _, rfl⟩ := same_bool hE.types hv; exact isn rfl rfl
theorem host_does (hE : Env' W R M) (hc : Clear R σ) {y k} (hy : σ.lookup y = some (.fn k)) (hx : EvalsL M σ xs vs) (h : M.host k vs = some v) (hv : Same W t w v) :
    Evals M σ (wr.host t (.id y) xs) v := by
  have h1 : Evals M σ (.call (.id y) xs) v := ev_call (withFn_none hx) hx (once h fun n => by unfold callId; rw [hy])
  show Evals M σ (match badHost t with | some (q, what) => _ | none => _) v
  split
  · rename_i q what hq
    exact ev_with h1 (us := [v]) rfl (maps_all (f := fun _ => .bool false) fun u hu => by cases hu with | head => exact bad_ok hE hc hq hv | tail _ h => cases h) rfl
  · exact h1

/-! ## All of it -/

theorem nodup_inj {α β} {g : α → β} : ∀ {l : List α} {a b}, (l.map g).Nodup → a ∈ l → b ∈ l → g a = g b → a = b
  | x :: l, a, b, hn, ha, hb, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.1 ha with e1 | ha' <;> rcases List.mem_cons.1 hb with e2 | hb'
    · rw [e1, e2]
    · subst e1; exact absurd h.symm (hn.1 _ hb')
    · subst e2; exact absurd h (hn.1 _ ha')
    · exact nodup_inj hn.2 ha' hb' h

theorem num_int {n} (h : Same W t (.num n) v) : v = .int n := by rcases same_num h rfl with rfl | ⟨_, rfl⟩ <;> rfl
theorem str_is {s} (h : Same W t (.str s) v) : v = .str s := by rcases same_word h rfl with rfl | ⟨_, rfl⟩ <;> rfl
theorem same_ev {n s : String} {no} (hx : Evals M σ x (.str n)) (hy : Evals M σ y (.str s)) : Evals M σ (.bin (if no then "!=" else "==") x y) (.bool (decide (n = s) ^^ no)) := by
  cases no
  · exact ev_op ⟨by decide, by decide⟩ hx hy (by simp; rfl)
  · exact ev_op ⟨by decide, by decide⟩ hx hy (by simp; rfl)
theorem gives_eq {α} {f g : Nat → Option α} {r} (h : Gives f r) (e : ∀ n, g n = f n) : Gives g r := by rwa [show g = f from funext e]
theorem made_ok (hE : Env' W R M) (hc : Clear R σ) {fs js} (h : Class W t f fs) (hx : EvalsL M σ xs vs) (hv : SameL W (fs.map (·.2)) js vs) :
    Evals M σ (.call (.id f) xs) (.data f ((fs.map (W.field ·.1)).zip vs)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hE.classes h hv
  exact ev_call (withFn_none hx) hx (gives_eq h4 fun n => by unfold callId; rw [hc _ h1]; dsimp only; rw [h2, h3]; rfl)
theorem part_field (h : c.w = W) (hk : d.kind ≠ .list) : part c d x f = .mem x (W.field f) := by subst h; exact ite_eq_right hk
theorem laws (hE : Env' W R M) (hC : CallOk W R K M) (hH : HostOk W M) : Laws wr W R K M where
  nat _ := rfl
  int _ := rfl
  yes hc := word_ev hE hc (by decide) rfl
  no hc := word_ev hE hc (by decide) rfl
  null hc := none_ev hE hc
  big _ := by
    show Evals M _ (int _) _; unfold int; split
    · exact ev_un (v := .int _) (ev_int rfl) (by show some (Val.int _) = _; congr 2; omega)
    · rename_i i h; exact ev_int (by show some (Val.int _) = _; congr 2; omega)
  chr _ _ := ev_int rfl
  u _ _ := ev_int rfl
  enum _ _ _ _ := ev_str
  cell _ _ _ _ _ hx _ hy _ := ev_tup (evl_cons hx (not_dots hx) (evl_cons hy (not_dots hy) evl_nil))
  made hc h hx hv := made_ok hE hc h hx hv
  pair _ _ hx := ev_tup hx
  nth _ hx hi := ev_index hx int_ev ((p_index _ _).trans hi)
  head _ _ hk hx := by rw [show wr.part = part from rfl, part, ite_eq_left hk]; exact ev_index hx (ev_int rfl) rfl
  tail _ _ hk hx := by rw [show wr.part = part from rfl, part, ite_eq_left hk]; exact ev_index hx (ev_int rfl) rfl
  part _ h _ hk _ _ hx hl := by rw [show wr.part = part from rfl, part_field h hk]; exact ev_field hx hl
  copy {σ c t d k ts x o v fs us xs ws vs} hc h hd hsh hct hx hv hn hus hxs hvs := by
    obtain ⟨k', ts', js, vs0, e, s0, e1, rfl⟩ := same_struct hE.types hv hd hsh
    rw [hct] at e; cases e; cases e1
    have F := W.fine hE.types hd
    have hk : d.kind ≠ .list := fun e => by have := (F.list e).1; rw [hsh] at this; cases this
    obtain ⟨js', vs', a, b, e⟩ := copied (g := W.field) (ps := part c d x) s0 (F.names k ts (by simp [hct])).2.1 (fun f u hm => news_ok hus hxs hvs (lookup_of_mem (F.names k ts (by simp [hct])).1 hm))
      (fun f u v hm hl => by rw [part_field h hk]; exact ev_field hx hl)
    exact ⟨_, made_ok hE hc (.struct hd hsh hct) a.list b, e ▸ .struct hd hsh hct b⟩
  cmp {σ o no t u x y z m n a b} _ h hx sa hy sb := by
    cases h; cases num_int sa; cases num_int sb
    refine ev_op (by cases o <;> cases no <;> exact ⟨by decide, by decide⟩) hx hy ?_
    have e1 : decide (n < m) = !decide (m ≤ n) := by rw [← decide_not]; exact decide_eq_decide.2 (by omega)
    have e2 : decide (n ≤ m) = !decide (m < n) := by rw [← decide_not]; exact decide_eq_decide.2 (by omega)
    cases o <;> cases no <;> refine congrArg (fun b => some (Val.bool b)) ?_ <;>
      simp only [Cmp.run, e1, e2, Bool.xor_false, Bool.xor_true, Int.ofNat_lt, Int.ofNat_le, Int.ofNat_inj, decide_not]
  same _ hx sa hy sb := by cases str_is sa; cases str_is sb; exact same_ev hx hy
  not _ := rfl
  is {t d k k' fs vs} hd hsh hl hk := by
    have F := W.fine hE.types hd
    have hk0 : k ∈ d.ctors.map (·.1) := mem_lookup hl
    have e : (W.ctor d k == W.ctor d k') = decide (k = k') := by
      by_cases e : k = k'
      · simp [e]
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk0; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hk
        simp only [e, decide_false, beq_eq_false_iff_ne]
        intro h; exact e (congrArg (·.1) (nodup_inj F.classes ha hb h))
    simp only [isOf]
    cases hcl : M.cls (W.ctor d k) with
    | none => simp only [Option.map_none, Option.getD_none]; show (_ || (W.ctor d k == W.ctor d k' && _)) = _; rw [show ∀ a b : Bool, (a || (a && b)) = a by decide, e]
    | some c => simp only [Option.map_some, Option.getD_some, hE.kinds hd hsh hk0 c hcl]; rw [e]; simp
  call h1 h2 h3 h4 := hC _ _ _ _ _ _ _ h1 h2 h3 h4
  host hc hy hx h hv := host_does hE hc hy hx h hv
  hosts := hH
  op hr hs ht h hw ho := op_does hE hr hs ht h hw ho
  unlike hr hs h hw ho := unlike_does hr hs h hw ho

/-! ## A chain of tests -/

theorem strs_ok : ∀ ns : List String, strs? (ns.map Val.str) = some ns
  | [] => rfl
  | n :: ns => by rw [List.map_cons, strs?, strs_ok ns]; rfl
theorem names_does (L : Laws wr W R K M) (hs : State W R c ρ σ) : ∀ {ns : List String} {ys}, ns.mapM (exStr wr c t) = some ys → Each M σ ys (ns.map Val.str)
  | [], _, h => by cases h; exact .nil
  | n :: ns, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys', h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨v, a, b⟩ := str_does L hs h1
    cases str_is b
    exact .cons a (names_does L hs h2)
theorem contains_one {s n : String} : [n].contains s = decide (s = n) := by
  by_cases h : s = n
  · subst h; simp
  · simp [h]
theorem any_is {α} {f : String → α} {p : α → Bool} {k : String} : ∀ {ns : List String}, (∀ n ∈ ns, p (f n) = decide (k = n)) → (ns.map f).any p = ns.contains k
  | [], _ => rfl
  | n :: ns, h => by
    rw [List.map_cons, List.any_cons, h n (.head _), any_is fun n hn => h n (.tail _ hn), List.contains_cons, Bool.beq_eq_decide_eq]
theorem among_does (hE : Env' W R M) (L : Laws wr W R K M) (hr : Good W R K M r) (hs : State W R c ρ σ) {ns s} (h : among r c wr e ns = some x) (hw : DEv K ρ e (.str s)) :
    Evals M σ x (.bool (ns.contains s)) := by
  unfold among at h; split at h
  · obtain ⟨v, a, b⟩ := hr hs h (.eqs (s := _) hw)
    obtain ⟨b', e1, rfl⟩ := same_bool hE.types b
    cases e1; rw [contains_one]; exact a
  · rename_i e _
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, d, hd, h⟩ := h
    split at h <;> cases h
    rename_i hu
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hu
    rw [hs.data] at hd
    cases hw with | mem hw ho =>
    obtain ⟨_, v, hv, sv⟩ := on_does hr hs hp hw
    obtain ⟨k, fs, _, _, hl, _, e, rfl, _⟩ := same_union hs.ok sv hd hu.1
    cases e; simp [List.lookup] at ho; subst ho
    have := ev_is (ts := ns.map (Cx.ctor c d)) hv
    have e : ∀ vs, (ns.map (Cx.ctor c d)).any (isOf M (.data (W.ctor d k) vs)) = ns.contains k := fun vs => by
      rw [show Cx.ctor c d = W.ctor d by rw [← hs.w]; rfl]
      exact any_is fun n hn => by
        obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 (hu.2 n hn)
        exact L.is hd hu.1 hl (mem_lookup hn)
    rw [e] at this; exact this
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, ys, hy, rfl⟩ := h
    obtain ⟨_, v, hv, sv⟩ := on_does hr hs hp hw
    cases str_is sv
    refine fn_ev hE hs.clear (by decide) (evl_cons hv (not_dots hv) (names_does L hs hy).list) ?_
    show (strs? _).map _ = _
    rw [strs_ok]; rfl
theorem switch_ok (hE : Env' W R M) (L : Laws wr W R K M) : SwitchOk how.switch W R K M := by
  intro r c k as d ss ρ σ s x hr h hs hk hx
  change chain r c wr k as d = some ss at h
  induction as generalizing ss with
  | nil => cases h; exact hx
  | cons a as ih =>
    obtain ⟨ns, b⟩ := a
    simp only [chain, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨q, hq, ss', h, rfl⟩ := h
    have hv := among_does hE L hr hs hq hk
    rw [chosen] at hx
    refine ss_one (st_if hv (no_named hv) ?_)
    split at hx <;> rename_i hc
    · rw [ite_eq_left hc]; exact hx
    · rw [ite_eq_right hc]; exact ih hx h
theorem how_ok (hE : Env' W R M) (L : Laws wr W R K M) : HowOk how W R K M := ⟨Parts.parted_ok, switch_ok hE L⟩
end Leanto.Backend.Python.Tree
