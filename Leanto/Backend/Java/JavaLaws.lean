import Leanto.Backend.Dyn.OpProof
import Leanto.Backend.Java.JavaModel
import Leanto.Backend.Java.JavaTree
/-!
# Java's way of writing is what Dyn/ExprProof.lean asks

`laws`: what JavaTree.lean writes gives, in the model, what the proved tree gives.
-/
namespace Leanto.Backend.Java.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn Leanto.Backend.Dyn.Tree Leanto.Backend.Java.Model
open Correctness.Runtime.Java
attribute [local instance] javaLang javaDy javaHold

/-- What is asked of the files' names: `R`, those that aren't variables. -/
structure Env0 (W : W) (R : String → Prop) (M : Module) : Prop where
  types : W.okTypes = true
  builtin : ∀ f, f ∈ builtins → R f ∧ M.fns.find? (·.name == f) = none
  noClass : ∀ f, f ∈ builtins → M.cls f = none
  /-- the classes of a union are kinds of its interface, which has another name than any of them -/
  kinds : ∀ {t d k}, W.data t = some d → d.shape = .union → k ∈ d.ctors.map (·.1) → W.ctor d k ≠ d.base ∧ ∃ c, M.cls (W.ctor d k) = some c ∧ c.kinds = [d.base]
/-- And of the files. -/
structure Env' (W : W) (R : String → Prop) (M : Module) : Prop extends Env0 W R M where
  /-- the classes: what they check of the values of the fields is so -/
  classes : ∀ {t f fs js vs}, Class W t f fs → SameL W (fs.map (·.2)) js vs → Gives (make · M f vs) (.data f ((fs.map (W.field ·.1)).zip vs))
  cons : ∀ {a b}, held a = some a → held b = some b → Gives (make · M "Rt.List" [a, b]) (cons a b)
  pair : ∀ {a b}, held a = some a → held b = some b → Gives (make · M "Rt.Pair" [a, b]) (pair [a, b])

variable [JHost] {W : W} {R : String → Prop} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Dyn.Env} {t u : Ty} {d : Data} {e : JE} {w j k : J} {v a b : Val} {x y : X} {f : String} {xs : List X} {vs : List Val}

omit [JHost] in
/-- An object of a union is of its own class alone. -/
theorem is_ctor (hE : Env0 W R M) (hd : W.data t = some d) (hsh : d.shape = .union) {k k' fs} (hk0 : k ∈ d.ctors.map (·.1)) (hk : k' ∈ d.ctors.map (·.1)) :
    isOf M (.data (W.ctor d k) fs) (W.ctor d k') = decide (k = k') := by
  have e := ctor_names (W.fine hE.types hd) hk0 hk
  obtain ⟨_, c, hc, h1⟩ := hE.kinds hd hsh hk0
  have h2 := (hE.kinds hd hsh hk).1
  simp only [isOf, hc, Option.map_some, Option.getD_some, h1, e]
  simp [h2]

/-! ## Functions of the runtime -/

section
omit [JHost]
theorem fn_ev (hE : Env' W R M) (hc : Clear R σ) (hf : f ∈ builtins) (h : EvalsL M σ xs vs) (hv : Model.fn f vs = some v) : Evals M σ (.call (.id f) xs) v :=
  ev_fn (withFn_none h) h (hc _ (hE.builtin f hf).1) (hE.builtin f hf).2 (hE.noClass f hf) hv
end

omit [JHost] in
/-- `null`, `true` and `false` -/
theorem word_ev (hE : Env' W R M) (hc : Clear R σ) (hf : f ∈ builtins) (hv : Model.global f = some v) : Evals M σ (.id f) v :=
  ev_name (hc _ (hE.builtin f hf).1) hv
omit [JHost] in
theorem none_ev (hE : Env' W R M) (hc : Clear R σ) : Evals M σ (.id "null") .nil := word_ev hE hc (by decide) rfl

/-! ## Operators -/

section
omit [JHost]
theorem int_ev {n : Nat} (h : n < 2 ^ 31) : Evals M σ (.int n) (.fix 32 n) := ev_int (ite_eq_left h)
theorem long_ev {n : Nat} (h : n < 2 ^ 64) : Evals M σ (.int n "L") (.fix 64 n) := ev_int (ite_eq_left h)
theorem ev_op {o : String} (ho : o ≠ "&&" ∧ o ≠ "||") (ha : Evals M σ x a) (hb : Evals M σ y b) (h : Model.binop o a b = some v) : Evals M σ (.bin o x y) v := ev_bin ho ha hb h
theorem dot_ev {m : String} (hm : m ≠ "with") (ha : Evals M σ x a) (hn : ∀ k, a ≠ .fn k) (h : Model.method a m [] = some v) : Evals M σ (dot x m) v :=
  ev_method hm ha evl_nil (by unfold callOn; split; exact absurd rfl (hn _); exact h)
theorem dot1_ev {m : String} (hm : m ≠ "with") (ha : Evals M σ x a) (hb : Evals M σ y b) (hn : ∀ k, a ≠ .fn k) (h : Model.method a m [b] = some v) : Evals M σ (dot x m [y]) v :=
  ev_method hm ha (evl_cons hb (not_dots hb) evl_nil) (by unfold callOn; split; exact absurd rfl (hn _); exact h)
/-- What a method without arguments gives, whatever its name. -/
theorem get_ev {m : String} (ha : Evals M σ x a) (hn : ∀ k, a ≠ .fn k) (h : Model.method a m [] = some v) : Evals M σ (dot x m) v :=
  (ha.bind (k := fun n v => (evals n M σ []).bind (callOn M v m)) (Gives.bind evl_nil (k := fun _ => callOn M a m) (.const (by unfold callOn; split; exact absurd rfl (hn _); exact h)))).succ fun _ => by
    unfold dot; rw [eval]
    · rfl
    · intros; contradiction
theorem widen_same (w n : Nat) : widen w w n = n := ite_eq_left rfl
/-- A number with no sign is itself with more bits. -/
theorem widen_ok {n : Nat} (h : n < 2 ^ 31) : widen 32 64 n = n := by
  unfold widen signed; rw [ite_eq_right (by decide), ite_eq_left h]; omega
theorem b_long {o : String} (ho : o ≠ ">>>") {a b : Nat} : Model.binop o (.fix 64 a) (.fix 64 b) = arith 64 o a b := by
  simp only [Model.binop, ho, ite_false, Nat.max_self, widen_same]
theorem b_int {o : String} (ho : o ≠ ">>>") {a b : Nat} : Model.binop o (.fix 32 a) (.fix 32 b) = arith 32 o a b := by
  simp only [Model.binop, ho, ite_false, Nat.max_self, widen_same]
theorem b_mix {o : String} (ho : o ≠ ">>>") {a b : Nat} (h : a < 2 ^ 31) : Model.binop o (.fix 32 a) (.fix 64 b) = arith 64 o a b := by
  simp only [Model.binop, ho, ite_false, show max 32 64 = 64 from rfl, widen_same, widen_ok h]
theorem b_mix' {o : String} (ho : o ≠ ">>>") {a b : Nat} (h : b < 2 ^ 31) : Model.binop o (.fix 64 a) (.fix 32 b) = arith 64 o a b := by
  simp only [Model.binop, ho, ite_false, show max 64 32 = 64 from rfl, widen_same, widen_ok h]
theorem width_le {w : Nat} (h : ToJS.width w = true) : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := by simpa [ToJS.width, or_assoc] using h
/-- The last bits of a `long`. -/
theorem low_ev {n : Nat} {w : Nat} (hw : ToJS.width w = true) (h : Evals M σ x (.fix 64 (n % 2 ^ 64))) : Evals M σ (low w x) (.fix 64 (n % 2 ^ w)) := by
  unfold low; split
  · rename_i e; subst e; exact h
  · refine ev_op ⟨by decide, by decide⟩ h (long_ev (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by rcases width_le hw with rfl | rfl | rfl | rfl <;> omega)))) ?_
    rw [b_long (by decide)]
    show some (Val.fix 64 ((n % 2 ^ 64) &&& (2 ^ w - 1))) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by rcases width_le hw with rfl | rfl | rfl | rfl <;> omega))]
/-- A number whose first bit isn't set is itself. -/
theorem signed_ok {w n : Nat} (h : n < 2 ^ (w - 1)) : signed w n = n := ite_eq_left h
theorem char_small {n : Nat} (h : n.isValidChar) : n < 2 ^ 31 := by rcases h with h | h <;> omega
theorem two64 (n : Nat) (w : Nat) (hw : ToJS.width w = true) (h : n < 2 ^ w) : n % 2 ^ 64 = n :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by rcases width_le hw with rfl | rfl | rfl | rfl <;> omega)))
end
theorem fn_does (hE : Env' W R M) (hr : Good W R K M r) (hs : State W R c ρ σ) {ts : List Ty} {es : List JE} {ws} (h : (do some (rt f (← all (r c) ts es))) = some x) (hf : "Rt." ++ f ∈ builtins) (hw : DEvs K ρ es ws) :
    ∃ vs, SameL W ts ws vs ∧ ∀ v, Model.fn ("Rt." ++ f) vs = some v → Evals M σ x v := by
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
theorem u_same {k n m : Nat} (h : n < 2 ^ k) (e : m = n) : Same W (.u k) (.num n) (.fix 64 m) := by subst e; exact .u h
theorem ofItems_eq (vs : List Val) (r) : Model.ofItems vs r = Dyn.Tree.ofItems vs r := rfl
theorem items_of : ∀ vs : List Val, Model.items (Dyn.Tree.ofItems vs) = some vs
  | [] => rfl
  | v :: vs => by show Model.items (Model.cons v (Dyn.Tree.ofItems vs)) = _; rw [Model.cons, Model.items, items_of vs]; rfl
theorem chars_of : ∀ {cs : List Nat}, (∀ a ∈ cs, Nat.isValidChar a) → chars? (cs.map Hold.chr) = some cs
  | [], _ => rfl
  | c :: cs, h => by
    show chars? (.fix 32 c :: cs.map Hold.chr) = _
    rw [chars?, ite_eq_left (h c (.head _)), chars_of fun a ha => h a (.tail _ ha)]; rfl
end

/-! ## The operations -/

theorem pos_ev {e : JE} {j} (h : positive e = true) (hw : DEv K ρ e j) : ∃ i, j = .big i ∧ 0 < i := by
  unfold positive at h; split at h
  · rename_i i nat
    simp only [decide_eq_true_eq] at h
    cases hw; cases nat
    · exact ⟨i, rfl, h⟩
    · exact ⟨i, congrArg J.big (show ((i.toNat : Nat) : Int) = i by omega), h⟩
  · cases h
theorem ofNat_does (hr : Good W R K M r) (hs : State W R c ρ σ) {k : Nat} (hk : ToJS.width k = true) {e : JE} {j} (h : exOfNat r c k e = some x) (hw : DEv K ρ e j) (ho : javaop (.uOfNat k) [j] = some w) :
    ∃ n : Nat, n < 2 ^ k ∧ w = .num n ∧ Evals M σ x (.fix 64 n) := by
  have lt : ∀ n : Nat, n % 2 ^ k < 2 ^ k := fun n => Nat.mod_lt _ (Nat.two_pow_pos k)
  have le : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by rcases width_le hk with rfl | rfl | rfl | rfl <;> omega)
  unfold exOfNat at h; split at h
  · rename_i m; cases h; cases hw
    have ho : some (J.num (((m.toNat : Nat) : Int) % 2 ^ k).toNat) = some w := ho
    cases ho
    exact ⟨_, lt _, congrArg J.num (low_bits _ _), long_ev (Nat.lt_of_lt_of_le (lt _) le)⟩
  · split at h
    · cases h
    rename_i hv
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    cases hw with | prim h1 h2 =>
    obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs hy h1
    obtain ⟨n, hn, rfl, rfl⟩ := same_u sa
    cases h2; simp only [javaop, Option.some.injEq] at ho; subst ho
    refine ⟨_, lt n, congrArg J.num (low_bits _ _), ?_⟩
    split <;> rename_i hb
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hb))]; exact ha
    · exact low_ev hk (by rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (Nat.not_lt.1 hv)))]; exact ha)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    cases hw with | prim h1 h2 =>
    obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs hy h1
    obtain ⟨n, hn, rfl, rfl⟩ := same_chr sa
    have hs := char_small hn
    cases h2; simp only [javaop, Option.some.injEq] at ho; subst ho
    refine ⟨_, lt n, congrArg J.num (low_bits _ _), ?_⟩
    split
    · rename_i hb
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hs (by decide : 2 ^ 31 ≤ 2 ^ 32)) (Nat.pow_le_pow_right (by decide) hb))]
      exact ev_cast ha (by show some (Val.fix 64 (widen 32 64 n)) = _; rw [widen_ok hs])
    · rename_i hb
      have h64 : k ≠ 64 := by omega
      unfold low; rw [ite_eq_right h64]
      refine ev_op ⟨by decide, by decide⟩ ha (long_ev (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos k) (by decide)) le)) ?_
      show Model.binop "&" (.fix 32 n) (.fix 64 _) = _
      rw [b_mix (by decide) hs]
      show some (Val.fix 64 (n &&& (2 ^ k - 1))) = _
      rw [Nat.and_two_pow_sub_one_eq_mod]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨_, ha, sa⟩ := hr hs hy hw
    obtain ⟨n, rfl, rfl⟩ := same_nat sa
    simp only [javaop, Option.some.injEq] at ho; subst ho
    refine ⟨_, lt n, congrArg J.num (low_bits _ _), low_ev hk (dot_ev (by decide) ha nofun ?_)⟩
    show some (Val.fix 64 (((n : Int) % 2 ^ 64).toNat)) = _
    rw [low_bits]
theorem by_does (hr : Good W R K M r) (hs : State W R c ρ σ) {k : Nat} (hk : ToJS.width k = true) {e : JE} {m : Nat} (h : exBy r c k e = some x) (hw : DEv K ρ e (.num m)) :
    ∃ v, (v = 32 ∨ v = 64) ∧ Evals M σ x (.fix v (m % k : Nat)) := by
  have hb : ∀ n, n % k < 2 ^ 31 := fun n => by have := width_le hk; have := Nat.mod_lt n (show 0 < k by omega); omega
  unfold exBy at h; split at h
  · split at h <;> cases h
    rename_i e; subst e
    generalize hj : J.num m = j at hw
    cases hw with | prim h1 h2 =>
    cases h1 with | cons h1 h3 =>
    cases h3; cases h1
    rename_i b v n
    have h2 : some (J.num (((n.toNat : Nat) : Int) % 2 ^ v).toNat) = some _ := h2
    cases h2; cases hj
    rw [low_bits]; exact ⟨_, .inl rfl, int_ev (hb _)⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨_, ha, sa⟩ := hr hs hy hw
    obtain ⟨n, _, e, rfl⟩ := same_u sa; cases e
    have hk' := width_le hk
    have h1 : k - 1 < 2 ^ 31 := by omega
    refine ⟨_, .inr rfl, ev_op ⟨by decide, by decide⟩ ha (int_ev h1) ?_⟩
    refine (b_mix' (by decide) h1).trans ?_
    show some (Val.fix 64 (m &&& (k - 1))) = _
    have : ∃ j, k = 2 ^ j := by rcases hk' with rfl | rfl | rfl | rfl; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩; exact ⟨6, rfl⟩
    obtain ⟨j, rfl⟩ := this
    rw [Nat.and_two_pow_sub_one_eq_mod]
/-- What `x.m(y)` gives, of two of one type. -/
theorem meth_does (hr : Good W R K M r) (hs : State W R c ρ σ) {m : String} (hm : m ≠ "with") {e1 e2 : JE} {ws} (h : meth r c m t e1 e2 = some x) (hw : DEvs K ρ [e1, e2] ws) :
    ∃ j k a b, ws = [j, k] ∧ Same W t j a ∧ Same W t k b ∧ ∀ v, (∀ k, a ≠ .fn k) → Model.method a m [b] = some v → Evals M σ x v := by
  simp only [meth, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 =>
  cases h3
  obtain ⟨a, ha, sa⟩ := hr hs hx h1
  obtain ⟨b, hb, sb⟩ := hr hs hy h2
  exact ⟨_, _, a, b, rfl, sa, sb, fun v hn hv => dot1_ev hm ha hb hn hv⟩
def cmpInt : Cmp → Int → Int → Bool
  | .eq, i, j => decide (i = j) | .lt, i, j => decide (i < j) | .le, i, j => decide (i ≤ j)
omit [JHost] in
theorem sign_big (i : Int) : ∃ n, Model.sign i = .fix 32 n ∧ signed 32 n = (if 0 < i then 1 else if i = 0 then 0 else -1) ∧ (n = 0 ↔ i = 0) := by
  unfold Model.sign; split
  · exact ⟨_, rfl, by decide, by omega⟩
  · split
    · exact ⟨_, rfl, by decide, by omega⟩
    · exact ⟨_, rfl, by decide, by omega⟩
omit [JHost] in
/-- What a comparison of a sign with 0 says. -/
theorem sign_ev {i : Int} {o : Cmp} {no : Bool} (h : Evals M σ x (Model.sign i)) : Evals M σ (.bin (sign o no) x (.int 0)) (.bool (cmpInt o i 0 ^^ no)) := by
  obtain ⟨n, e, e1, e2⟩ := sign_big i
  rw [e] at h
  refine ev_op (by cases o <;> cases no <;> exact ⟨by decide, by decide⟩) h (int_ev (by decide)) ?_
  rw [b_int (by cases o <;> cases no <;> decide)]
  have z : signed 32 0 = 0 := by decide
  cases o <;> cases no <;> simp only [Dyn.Tree.sign, cmpInt, arith, e1, z, Bool.xor_false, Bool.xor_true, Option.some.injEq, Val.bool.injEq, ← decide_not] <;>
    refine decide_eq_decide.2 ?_ <;> first | omega | (split <;> first | omega | (split <;> omega))
theorem zero_is {e : JE} {j} (h : zero e = true) (hw : DEv K ρ e j) : j = .big 0 := by
  unfold zero at h; split at h
  · rename_i nat; cases hw; cases nat <;> rfl
  · cases h
/-- Two whole numbers. -/
theorem big_does (hr : Good W R K M r) (hs : State W R c ρ σ) (ht : t = .nat ∨ t = .int) {o : Cmp} {no : Bool} {e1 e2 : JE} {ws} (h : bigCmp r c o no t e1 e2 = some x) (hw : DEvs K ρ [e1, e2] ws) :
    ∃ i j : Int, ws = [.big i, .big j] ∧ Evals M σ x (.bool (cmpInt o i j ^^ no)) := by
  have big : ∀ {j v}, Same W t j v → ∃ i, j = .big i ∧ v = .int i := fun {j v} h => by
    rcases ht with rfl | rfl
    · obtain ⟨n, a, b⟩ := same_nat h; exact ⟨n, a, b⟩
    · exact same_int h
  have hw0 := hw
  cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 =>
  cases h3
  unfold bigCmp at h
  split at h
  · rename_i hz; cases zero_is hz h2
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨_, ha, sa⟩ := hr hs hy h1
    obtain ⟨i, rfl, rfl⟩ := big sa
    have ha : Evals M σ (dot y "signum") (Model.sign i) := dot_ev (by decide) ha nofun rfl
    exact ⟨i, 0, rfl, sign_ev ha⟩
  · split at h
    · rename_i hz; cases zero_is hz h1
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨_, ha, sa⟩ := hr hs hy h2
      obtain ⟨j, rfl, rfl⟩ := big sa
      have ha : Evals M σ (dot y "signum") (Model.sign j) := dot_ev (m := "signum") (by decide) ha nofun rfl
      refine ⟨0, j, rfl, ?_⟩
      have go : ∀ (o' : Cmp) (no' b : Bool), (cmpInt o' j 0 ^^ no') = b → Evals M σ (.bin (sign o' no') (dot y "signum") (.int 0)) (.bool b) := by
        intro o' no' b e; rw [← e]; exact sign_ev ha
      cases o <;> cases no
      · refine go .le true _ ?_; simp only [cmpInt, Bool.xor_true, Bool.xor_false, ← decide_not]; exact decide_eq_decide.2 (by omega)
      · refine go .le false _ ?_; simp only [cmpInt, Bool.xor_true, Bool.xor_false, ← decide_not]; exact decide_eq_decide.2 (by omega)
      · refine go .lt true _ ?_; simp only [cmpInt, Bool.xor_true, Bool.xor_false, ← decide_not]; exact decide_eq_decide.2 (by omega)
      · refine go .lt false _ ?_; simp only [cmpInt, Bool.xor_true, Bool.xor_false, ← decide_not]; exact decide_eq_decide.2 (by omega)
      · refine go .eq false _ ?_; simp only [cmpInt, Bool.xor_false]; exact decide_eq_decide.2 (by omega)
      · refine go .eq true _ ?_; simp only [cmpInt, Bool.xor_true, ← decide_not]; exact decide_eq_decide.2 (by omega)
    · split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨y, hy, rfl⟩ := h
        obtain ⟨_, _, _, _, e, sa, sb, hx⟩ := meth_does hr hs (by decide) hy hw0
        obtain ⟨i, rfl, rfl⟩ := big sa; obtain ⟨j, rfl, rfl⟩ := big sb
        refine ⟨i, j, e, ?_⟩
        have hx := hx (.bool (decide (i = j))) nofun rfl
        cases no
        · simpa [orNot, cmpInt] using hx
        · simpa [orNot, cmpInt] using (ev_un (o := "!") hx rfl : Evals M σ (.un "!" y) (.bool !decide (i = j)))
      · rename_i ho
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨y, hy, rfl⟩ := h
        obtain ⟨_, _, _, _, e, sa, sb, hx⟩ := meth_does hr hs (by decide) hy hw0
        obtain ⟨i, rfl, rfl⟩ := big sa; obtain ⟨j, rfl, rfl⟩ := big sb
        refine ⟨i, j, e, ?_⟩
        have hx := sign_ev (o := o) (no := no) (hx (Model.sign (i - j)) nofun rfl)
        have e1 : decide (i - j < 0) = decide (i < j) := decide_eq_decide.2 (by omega)
        have e2 : decide (i - j ≤ 0) = decide (i ≤ j) := decide_eq_decide.2 (by omega)
        cases o
        · simpa only [cmpInt, e1] using hx
        · simpa only [cmpInt, e2] using hx
        · exact absurd rfl ho
set_option hygiene false in
macro "meth_nats" : tactic => `(tactic| (obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := meth_does hr hs (by decide) h hw; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb))
set_option hygiene false in
macro "meth_ints" : tactic => `(tactic| (obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := meth_does hr hs (by decide) h hw; obtain ⟨n, rfl, rfl⟩ := same_int sa; obtain ⟨m, rfl, rfl⟩ := same_int sb))
set_option hygiene false in
macro "fn_nats" : tactic => `(tactic| (obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw; obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb))
set_option hygiene false in
macro "fn_ints" : tactic => `(tactic| (obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw; obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_int sa; obtain ⟨m, rfl, rfl⟩ := same_int sb))
/-- What the arithmetic of 64 bits gives, of which the last bits are taken. -/
theorem u_two (hr : Good W R K M r) (hs : State W R c ρ σ) {o : String} (ho : o ≠ "&&" ∧ o ≠ "||") (ho' : o ≠ ">>>") {k : Nat} {e1 e2 : JE} {ws} (h : two r c o (.u k) e1 e2 = some x) (hw : DEvs K ρ [e1, e2] ws) :
    ∃ n m, ws = [.num n, .num m] ∧ n < 2 ^ k ∧ m < 2 ^ k ∧ ∀ v, arith 64 o n m = some v → Evals M σ x v := by
  obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ho h hw
  obtain ⟨n, hn, rfl, rfl⟩ := same_u sa; obtain ⟨m, hm, rfl, rfl⟩ := same_u sb
  exact ⟨n, m, rfl, hn, hm, fun v h => hx _ ((b_long ho').trans h)⟩
theorem op_does (hE : Env' W R M) (hr : Good W R K M r) (hs : State W R c ρ σ) {o : Op} {es : List JE} {ws} (ht : loose (.prim o es) = true ∨ ty c (.prim o es) = some t) (h : op r c t o es = some x)
    (hw : DEvs K ρ es ws) (ho : javaop o ws = some w) : ∃ v, Evals M σ x v ∧ Same W t w v := by
  rw [op.eq_def] at h; dsimp only at h
  split at h
  · cases ty_is rfl ht rfl; meth_nats; cases ho; exact ⟨_, hx _ nofun rfl, nat_same (by omega)⟩
  · cases ty_is rfl ht rfl; meth_ints; cases ho; exact ⟨_, hx _ nofun rfl, .int⟩
  · cases ty_is rfl ht rfl; meth_nats; cases ho; exact ⟨_, hx _ nofun rfl, nat_same (Int.mul_nonneg (by omega) (by omega))⟩
  · cases ty_is rfl ht rfl; meth_ints; cases ho; exact ⟨_, hx _ nofun rfl, .int⟩
  · cases ty_is rfl ht rfl; meth_ints; cases ho; exact ⟨_, hx _ nofun rfl, .int⟩
  · cases ty_is rfl ht rfl; fn_nats; cases ho; exact ⟨_, hx _ rfl, by rw [natSub_correct]; exact .nat⟩
  · cases ty_is rfl ht rfl; fn_nats; cases ho; exact ⟨_, hx _ (ite_eq_left ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩), by rw [natDiv_correct]; exact .nat⟩
  · cases ty_is rfl ht rfl; fn_nats; cases ho; exact ⟨_, hx _ (ite_eq_left ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩), by rw [natMod_correct]; exact .nat⟩
  · cases ty_is rfl ht rfl; fn_ints; cases ho; exact ⟨_, hx _ rfl, .int⟩
  · -- intMod
    cases ty_is rfl ht rfl
    split at h
    · rename_i hp
      have hp := fun {j} => pos_ev (K := K) (ρ := ρ) (j := j) hp
      meth_ints
      cases hw with | cons _ h2 => cases h2 with | cons h2 _ =>
      obtain ⟨i, e, hi⟩ := hp h2; cases e
      cases ho
      exact ⟨_, hx _ nofun (show (if 0 < m then some (Val.int (n % m)) else none) = _ from ite_eq_left hi), by rw [intMod_correct]; exact .int⟩
    · fn_ints; cases ho; exact ⟨_, hx _ rfl, .int⟩
  iterate 6
    · cases ty_is rfl ht rfl; obtain ⟨i, j, rfl, hx⟩ := big_does hr hs (by simp) h hw; cases ho; exact ⟨_, by simpa [cmpInt] using hx, .bool⟩
  · -- strEq
    cases ty_is rfl ht rfl; obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := meth_does hr hs (by decide) h hw; obtain ⟨n, rfl, rfl⟩ := same_str sa; obtain ⟨m, rfl, rfl⟩ := same_str sb
    cases ho; exact ⟨_, hx _ nofun rfl, .bool⟩
  · -- strLt
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
    obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_str sa; obtain ⟨m, rfl, rfl⟩ := same_str sb
    cases ho; exact ⟨_, hx _ rfl, .bool⟩
  · -- strAppend
    cases ty_is rfl ht rfl; obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, rfl, rfl⟩ := same_str sa; obtain ⟨m, rfl, rfl⟩ := same_str sb
    cases ho; exact ⟨_, hx _ rfl, .str⟩
  · -- intOfNat
    cases ty_is rfl ht rfl; obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs h hw
    obtain ⟨n, rfl, rfl⟩ := same_nat sa; cases ho; exact ⟨_, ha, .int⟩
  · -- charToNat
    cases ty_is rfl ht rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, h, rfl⟩ := h
    obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs h hw
    obtain ⟨n, hn, rfl, rfl⟩ := same_chr sa; cases ho
    exact ⟨_, fn_ev hE hs.clear (by decide) (evl_cons ha (not_dots ha) evl_nil) (show some (Val.int (signed 32 n)) = _ by rw [signed_ok (char_small hn)]), .nat⟩
  · -- uToNat
    rename_i k _
    split at h
    · cases h
    rename_i h64
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, h, rfl⟩ := h
    obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs h hw
    obtain ⟨n, hn, rfl, rfl⟩ := same_u sa; cases ho
    cases ty_is rfl ht rfl
    split
    · exact ⟨_, fn_ev hE hs.clear (by decide) (evl_cons ha (not_dots ha) evl_nil) rfl, .nat⟩
    · rename_i hk
      have hk : k < 64 := by omega
      exact ⟨_, fn_ev hE hs.clear (by decide) (evl_cons ha (not_dots ha) evl_nil) (show some (Val.int (signed 64 n)) = _ by
        rw [signed_ok (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))]), .nat⟩
  · -- intToNat
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
    obtain ⟨_, _, rfl, rfl, sa⟩ := args1 sv; obtain ⟨n, rfl, rfl⟩ := same_int sa
    cases ho; exact ⟨_, hx _ rfl, nat_same (by split <;> omega)⟩
  · -- uOfNat
    cases ty_is rfl ht rfl
    split at h
    · rename_i hk
      cases hw with | cons h1 h2 =>
      cases h2
      obtain ⟨n, hn, rfl, hx⟩ := ofNat_does hr hs hk h h1 ho; exact ⟨_, hx, .u hn⟩
    · cases h
  iterate 3
    · rename_i k _ _
      cases ty_is rfl ht rfl
      split at h <;> try (cases h; done)
      rename_i hk
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨y, h, rfl⟩ := h
      obtain ⟨n, m, rfl, hn, hm, hx⟩ := u_two hr hs ⟨by decide, by decide⟩ (by decide) h hw
      cases ho
      first
        | exact ⟨_, low_ev hk (hx _ rfl), .u (Nat.mod_lt _ (Nat.two_pow_pos k))⟩
        | -- (what is taken away can be more)
          (have pw : (0 : Int) < 2 ^ k := by have := Nat.two_pow_pos k; have e : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
                                             omega
           have e : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
           have hd : (2 : Int) ^ k ∣ 2 ^ 64 := by rcases width_le hk with rfl | rfl | rfl | rfl <;> decide
           have key : ((n : Int) - m) % 2 ^ k = ((((n : Int) - m) % 2 ^ 64).toNat % 2 ^ k : Nat) := by
             have h1 := Int.emod_nonneg ((n : Int) - m) (show (2 : Int) ^ 64 ≠ 0 by decide)
             rw [Int.natCast_emod, Int.toNat_of_nonneg h1, e, Int.emod_emod_of_dvd _ hd]
           have lt := Int.emod_lt_of_pos ((n : Int) - m) (show (0 : Int) < 2 ^ 64 by decide)
           have h0 := Int.emod_nonneg ((n : Int) - m) (show (2 : Int) ^ 64 ≠ 0 by decide)
           refine ⟨_, low_ev hk (n := (((n : Int) - m) % 2 ^ 64).toNat) (by rw [Nat.mod_eq_of_lt (by omega)]; exact hx _ rfl), ?_⟩
           rw [key, Int.toNat_natCast]; exact .u (Nat.mod_lt _ (Nat.two_pow_pos k)))
  · -- uXor
    cases ty_is rfl ht rfl
    obtain ⟨n, m, rfl, hn, hm, hx⟩ := u_two hr hs ⟨by decide, by decide⟩ (by decide) h hw
    cases ho; exact ⟨_, hx _ rfl, .u (Nat.xor_lt_two_pow hn hm)⟩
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
      obtain ⟨v, hv, hb⟩ := by_does hr hs hk hy h2
      refine ⟨_, ev_op ⟨by decide, by decide⟩ ha hb rfl, u_same (shr_lt _ hn) ?_⟩
      have := width_le hk
      rw [Nat.mod_eq_of_lt (a := m % _) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))]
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
    cases ty_is rfl ht rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, h, rfl⟩ := h
    obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs h hw
    obtain ⟨n, rfl, rfl⟩ := same_nat sa
    cases ho; exact ⟨_, dot_ev (by decide) ha nofun (show (if (0 : Int) ≤ (n : Int) then some (Val.str (Nat.repr (Int.toNat n))) else none) = _ from ite_eq_left (by omega)), .str⟩
  · -- charOfNat
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
    obtain ⟨_, _, rfl, rfl, sa⟩ := args1 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa
    cases ho; exact ⟨_, hx _ (ite_eq_left (by omega)), .chr (by rw [charOfNat_eq]; exact valid_char _)⟩
  · -- arrEmpty
    cases ty_is rfl ht rfl; cases h; cases hw; cases ho; exact ⟨_, fn_ev hE hs.clear (by decide) evl_nil rfl, .arr .nil⟩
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
    cases ho; exact ⟨_, ev_field he rfl, by rw [sv.length]; exact .nat⟩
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
    unfold exAt at hy; split at hy
    · split at hy <;> cases hy
      rename_i i hi
      cases h2
      have ho : js[(((i.toNat : Nat) : Int)).toNat]? = some w := ho
      obtain ⟨v, h1, h2⟩ := sv.get ho
      have hi' : i.toNat < 2 ^ 31 := by omega
      exact ⟨v, ev_index he (int_ev hi') ((ite_eq_left hi').trans h1), h2⟩
    · obtain ⟨_, hi, si⟩ := hr hs hy h2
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
      obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
      obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv
      obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
      obtain ⟨js', vs', rfl, rfl, s2⟩ := same_arr sb
      cases ho; exact ⟨_, hx _ rfl, .arr (s1.append s2)⟩
    · cases h
  · -- arrSlice
    split at h
    · rename_i ha; obtain ⟨u, ha⟩ := Option.isSome_iff_exists.1 ha
      cases arr_of ha
      obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
      obtain ⟨_, _, _, _, _, _, rfl, rfl, sa, sb, sc⟩ := args3 sv
      obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
      obtain ⟨n, rfl, rfl⟩ := same_nat sb
      obtain ⟨m, rfl, rfl⟩ := same_nat sc
      cases ho
      exact ⟨_, hx _ (ite_eq_left ⟨by omega, by omega⟩), .arr ((s1.drop n).take (m - n))⟩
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
    obtain ⟨u, hu, h⟩ := h
    cases arr_of hu
    split at h <;> try cases h
    rename_i ha
    obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs (by simpa only [Option.bind_eq_bind, Option.bind_eq_some_iff] using h) (by decide) hw
    obtain ⟨l, _, rfl, rfl, sa⟩ := args1 sv
    obtain ⟨js, vs, e1, rfl, s0⟩ := list_ty hE.types hs.w ha sa
    have ho : l.list?.map J.arr = some w := ho
    rw [e1] at ho; cases ho
    exact ⟨_, hx _ (by show (Model.items _).map _ = _; rw [items_of]; rfl), .arr s0⟩
  · -- arrToList
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, ha, h⟩ := h
    obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs (by simpa only [Option.bind_eq_bind, Option.bind_eq_some_iff] using h) (by decide) hw
    obtain ⟨_, _, rfl, rfl, sa⟩ := args1 sv
    obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
    cases ho; exact ⟨_, hx _ rfl, ty_list hE.types hs.w ha s1 (ty_nil hE.types hs.w ha)⟩
  · cases h

/-- `!=`, `>=` and `>` are the opposites. -/
theorem unlike_does (hr : Good W R K M r) (hs : State W R c ρ σ) {o : Op} {es : List JE} {ws} (h : unlike r c o es = some (some x)) (hw : DEvs K ρ es ws) (ho : javaop o ws = some w) :
    ∃ b, w = .bool b ∧ Evals M σ x (.bool !b) := by
  rw [unlike.eq_def] at h
  split at h <;> try cases h
  all_goals
    replace h := Option.some.inj h
    obtain ⟨i, j, rfl, hx⟩ := big_does hr hs (by simp) h hw
    cases ho
    exact ⟨_, rfl, by simpa [cmpInt] using hx⟩

/-! ## What the host gives -/

/-- What isn't a variable: the values that have a name, and the functions of Rt.java. -/
def Free (σ : Dyn.Env) : Prop := ∀ f ∈ builtins, σ.lookup f = none
omit [JHost] in
theorem free_v (h : Free σ) : Free (("v", v) :: σ) := fun f hf => by
  rw [look_cons_ne (by rintro rfl; revert hf; decide)]; exact h f hf
omit [JHost] in
theorem fn_free (hE : Env0 W R M) (hc : Free σ) (hf : f ∈ builtins) (h : EvalsL M σ xs vs) (hv : Model.fn f vs = some v) : Evals M σ (.call (.id f) xs) v :=
  ev_fn (withFn_none h) h (hc f hf) (hE.builtin f hf).2 (hE.noClass f hf) hv
omit [JHost] in
theorem free_hv (h : Free σ) : Free (("hv", v) :: σ) := fun f hf => by
  rw [look_cons_ne (by rintro rfl; revert hf; decide)]; exact h f hf

omit [JHost] in
/-- What is no value of `t` is said of no value of it. -/
theorem badHost_no (hE : Env0 W R M) (hc : Free σ) {q p} (hy : σ.lookup "hv" = some v) (h : badHost t = some (q, p)) (hv : Same W t w v) : Evals M σ q (.bool false) := by
  have hh : held v = some v := same_held hv
  have hx : Evals M σ (.id "hv") v := ev_var hy hh
  have args : EvalsL M σ [.id "hv"] [v] := evl_cons hx (not_dots hx) evl_nil
  have ok : ∀ {f}, f ∈ builtins → Model.fn f [v] = some (.bool false) → Evals M σ (.call (.id f) [.id "hv"]) (.bool false) := fun hf h => fn_free hE hc hf args h
  unfold badHost at h; dsimp only at h; split at h <;> try cases h
  · obtain ⟨n, rfl, rfl⟩ := same_nat hv; exact ok (by decide) (by show some (Val.bool _) = _; simp)
  · obtain ⟨n, rfl, rfl⟩ := same_int hv; exact ev_null hx
  · obtain ⟨n, rfl, rfl⟩ := same_str hv; exact ok (by decide) rfl
  · obtain ⟨n, hn, rfl, rfl⟩ := same_chr hv; exact ok (by decide) (by show some (Val.bool _) = _; simp [hn])
  · rename_i k
    obtain ⟨n, hn, rfl, rfl⟩ := same_u hv
    split at h
    · cases h; exact ev_null hx
    · rename_i hk
      by_cases hk' : ToJS.width k = true
      case neg => rw [ite_eq_left (by simpa using hk')] at h; cases h
      rw [ite_eq_right (by simpa using hk')] at h; cases h
      have h64 := width_le hk'
      refine ev_or (ev_null hx) (fun _ => ?_) nofun
      refine ev_op ⟨by decide, by decide⟩ (ev_op (v := .fix 64 (n >>> (k % 64))) ⟨by decide, by decide⟩ hx (int_ev (n := k) (by omega)) rfl) (int_ev (n := 0) (by decide)) ?_
      show Model.binop "!=" (.fix 64 (n >>> (k % 64))) (.fix 32 0) = _
      rw [b_mix' (by decide) (by decide), Nat.mod_eq_of_lt (by omega : k < 64), Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn]; rfl
  · obtain ⟨b, _, rfl⟩ := same_bool hE.types hv; exact ev_null hx
omit [JHost] in
theorem host_does (hE : Env' W R M) (hc : Clear R σ) {y k} (hy : σ.lookup y = some (.fn k)) (hx : EvalsL M σ xs vs) (h : M.host k vs = some v) (hv : Same W t w v) :
    Evals M σ (wr.host t (.id y) xs) v := by
  have h1 : Evals M σ (dot (.id y) "apply" xs) v := ev_method (by decide) (ev_var hy rfl) hx h
  show Evals M σ (match badHost t with | some (q, what) => _ | none => _) v
  split
  · rename_i q what hq
    have hf : Free σ := fun f hf => hc f (hE.builtin f hf).1
    have hb : Evals M (("hv", v) :: σ) q (.bool false) := badHost_no hE.toEnv0 (free_hv hf) look_cons_eq hq hv
    exact ev_with (us := [v]) (rs := [.bool false]) h1 rfl (maps_all (f := fun _ => .bool false) fun u hu => by cases hu with | head => exact hb | tail _ h => cases h) rfl
  · exact h1

/-! ## All of it -/

omit [JHost] in
/-- Two of one type are held as strings, or as symbols, which are one where they are. -/
theorem strs_are (hW : W.okTypes = true) {a b : String} {v u} (h : Same W t (.str a) v) (h' : Same W t (.str b) u) :
    ∃ x y : String, (v = .str x ∧ u = .str y ∨ v = .sym x ∧ u = .sym y) ∧ (x = y ↔ a = b) := by
  rcases same_strs hW h h' with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl, i⟩
  · exact ⟨_, _, .inl ⟨rfl, rfl⟩, .rfl⟩
  · exact ⟨_, _, .inr ⟨rfl, rfl⟩, i, congrArg _⟩
omit [JHost] in
theorem made_ok (hE : Env' W R M) {fs js} (h : Class W t f fs) (hx : EvalsL M σ xs vs) (hv : SameL W (fs.map (·.2)) js vs) :
    Evals M σ (.new f xs) (.data f ((fs.map (W.field ·.1)).zip vs)) := ev_new hx (hE.classes h hv)
omit [JHost] in
theorem dot_field {f : String} (hx : Evals M σ x (.data cl fs)) (hl : fs.lookup f = some v) (hf : f ≠ "with") : Evals M σ (dot x f) v := dot_ev hf hx nofun hl
omit [JHost] in
theorem cast_cls {u : String} {fs} : Model.cast u (.data u fs) = some (.data u fs) := by
  unfold Model.cast; split <;> simp_all
omit [JHost] in
/-- What `there` is asked of. -/
theorem there_ok (hW : W.okTypes = true) (h : (prim t).isSome = true) (hv : Same W t w v) : Model.cast "there" v = some v := by
  unfold prim at h; split at h
  · obtain ⟨n, _, rfl, rfl⟩ := same_u hv; rfl
  · obtain ⟨n, _, rfl, rfl⟩ := same_chr hv; rfl
  · obtain ⟨b, _, rfl⟩ := same_bool hW hv; rfl
  · cases h
omit [JHost] in
theorem box_ok (hW : W.okTypes = true) {p b} (h : prim t = some (p, b)) (hv : Same W t w v) : Model.cast b v = some v ∧ Model.cast p v = some v := by
  unfold prim at h; split at h <;> cases h
  · obtain ⟨n, _, rfl, rfl⟩ := same_u hv; exact ⟨rfl, rfl⟩
  · obtain ⟨n, _, rfl, rfl⟩ := same_chr hv; exact ⟨rfl, rfl⟩
  · obtain ⟨b, _, rfl⟩ := same_bool hW hv; exact ⟨rfl, rfl⟩
omit [JHost] in
theorem opt_box (hW : W.okTypes = true) {u p b d n k f} (hd : W.data t = some d) (hs : d.shape = .opt) (hc : d.ctors = [n, (k, [(f, u)])]) (h : prim u = some (p, b)) (hv : Same W t w v) : Model.cast b v = some v := by
  rcases same_opt hW hv hd hs hc with ⟨_, rfl⟩ | ⟨_, h'⟩
  · unfold prim at h; split at h <;> cases h <;> rfl
  · exact (box_ok hW h h').1
omit [JHost] in
theorem num_held {n : Nat} (h : Same W t w v) (e : w = .num n) : n.isValidChar ∧ v = .fix 32 n ∨ v = .fix 64 n := by
  revert e
  refine Same.rec (motive_1 := fun _ w v _ => w = .num n → n.isValidChar ∧ v = .fix 32 n ∨ v = .fix 64 n) (motive_2 := fun _ _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trivial (by intros; trivial) h
  all_goals intros
  all_goals first
    | contradiction
    | (rename_i ih e; exact ih e)
    | (rename_i h e; cases e; exact .inl ⟨h, rfl⟩)
    | (rename_i e; cases e; exact .inr rfl)
omit [JHost] in
/-- How a number is held. -/
theorem num_fix {n : Nat} (hv : Same W t (.num n) v) : ∃ k, (k = 32 ∧ n < 2 ^ 31 ∨ k = 64) ∧ v = .fix k n := by
  rcases num_held hv rfl with ⟨h, rfl⟩ | rfl
  · exact ⟨_, .inl ⟨rfl, char_small h⟩, rfl⟩
  · exact ⟨_, .inr rfl, rfl⟩
omit [JHost] in
/-- A number that Java compares as one without a sign. -/
theorem unsigned_ok {n : Nat} (h : unsigned t x = true) (hx : Evals M σ x v) (hv : Same W t (.num n) v) : ∃ k, (k = 32 ∧ n < 2 ^ 31 ∨ k = 64 ∧ n < 2 ^ 63) ∧ v = .fix k n := by
  unfold unsigned at h; split at h
  · rename_i m s
    have h := of_decide_eq_true h
    have hi : Model.int m s = some v := by
      obtain ⟨N, hN⟩ := hx; have := hN (N + 1) (by omega); dsimp only at this; rwa [eval] at this
    obtain ⟨k, hk, rfl⟩ := num_fix hv
    unfold Model.int at hi
    split at hi
    · cases hi
      exact ⟨_, .inl ⟨rfl, h⟩, rfl⟩
    · split at hi
      · rw [ite_eq_left (by omega)] at hi; cases hi
        exact ⟨_, .inr ⟨rfl, by omega⟩, rfl⟩
      · split at hi <;> cases hi
  · obtain ⟨_, hn, e, rfl⟩ := same_chr hv; cases e
    exact ⟨_, .inl ⟨rfl, char_small hn⟩, rfl⟩
  · rename_i w _
    have h := of_decide_eq_true h
    obtain ⟨_, hn, e, rfl⟩ := same_u hv; cases e
    exact ⟨_, .inr ⟨rfl, Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))⟩, rfl⟩
  · cases h
omit [JHost] in
theorem num_cmp {o : Cmp} {no : Bool} {k l n m : Nat} (hn : k = 32 ∧ n < 2 ^ 31 ∨ k = 64 ∧ n < 2 ^ 63) (hm : l = 32 ∧ m < 2 ^ 31 ∨ l = 64 ∧ m < 2 ^ 63) :
    Model.binop (sign o no) (.fix k n) (.fix l m) = some (.bool (o.run n m ^^ no)) := by
  have e1 : decide (n < m) = !decide (m ≤ n) := by rw [← decide_not]; exact decide_eq_decide.2 (by omega)
  have e2 : decide (n ≤ m) = !decide (m < n) := by rw [← decide_not]; exact decide_eq_decide.2 (by omega)
  have go : ∀ {w}, n < 2 ^ (w - 1) → m < 2 ^ (w - 1) → arith w (sign o no) n m = some (.bool (o.run n m ^^ no)) := fun h1 h2 => by
    cases o <;> cases no <;> simp only [Dyn.Tree.sign, arith, signed_ok h1, signed_ok h2, Cmp.run, Bool.xor_false, Bool.xor_true, e1, e2, Int.ofNat_lt, Int.ofNat_le, Bool.not_not]
  have ne : sign o no ≠ ">>>" := by cases o <;> cases no <;> decide
  rcases hn with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;> rcases hm with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · rw [b_int ne]; exact go hn hm
  · rw [b_mix ne hn]; exact go (by omega) hm
  · rw [b_mix' ne hm]; exact go hn (by omega)
  · rw [b_long ne]; exact go hn hm
omit [JHost] in
theorem num_eq {no : Bool} {k l n m : Nat} (hn : k = 32 ∧ n < 2 ^ 31 ∨ k = 64) (hm : l = 32 ∧ m < 2 ^ 31 ∨ l = 64) :
    Model.binop (sign .eq no) (.fix k n) (.fix l m) = some (.bool (Cmp.eq.run n m ^^ no)) := by
  have go : ∀ {w}, arith w (sign .eq no) n m = some (.bool (Cmp.eq.run n m ^^ no)) := by
    cases no <;> simp [Dyn.Tree.sign, arith, Cmp.run]
  have ne : sign .eq no ≠ ">>>" := by cases no <;> decide
  rcases hn with ⟨rfl, hn⟩ | rfl <;> rcases hm with ⟨rfl, hm⟩ | rfl
  · rw [b_int ne]; exact go
  · rw [b_mix ne hn]; exact go
  · rw [b_mix' ne hm]; exact go
  · rw [b_long ne]; exact go
theorem laws (hE : Env' W R M) (hC : CallOk W R K M) (hH : HostOk W M) : Laws wr W R K M where
  nat _ := rfl
  int _ := rfl
  yes hc := word_ev hE hc (by decide) rfl
  no hc := word_ev hE hc (by decide) rfl
  null hc := none_ev hE hc
  big {_ _ i} _ := by
    show Evals M _ (if i < 0 then _ else _) _; split
    · exact ev_un (v := .int _) (ev_int rfl) (by show some (Val.int _) = _; congr 2; omega)
    · exact ev_int (by show some (Val.int _) = _; congr 2; omega)
  chr _ h := int_ev (char_small h)
  u _ hw h := long_ev (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by have := width_le hw; omega)))
  enum _ _ _ _ := ev_sym
  cell _ _ _ _ _ hx sx hy sy := ev_new (evl_cons hx (not_dots hx) (evl_cons hy (not_dots hy) evl_nil)) (hE.cons (same_held sx) (same_held sy))
  made _ h hx hv := made_ok hE h hx hv
  pair {_ _ vs} _ hl hh hx := by
    match vs, hl with
    | [a, b], _ => exact ev_new hx (hE.pair (hh a (.head _)) (hh b (.tail _ (.head _))))
  nth {_ _ vs i _} _ hl hx hi := by
    match vs, hl, i with
    | [a, b], _, 0 => cases hi; exact dot_ev (by decide) hx nofun rfl
    | [a, b], _, 1 => cases hi; exact dot_ev (by decide) hx nofun rfl
    | [a, b], _, n + 2 => cases hi
  head _ _ hk hx := ev_eq (ite_eq_left hk) (dot_ev (by decide) hx nofun rfl)
  tail _ _ hk hx := ev_eq (ite_eq_left hk) (dot_ev (by decide) hx nofun rfl)
  part {σ c t d e x f u cl fs vs v} _ h hd hk hcl hf hx hl hn := by
    subst h
    refine ev_eq (ite_eq_right hk) ?_
    have hm : Model.method (.data cl ((fs.map (c.w.field ·.1)).zip vs)) (c.field f) [] = some v := hl
    split
    · rename_i hu
      split
      · rename_i k _ e
        refine get_ev (ev_cast hx ?_) (fun _ e => by cases e) hm
        rw [hn hu _ _ e]; exact cast_cls
      · exact get_ev hx (fun _ e => by cases e) hm
    · exact get_ev hx (fun _ e => by cases e) hm
  copy {σ c t d k ts x o v fs us xs ws vs} hc h hd hsh hct hx hv hn hus hxs hvs := by
    obtain ⟨k', ts', js, vs0, e, s0, e1, rfl⟩ := same_struct hE.types hv hd hsh
    rw [hct] at e; cases e; cases e1
    have F := W.fine hE.types hd
    have hk : d.kind ≠ .list := fun e => by have := (F.list e).1; rw [hsh] at this; cases this
    obtain ⟨js', vs', a, b, e⟩ := copied (g := W.field) (ps := fun f => dot x (c.field f)) s0 (F.names k ts (by simp [hct])).2.1 (fun f u hm => news_ok hus hxs hvs (lookup_of_mem (F.names k ts (by simp [hct])).1 hm))
      (fun f u v hm hl => by subst h; exact get_ev hx nofun hl)
    exact ⟨_, made_ok hE (.struct hd hsh hct) a.list b, e ▸ .struct hd hsh hct b⟩
  cmp {σ o no t u x y z m n a b} _ h hx sa hy sb := by
    unfold wr at h; dsimp only at h; split at h <;> cases h
    rename_i hc
    have op : sign o no ≠ "&&" ∧ sign o no ≠ "||" := by cases o <;> cases no <;> exact ⟨by decide, by decide⟩
    rcases hc with rfl | hc
    · obtain ⟨_, h1, rfl⟩ := num_fix sa
      obtain ⟨_, h2, rfl⟩ := num_fix sb
      exact ev_op op hx hy (num_eq h1 h2)
    · obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 hc
      obtain ⟨_, h1, rfl⟩ := unsigned_ok c1 hx sa
      obtain ⟨_, h2, rfl⟩ := unsigned_ok c2 hy sb
      exact ev_op op hx hy (num_cmp h1 h2)
  same {_ no _ _ _ _ _ _ _} _ ht hx sa hy sb := by
    show Evals M _ (if _ then _ else _) _
    split
    · rename_i e; subst e
      obtain ⟨_, e, rfl⟩ := same_str sa; cases e
      obtain ⟨_, e, rfl⟩ := same_str sb; cases e
      have := dot1_ev (m := "equals") (by decide) hx hy nofun rfl
      cases no
      · simpa [orNot] using this
      · simpa [orNot] using (ev_un (o := "!") this rfl)
    · rename_i ne
      obtain ⟨a', b', h, e⟩ := strs_are hE.types sa sb
      rw [← decide_eq_decide.2 e]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨d, hd, he⟩ := ht.resolve_left ne
        cases sa with
        | some h1 h2 => rw [hd] at h1; cases h1; rw [he] at h2; cases h2
        | str => exact absurd rfl ne
      · cases no <;> exact ev_op ⟨by decide, by decide⟩ hx hy (by simp; rfl)
  cond {σ c t a b q x y tt w v} _ hw hq h sv := by
    subst hw
    show Evals M _ (cond c t a b q x y) _
    unfold cond; split
    · rename_i hp; exact ev_cast (ev_cond hq h) (there_ok hE.types hp sv)
    · split
      · rename_i p box hi
        split
        · exact ev_cond hq h
        · obtain ⟨u, hu, hp⟩ := Option.bind_eq_some_iff.1 hi
          have sd : ∀ {e : JE} {x : X}, Evals M σ x v → Evals M σ (side box e x) v := fun h => by
            unfold side; split
            · exact h
            · refine ev_cast h ?_
              unfold Cx.inner at hu
              obtain ⟨d, hd, hu⟩ := Option.bind_eq_some_iff.1 hu
              split at hu <;> cases hu
              rename_i hs hc
              exact opt_box hE.types hd hs hc hp sv
          refine ev_cond hq ?_
          cases tt; exact sd h; exact sd h
      · exact ev_cond hq h
  not _ := rfl
  is hd hsh hl hk := is_ctor hE.toEnv0 hd hsh (mem_lookup hl) hk
  call h1 h2 h3 h4 := hC _ _ _ _ _ _ _ h1 h2 h3 h4
  host hc hy hx h hv := host_does hE hc hy hx h hv
  hosts := hH
  op hr hs ht h hw ho := op_does hE hr hs ht h hw ho
  unlike hr hs h hw ho := unlike_does hr hs h hw ho

/-! ## The case that a value takes -/

omit [JHost] in
theorem case_cls {n} : isCase M v (.cls n) = isOf M v n := rfl
omit [JHost] in
/-- The label of a case is the constant that it is for. -/
theorem label_ok (hs : State W R c ρ σ) {n y d} (hd : W.data t = some d) (h : exStr wr c t n = some y) : ∃ v, Dy.label y = some v ∧ Same W t (.str n) v := by
  unfold exStr at h; split at h
  · cases hd
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    split at h <;> cases h
    rename_i he
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at he
    obtain ⟨he, fs, hl⟩ := he
    rw [hs.data] at hd
    exact ⟨.sym (W.word n), by rw [show c.word = W.word by rw [← hs.w]; rfl]; rfl, .enum hd he (mem_lookup hl)⟩
omit [JHost] in
theorem case_ok {v s} {label : String → Option X} (hl : ∀ n y, label n = some y → isCase M v y = decide (s = n)) {d : List S} : ∀ {as : List Arm} {cs : List (List X × Option String × List S)},
    as.mapM (fun (ns, b) => do some (← ns.mapM label, (none : Option String), b)) = some cs → caseOf M v cs (some d) = some (none, chosen s d as)
  | [], _, h => by cases h; rfl
  | (ns, b) :: as, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨_, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨cs, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨ys, h3, e⟩ := Option.bind_eq_some_iff.1 h1
    cases e
    have : ∀ {ns : List String} {ys}, ns.mapM label = some ys → ys.any (isCase M v) = ns.contains s := by
      intro ns
      induction ns with
      | nil => intro _ h; cases h; rfl
      | cons n ns ih =>
        intro _ h
        rw [List.mapM_cons] at h
        obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ys, h2, h⟩ := Option.bind_eq_some_iff.1 h
        cases h; rw [List.any_cons, hl _ _ h1, ih h2, List.contains_cons, Bool.beq_eq_decide_eq]
    rw [caseOf, this h3, chosen]; split
    · rfl
    · exact case_ok hl h2
/-- What the first of `L` that is for `k` does. -/
def pick (k : String) (e : List S) : List (String × List S) → List S
  | [] => e | (n, b) :: L => if k = n then b else pick k e L
omit [JHost] in
theorem pick_flat {k e} : ∀ {as : List Arm}, pick k e (as.flatMap fun (ns, b) => ns.map (·, b)) = chosen k e as
  | [] => rfl
  | (ns, b) :: as => by
    rw [List.flatMap_cons, chosen]
    induction ns with
    | nil => simpa using pick_flat (as := as)
    | cons n ns ih =>
      simp only [List.map_cons, List.cons_append, pick, List.contains_cons]
      by_cases h : k = n
      · simp [h]
      · simpa [h] using ih
omit [JHost] in
theorem pick_more {k n e} : ∀ {L : List (String × List S)}, pick k e (L ++ [(n, e)]) = pick k e L
  | [] => by simp [pick]
  | (m, b) :: L => by simp only [List.cons_append, pick, pick_more (L := L)]
omit [JHost] in
theorem tag_ok {v k} {g : String → String} {e : List S} {d} : ∀ {L : List (String × List S)}, (∀ p ∈ L, isOf M v (g p.1) = decide (k = p.1)) → (d = some e ∨ k ∈ L.map (·.1)) →
    caseOf M v (L.map fun (n, b) => ([.cls (g n)], none, b)) d = some (none, pick k e L)
  | [], _, h => by rcases h with rfl | h; rfl; cases h
  | (n, b) :: L, h, hd => by
    have h1 := h _ (.head _)
    simp only [List.map_cons, caseOf, List.any_cons, List.any_nil, Bool.or_false, case_cls, h1, pick, decide_eq_true_eq]
    split
    · rfl
    · rename_i ne
      exact tag_ok (fun p hp => h p (.tail _ hp)) (hd.imp id fun h => by simpa [ne] using h)
theorem switch_ok (_hE : Env' W R M) (L : Laws wr W R K M) : SwitchOk how.switch W R K M := by
  intro r c k as e ss ρ σ s x hr h hs hk hx
  unfold how at h; dsimp only at h; split at h
  · cases h; exact hx
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, d, hd, h⟩ := h
    split at h
    · cases h
    rename_i hu; have hu : d.shape = .union := by simpa using hu
    obtain ⟨⟨cs, e'⟩, hc, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [hs.data] at hd
    cases hk with | mem hw ho =>
    obtain ⟨_, v, hv, sv⟩ := on_does hr hs hp hw
    obtain ⟨k, fs, _, _, hl, _, e1, rfl, _⟩ := same_union hs.ok sv hd hu
    cases e1; simp [List.lookup] at ho; subst ho
    refine ss_one (st_switch (ev_cast hv rfl) (y := none) (b := chosen k e as) ?_ hx)
    unfold tagCases at hc; dsimp only at hc
    split at hc
    · cases hc
    rename_i all
    have all : ∀ p ∈ as.flatMap (fun (ns, b) => ns.map (·, b)), (d.ctors.lookup p.1).isSome = true := by
      have h : (as.flatMap (fun (ns, b) => ns.map (·, b))).all (fun (n, _) => (d.ctors.lookup n).isSome) = true := by simpa only [Bool.not_eq_true', Bool.not_eq_false] using all
      exact List.all_eq_true.1 h
    have hg : ∀ n, (d.ctors.lookup n).isSome = true → ∀ vs, isOf M (.data (W.ctor d k) vs) (c.ctor d n) = decide (k = n) := fun n hn vs => by
      obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 hn
      rw [show Cx.ctor c d = W.ctor d by rw [← hs.w]; rfl]
      exact L.is hd hu hl (mem_lookup hn)
    have hkm : k ∈ d.ctors.map (·.1) := mem_lookup hl
    split at hc
    · rename_i hf; cases hc
      rw [← pick_flat]
      refine tag_ok (fun p hp => hg _ (all p hp) _) (.inr ?_)
      have := List.filter_eq_nil_iff.1 hf k hkm
      simpa using this
    · rename_i n hf; cases hc
      have hn : n ∈ d.ctors.map (·.1) := (List.mem_filter.1 (hf ▸ List.mem_singleton.2 rfl)).1
      rw [← pick_flat, ← pick_more (n := n)]
      have := fun vs => tag_ok (M := M) (v := .data (W.ctor d k) vs) (g := c.ctor d) (d := none) (e := e) (k := k) (L := as.flatMap (fun (ns, b) => ns.map (·, b)) ++ [(n, e)]) (fun p hp => hg _ (by
        rcases List.mem_append.1 hp with h | h
        · exact all p h
        · cases List.mem_singleton.1 h
          obtain ⟨a, ha, e⟩ := List.mem_map.1 hn
          exact Option.isSome_iff_exists.2 ⟨a.2, lookup_of_mem (W.fine hs.ok hd).ctors (by rw [← e]; exact ha)⟩) _) (.inr (by
        by_cases h : k ∈ (as.flatMap (fun (ns, b) => ns.map (·, b))).map (·.1)
        · simp only [List.map_append, List.mem_append]; exact .inl h
        · have : k ∈ (d.ctors.map (·.1)).filter fun n => !((as.flatMap (fun (ns, b) => ns.map (·, b))).map (·.1)).contains n := List.mem_filter.2 ⟨hkm, by simpa using h⟩
          rw [hf] at this; cases List.mem_singleton.1 this; simp))
      simpa only [List.map_append, List.map_cons, List.map_nil] using this _
    · cases hc
      rw [← pick_flat]
      exact tag_ok (fun p hp => hg _ (all p hp) _) (.inl rfl)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨q, hq, rfl⟩ := h
    have hv := bool_does hr hs hq (.eqs (s := _) hk)
    rw [chosen, contains_one] at hx
    refine ss_one (st_if hv (no_named hv) ?_)
    simpa only [chosen, decide_eq_true_eq] using hx
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨t, y⟩, hp, d, hd, h⟩ := h
    split at h
    · cases h
    obtain ⟨cs, hc, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [hs.data] at hd
    obtain ⟨_, v, hv, sv⟩ := on_does hr hs hp hk
    have nn : Model.cast "there" v = some v := by
      rcases strs_are hs.ok sv sv with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩ <;> rfl
    refine ss_one (st_switch (ev_cast hv nn) (case_ok (fun n y hy => ?_) hc) hx)
    obtain ⟨u, h1, su⟩ := label_ok hs hd hy
    obtain ⟨a, b, h2, e⟩ := strs_are hs.ok sv su
    rw [← decide_eq_decide.2 e]
    simp only [isCase, h1]
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
theorem how_ok (hE : Env' W R M) (L : Laws wr W R K M) : HowOk how W R K M where
  before := { nil := fun _ => rfl, ok := fun h => by cases h }
  switch := switch_ok hE L
  given {_ t _ _ _} h hv := by
    show Evals M _ (given t _) _; unfold given; split
    · exact h
    split
    · rename_i hp; exact ev_cast h (box_ok hE.types hp hv).2
    · exact h
end Leanto.Backend.Java.Tree
