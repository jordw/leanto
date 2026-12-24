import Leanto.Backend.Dyn.OpProof
import Leanto.Backend.Ruby.RbModel
import Leanto.Backend.Ruby.RbTree
/-!
# Ruby's way of writing is what Dyn/ExprProof.lean asks

`laws`: what RbTree.lean writes gives, in the model, what the proved tree gives.
-/
namespace Leanto.Backend.Ruby.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn Leanto.Backend.Dyn.Tree Leanto.Backend.Ruby.Model
open Correctness.Runtime.Ruby
attribute [local instance] rbLang rbDy rbHold

/-- What is asked of the files' names: `R`, those that aren't variables. -/
structure Env0 (W : W) (R : String → Prop) (M : Module) : Prop where
  types : W.okTypes = true
  builtin : ∀ f, f ∈ builtins → R f ∧ M.fns.find? (·.name == f) = none
  noClass : ∀ f, f ∈ builtins → M.cls f = none
  /-- the classes of a union are kinds of its module, which has another name than any of them -/
  kinds : ∀ {t d k}, W.data t = some d → d.shape = .union → k ∈ d.ctors.map (·.1) → W.ctor d k ≠ d.base ∧ ∃ c, M.cls (W.ctor d k) = some c ∧ c.kinds = [d.base]
/-- And of the files. -/
structure Env' (W : W) (R : String → Prop) (M : Module) : Prop extends Env0 W R M where
  /-- the classes: what they check of the values of the fields is so -/
  classes : ∀ {t f fs js vs}, Class W t f fs → SameL W (fs.map (·.2)) js vs → Gives (make · M f vs) (.data f ((fs.map (W.field ·.1)).zip vs))
  cons : ∀ {a b}, held a = some a → held b = some b → Gives (make · M "Rt::Cons" [a, b]) (cons a b)
  /-- those that have one constructor, and a field, have the method `with` -/
  copies : ∀ {t d k ts}, W.data t = some d → d.shape = .struct → d.ctors = [(k, ts)] → ts ≠ [] → ∃ c, M.cls d.base = some c ∧ c.copies = true ∧ c.params = ts.map (W.field ·.1)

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
theorem fn_ev (hE : Env' W R M) (hc : Clear R σ) (hf : f ∈ builtins) (h : EvalsL M σ xs vs) (hv : Model.fn (isOf M) f vs = some v) : Evals M σ (.call (.id f) xs) v :=
  ev_fn (withFn_none h) h (hc _ (hE.builtin f hf).1) (hE.builtin f hf).2 (hE.noClass f hf) hv
end

omit [JHost] in
/-- `nil`, `true` and `false` -/
theorem word_ev (hE : Env' W R M) (hc : Clear R σ) (hf : f ∈ builtins) (hv : Model.global f = some v) : Evals M σ (.id f) v :=
  ev_name (hc _ (hE.builtin f hf).1) hv
omit [JHost] in
theorem none_ev (hE : Env' W R M) (hc : Clear R σ) : Evals M σ (.id "nil") .nil := word_ev hE hc (by decide) rfl

/-! ## Operators -/

section
omit [JHost]
theorem b_and {a b : Int} : Model.binop "&" (.int a) (.int b) = if isMask b then some (.int (HostRbBitAnd a b)) else none := rfl
theorem b_xor {a b : Int} : Model.binop "^" (.int a) (.int b) = if 0 ≤ a ∧ 0 ≤ b then some (.int (a.toNat ^^^ b.toNat : Nat)) else none := rfl
theorem b_shr {a b : Int} : Model.binop ">>" (.int a) (.int b) = if 0 ≤ a ∧ 0 ≤ b then some (.int (a.toNat >>> b.toNat : Nat)) else none := rfl
theorem b_div {a b : Int} (h : b ≠ 0) : Model.binop "/" (.int a) (.int b) = some (.int (HostRbFloorDiv a b)) := ite_eq_right h
theorem b_mod {a b : Int} (h : b ≠ 0) : Model.binop "%" (.int a) (.int b) = some (.int (HostRbFloorMod a b)) := ite_eq_right h
theorem p_index (vs : List Val) (n : Nat) : Model.index (.tup vs) (.int n) = vs[n]? := ite_eq_left (by omega)
theorem mask_ok (w : Nat) : isMask ((2 ^ w - 1 : Nat) : Int) = true := by
  have h : 0 < 2 ^ w := Nat.two_pow_pos w
  simp only [isMask, decide_eq_true_eq]
  rw [show (((2 ^ w - 1 : Nat) : Int) + 1).toNat = 2 ^ w by omega, Nat.log2_two_pow]
  have : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  omega
theorem mask_and (w : Nat) (i : Int) : HostRbBitAnd i ((2 ^ w - 1 : Nat) : Int) = i % 2 ^ w := by
  have h : 0 < 2 ^ w := Nat.two_pow_pos w
  have : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  unfold HostRbBitAnd; rw [show ((2 ^ w - 1 : Nat) : Int) + 1 = 2 ^ w by omega]
theorem int_ev {n : Nat} : Evals M σ (.int n) (.int n) := ev_int rfl
theorem low_ev {i : Int} (h : Evals M σ x (.int i)) (w) : Evals M σ (low w x) (.int (i % 2 ^ w)) :=
  ev_bin ⟨by decide, by decide⟩ h int_ev (by show Model.binop _ _ _ = _; simp only [Model.binop, mask_ok, ite_true, mask_and])
theorem ev_op {o : String} (ho : o ≠ "&&" ∧ o ≠ "||") (ha : Evals M σ x a) (hb : Evals M σ y b) (h : Model.binop o a b = some v) : Evals M σ (.bin o x y) v := ev_bin ho ha hb h
end
theorem fn_does (hE : Env' W R M) (hr : Good W R K M r) (hs : State W R c ρ σ) {ts : List Ty} {es : List JE} {ws} (h : (do some (rt f (← all (r c) ts es))) = some x) (hf : "Rt." ++ f ∈ builtins) (hw : DEvs K ρ es ws) :
    ∃ vs, SameL W ts ws vs ∧ ∀ v, Model.fn (isOf M) ("Rt." ++ f) vs = some v → Evals M σ x v := by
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
theorem ofItems_eq (vs : List Val) (r) : Model.ofItems vs r = Dyn.Tree.ofItems vs r := rfl
theorem items_of : ∀ vs : List Val, Model.items (Dyn.Tree.ofItems vs) = some vs
  | [] => rfl
  | v :: vs => by show Model.items (Model.cons v (Dyn.Tree.ofItems vs)) = _; rw [Model.cons, Model.items, items_of vs]; rfl
theorem chars_of : ∀ {cs : List Nat}, (∀ a ∈ cs, Nat.isValidChar a) → chars? (cs.map Hold.chr) = some cs
  | [], _ => rfl
  | c :: cs, h => by
    show chars? (.int c :: cs.map Hold.chr) = _
    rw [chars?, ite_eq_left ⟨by omega, by simpa using h c (.head _)⟩, chars_of fun a ha => h a (.tail _ ha)]; rfl
end

/-! ## The operations -/

theorem pos_ev (_hr : Good W R K M r) (_hs : State W R c ρ σ) {e : JE} {j} (h : positive e = true) (hw : DEv K ρ e j) : ∃ i, j = .big i ∧ 0 < i := by
  unfold positive at h; split at h
  · rename_i i nat
    simp only [decide_eq_true_eq] at h
    cases hw; cases nat
    · exact ⟨i, rfl, h⟩
    · exact ⟨i, congrArg J.big (show ((i.toNat : Nat) : Int) = i by omega), h⟩
  · cases h
theorem ofNat_does (hr : Good W R K M r) (hs : State W R c ρ σ) {k : Nat} {e : JE} {j} (h : exOfNat r c k e = some x) (hw : DEv K ρ e j) (ho : rbop (.uOfNat k) [j] = some w) :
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
    have ho : some (J.num (HostRbBitAnd ((m.toNat : Nat) : Int) (2 ^ k - 1)).toNat) = some w := ho
    cases ho
    exact ⟨_, lt _, congrArg J.num (low_bits _ _), int_ev⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    cases hw with | prim h1 h2 =>
    obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs hy h1
    obtain ⟨n, hn, rfl, rfl⟩ := same_u sa
    cases h2; simp only [rbop, Option.some.injEq] at ho; subst ho
    exact ⟨_, lt n, congrArg J.num (low_bits _ _), fit hn ha⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    cases hw with | prim h1 h2 =>
    obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs hy h1
    obtain ⟨n, hn, rfl, rfl⟩ := same_chr sa
    cases h2; simp only [rbop, Option.some.injEq] at ho; subst ho
    exact ⟨_, lt n, congrArg J.num (low_bits _ _), fit (b := 32) (by rcases hn with h | h <;> omega) ha⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨_, ha, sa⟩ := hr hs hy hw
    obtain ⟨n, rfl, rfl⟩ := same_nat sa
    simp only [rbop, Option.some.injEq] at ho; subst ho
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
    have h2 : some (J.num (HostRbBitAnd ((n.toNat : Nat) : Int) (2 ^ v - 1)).toNat) = some _ := h2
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
    rw [ite_eq_left e, HostRbBitAnd, h1]; simp
set_option hygiene false in
macro "two_nats" : tactic => `(tactic| (obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb))
set_option hygiene false in
macro "two_ints" : tactic => `(tactic| (obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, rfl, rfl⟩ := same_int sa; obtain ⟨m, rfl, rfl⟩ := same_int sb))
set_option hygiene false in
macro "two_strs" : tactic => `(tactic| (obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, rfl, rfl⟩ := same_str sa; obtain ⟨m, rfl, rfl⟩ := same_str sb))
theorem op_does (hE : Env' W R M) (hr : Good W R K M r) (hs : State W R c ρ σ) {o : Op} {es : List JE} {ws} (ht : loose (.prim o es) = true ∨ ty c (.prim o es) = some t) (h : op r c t o es = some x)
    (hw : DEvs K ρ es ws) (ho : rbop o ws = some w) : ∃ v, Evals M σ x v ∧ Same W t w v := by
  rw [op.eq_def] at h; dsimp only at h
  split at h
  · cases ty_is rfl ht rfl; two_nats; cases ho; exact ⟨_, hx _ rfl, nat_same (by omega)⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ rfl, .int⟩
  · cases ty_is rfl ht rfl; two_nats; cases ho; exact ⟨_, hx _ rfl, nat_same (Int.mul_nonneg (by omega) (by omega))⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ rfl, .int⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ rfl, .int⟩
  · cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
    obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb
    cases ho; exact ⟨_, hx _ rfl, by rw [rb_nat_sub_eq]; exact .nat⟩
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
      have := rb_nat_div_eq n m; unfold rb_nat_div at this ⊢; rw [ite_eq_right (by omega)] at this ⊢; rw [this]; exact .nat
    · obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
      obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb
      cases ho; exact ⟨_, hx _ rfl, by rw [rb_nat_div_eq]; exact .nat⟩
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
      have := rb_nat_mod_eq n m; unfold rb_nat_mod at this ⊢; rw [ite_eq_right (by omega)] at this ⊢; rw [this]; exact .nat
    · obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
      obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb
      cases ho; exact ⟨_, hx _ rfl, by rw [rb_nat_mod_eq]; exact .nat⟩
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
      rw [rb_int_div_eq, HostRbFloorDiv, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; exact .int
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
      rw [rb_int_mod_eq, HostRbFloorMod, Int.fmod_eq_emod_of_nonneg _ (by omega)]; exact .int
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
    cases ho; exact ⟨_, hx _ rfl, nat_same (by split <;> omega)⟩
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
    cases ty_is rfl ht rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, h, rfl⟩ := h
    obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs h hw
    obtain ⟨n, rfl, rfl⟩ := same_nat sa
    cases ho; exact ⟨_, ev_field ha (show (if "to_s" = "to_s" ∧ (0 : Int) ≤ (n : Int) then some (Val.str (Nat.repr (Int.toNat n))) else none) = _ from ite_eq_left ⟨rfl, by omega⟩), .str⟩
  · -- charOfNat
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fn_does hE hr hs h (by decide) hw
    obtain ⟨_, _, rfl, rfl, sa⟩ := args1 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa
    cases ho; exact ⟨_, hx _ (ite_eq_left (by omega)), .chr (by rw [rb_char_of_nat_eq]; exact valid_char _)⟩
  · -- arrEmpty
    cases ty_is rfl ht rfl; cases h; cases hw; cases ho; exact ⟨_, ev_arr evl_nil, .arr .nil⟩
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
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, ha, y, hy, z, hz, rfl⟩ := h
    cases arr_of ha
    cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 =>
    cases h3
    obtain ⟨_, e1, sa⟩ := hr hs hy h1
    obtain ⟨_, e2, sb⟩ := hr hs hz h2
    obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
    cases ho; exact ⟨_, ev_arr (evl_dots e1 (evl_cons e2 (not_dots e2) evl_nil)), .arr (s1.append (.cons sb .nil))⟩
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
theorem unlike_does (hr : Good W R K M r) (hs : State W R c ρ σ) {o : Op} {es : List JE} {ws} (h : unlike r c o es = some (some x)) (hw : DEvs K ρ es ws) (ho : rbop o ws = some w) :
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

/-- What isn't a variable: the values that have a name, and the functions of rt.rb. -/
def Free (σ : Dyn.Env) : Prop := ∀ f ∈ builtins, σ.lookup f = none
omit [JHost] in
theorem free_v (h : Free σ) : Free (("v", v) :: σ) := fun f hf => by
  rw [look_cons_ne (by rintro rfl; revert hf; decide)]; exact h f hf
omit [JHost] in
theorem fn_free (hE : Env0 W R M) (hc : Free σ) (hf : f ∈ builtins) (h : EvalsL M σ xs vs) (hv : Model.fn (isOf M) f vs = some v) : Evals M σ (.call (.id f) xs) v :=
  ev_fn (withFn_none h) h (hc f hf) (hE.builtin f hf).2 (hE.noClass f hf) hv
omit [JHost] in
theorem pass_ok {b} (h : b = true) : pass b v = some v := ite_eq_left h
omit [JHost] in
/-- A check gives what it is given. -/
theorem one_ok (hE : Env0 W R M) (hc : Free σ) {q : X} {p} (h : checkOne p x t = some q) (hx : Evals M σ x v) (hv : Same W t w v) : Evals M σ q v := by
  have args : EvalsL M σ [x, .str p] [v, .str p] := evl_cons hx (not_dots hx) (evl_cons ev_str nofun evl_nil)
  unfold checkOne at h; split at h <;> cases h
  · obtain ⟨n, rfl, rfl⟩ := same_nat hv; exact fn_free hE hc (by decide) args (pass_ok (decide_eq_true (Int.natCast_nonneg n)))
  · obtain ⟨n, rfl, rfl⟩ := same_int hv; exact fn_free hE hc (by decide) args rfl
  · obtain ⟨n, rfl, rfl⟩ := same_str hv; exact fn_free hE hc (by decide) args rfl
  · obtain ⟨n, hn, rfl, rfl⟩ := same_chr hv; exact fn_free hE hc (by decide) args (pass_ok (decide_eq_true ⟨Int.natCast_nonneg n, hn⟩))
  · obtain ⟨n, hn, rfl, rfl⟩ := same_u hv
    exact fn_free hE hc (by decide) (evl_cons hx (not_dots hx) (evl_cons int_ev nofun (evl_cons ev_str nofun evl_nil))) (pass_ok (decide_eq_true ⟨Int.natCast_nonneg n, Int.natCast_nonneg _, hn⟩))
  · obtain ⟨b, _, rfl⟩ := same_bool hE.types hv; exact fn_free hE hc (by decide) args rfl
omit [JHost] in
theorem host_does (hE : Env' W R M) (hc : Clear R σ) {y k} (hy : σ.lookup y = some (.fn k)) (hx : EvalsL M σ xs vs) (h : M.host k vs = some v) (hv : Same W t w v) :
    Evals M σ (wr.host t (.id y) xs) v := by
  have h1 : Evals M σ (.call (.mem (.id y) "call") xs) v := ev_method (by decide) (ev_var hy rfl) hx h
  show Evals M σ ((checkOne _ _ t).getD _) v
  cases hq : checkOne "a callback's result" (X.call (.mem (.id y) "call") xs) t with
  | none => exact h1
  | some q => exact one_ok hE.toEnv0 (fun f hf => hc f (hE.builtin f hf).1) hq h1 hv

/-! ## Copies -/

/-- What `new` has for the field `f`, in both, if it has any. -/
def News (W : Dyn.W) (nv : List (String × Val)) (nw : List (String × J)) (f : String) (u : Ty) : Prop :=
  nv.lookup (W.field f) = none ∧ nw.lookup f = none ∨ ∃ w v, nv.lookup (W.field f) = some v ∧ nw.lookup f = some w ∧ Same W u w v
omit [JHost] in
theorem newer {ts : List (String × Ty)} (hn : (ts.map (W.field ·.1)).Nodup) : ∀ {fs : List String} {us ws vs}, fs.mapM (List.lookup · ts) = some us → SameL W us ws vs →
    ∀ {f u}, ts.lookup f = some u → News W ((fs.map W.field).zip vs) (fs.zip ws) f u
  | [], _, _, _, _, _, _, _, _ => .inl ⟨rfl, rfl⟩
  | g :: fs, us, ws, vs, h, hs, f, u, hf => by
    rw [List.mapM_cons] at h
    obtain ⟨u0, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨us', h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    cases hs with | cons s1 s2 =>
    simp only [News, List.map_cons, List.zip_cons_cons]
    by_cases e : f = g
    · subst e; rw [hf] at h1; cases h1
      exact .inr ⟨_, _, look_cons_eq, look_cons_eq, s1⟩
    · rw [look_cons_ne e, look_cons_ne fun e' => e (congrArg (·.1) (nodup_inj hn (lookup_mem hf) (lookup_mem h1) e'))]
      exact newer hn h2 s2 hf
omit [JHost] in
theorem renewed_ok {nv nw fs0} : ∀ {ts : List (String × Ty)} {js vs}, SameL W (ts.map (·.2)) js vs → (ts.map (W.field ·.1)).Nodup → (∀ f u, (f, u) ∈ ts → News W nv nw f u) →
    (∀ f u v, (f, u) ∈ ts → ((ts.map (W.field ·.1)).zip vs).lookup (W.field f) = some v → fs0.lookup (W.field f) = some v) →
    ∃ js' vs', renewed (ts.map (W.field ·.1)) fs0 nv = some vs' ∧ SameL W (ts.map (·.2)) js' vs' ∧ override ((ts.map (·.1)).zip js) nw = (ts.map (·.1)).zip js'
  | [], _, _, .nil, _, _, _ => ⟨[], [], rfl, .nil, rfl⟩
  | (f, u) :: ts, _, _, .cons (j := j) (v := v) h1 h2, hn, hb, hp => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨js', vs', a, b, c⟩ := renewed_ok h2 hn.2 (fun f u hm => hb f u (.tail _ hm)) (fun f' u' v' hm hl => hp f' u' v' (.tail _ hm) (by
      simp only [List.map_cons, List.zip_cons_cons]
      rw [look_cons_ne (by intro e; exact hn.1 (e ▸ List.mem_map_of_mem (f := (W.field ·.1)) hm))]; exact hl))
    have old := hp f u v (.head _) (by simp only [List.map_cons, List.zip_cons_cons]; exact look_cons_eq)
    unfold renewed at a ⊢
    rcases hb f u (.head _) with ⟨e1, e2⟩ | ⟨w, v', e1, e2, h⟩
    · refine ⟨j :: js', v :: vs', ?_, .cons h1 b, ?_⟩
      · simp only [List.map_cons, List.mapM_cons, e1, Option.none_or, old, a]; rfl
      · simp only [override, List.map_cons, List.zip_cons_cons, e2, Option.getD_none] at c ⊢; rw [c]
    · refine ⟨w :: js', v' :: vs', ?_, .cons h b, ?_⟩
      · simp only [List.map_cons, List.mapM_cons, e1, Option.some_or, a]; rfl
      · simp only [override, List.map_cons, List.zip_cons_cons, e2, Option.getD_some] at c ⊢; rw [c]

/-! ## All of it -/

omit [JHost] in
theorem num_int {n} (h : Same W t (.num n) v) : v = .int n := by rcases same_num h rfl with rfl | ⟨_, rfl⟩ <;> rfl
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
theorem part_field (h : c.w = W) (hk : d.kind ≠ .list) : part c d x f = .mem x (W.field f) := by subst h; exact congrArg _ (ite_eq_right hk)
omit [JHost] in
theorem part_list (hk : d.kind = .list) : part c d x f = .mem x f := congrArg _ (ite_eq_left hk)
omit [JHost] in
theorem zip_kw (g : String → String) : ∀ (fs : List String) (xs : List X), (fs.zip xs).map (fun p => X.kw (g p.1) p.2) = ((fs.map g).zip xs).map fun p => .kw p.1 p.2
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, x :: xs => by simp only [List.zip_cons_cons, List.map_cons, zip_kw g fs xs]
omit [JHost] in
theorem each_length : ∀ {xs vs}, Each M σ xs vs → xs.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) (each_length h)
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
  u _ _ _ := ev_int rfl
  enum _ _ _ _ := ev_sym
  cell _ _ _ _ _ hx sx hy sy := ev_new (evl_cons hx (not_dots hx) (evl_cons hy (not_dots hy) evl_nil)) (hE.cons (same_held sx) (same_held sy))
  made _ h hx hv := made_ok hE h hx hv
  pair _ _ _ hx := ev_arr hx
  nth _ _ hx hi := ev_index hx int_ev ((p_index _ _).trans hi)
  head _ _ hk hx := ev_eq (part_list hk) (ev_field hx rfl)
  tail _ _ hk hx := ev_eq (part_list hk) (ev_field hx rfl)
  part _ h _ hk _ _ hx hl _ := ev_eq (part_field h hk) (ev_field hx hl)
  copy {σ c t d k ts x o v fs us xs ws vs} hc h hd hsh hct hx hv hn hus hxs hvs := by
    subst h
    obtain ⟨k', ts', js, vs0, e, s0, e1, rfl⟩ := same_struct hE.types hv hd hsh
    rw [hct] at e; cases e; cases e1
    have F := W.fine hE.types hd
    have names := (F.names k ts (by simp [hct]))
    cases fs with
    | nil =>
      refine ⟨_, hx, ?_⟩
      have : ∀ o, override o [] = o := fun o => by simp [override]
      rw [List.zip_nil_left, this]; exact hv
    | cons f0 fs =>
      obtain ⟨cl, hcl, hw, hp⟩ := hE.copies hd hsh hct (by rintro rfl; obtain ⟨_, h⟩ := mapM_some hus f0 (.head _); cases h)
      obtain ⟨js', vs', a, b, e⟩ := renewed_ok (W := c.w) (nv := ((f0 :: fs).map c.w.field).zip vs) (nw := (f0 :: fs).zip ws) (fs0 := (ts.map (c.w.field ·.1)).zip vs0) s0 names.2.1
        (fun f u hm => newer names.2.1 hus hvs (lookup_of_mem names.1 hm)) (fun f u v _ hl => hl)
      refine ⟨.data d.base ((ts.map (c.w.field ·.1)).zip vs'), ?_, by rw [e]; exact .struct hd hsh hct b⟩
      have hl : (f0 :: fs).length = xs.length := by
        have h1 := (SameL.length hvs).1.trans (SameL.length hvs).2
        have h2 := each_length hxs
        have h3 := mapM_length hus
        omega
      cases xs with
      | nil => cases hl
      | cons x0 xs =>
      show Evals M σ (.call (.mem x "with") (((f0 :: fs).zip (x0 :: xs)).map fun p => .kw (c.w.field p.1) p.2)) _
      rw [zip_kw c.w.field]
      exact ev_copy hx hcl hw (by simp) (by simpa using hl) (fun f hf => by
        rw [hp]; obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        obtain ⟨u, hu⟩ := mapM_some hus g hg
        exact List.mem_map_of_mem (f := (c.w.field ·.1)) (lookup_mem hu)) hxs.list (by rw [hp]; exact a) (hE.classes (.struct hd hsh hct) b)
  cmp {σ o no t u x y z m n a b} _ h hx sa hy sb := by
    cases h; cases num_int sa; cases num_int sb
    refine ev_op (by cases o <;> cases no <;> exact ⟨by decide, by decide⟩) hx hy ?_
    have e1 : decide (n < m) = !decide (m ≤ n) := by rw [← decide_not]; exact decide_eq_decide.2 (by omega)
    have e2 : decide (n ≤ m) = !decide (m < n) := by rw [← decide_not]; exact decide_eq_decide.2 (by omega)
    cases o <;> cases no <;> refine congrArg (fun b => some (Val.bool b)) ?_ <;>
      simp only [Cmp.run, e1, e2, Bool.xor_false, Bool.xor_true, Int.ofNat_lt, Int.ofNat_le, Int.ofNat_inj]
  same {_ no _ _ _ _ _ _ _} _ _ hx sa hy sb := by
    obtain ⟨_, _, h, e⟩ := strs_are hE.types sa sb
    rw [← decide_eq_decide.2 e]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases no <;> exact ev_op ⟨by decide, by decide⟩ hx hy (by simp; rfl)
  not _ := rfl
  is hd hsh hl hk := is_ctor hE.toEnv0 hd hsh (mem_lookup hl) hk
  call h1 h2 h3 h4 := hC _ _ _ _ _ _ _ h1 h2 h3 h4
  host hc hy hx h hv := host_does hE hc hy hx h hv
  hosts := hH
  op hr hs ht h hw ho := op_does hE hr hs ht h hw ho
  unlike hr hs h hw ho := unlike_does hr hs h hw ho

/-! ## The case that a value takes -/

omit [JHost] in
theorem ifs_ok {q : X} {a b : List S} {tt σ r} (h : Evals M σ q (.bool tt)) (g : Gives (stmts · M σ (if tt then a else b)) r) (hE : Env' W R M) (hc : Clear R σ) : Gives (stmts · M σ (ifs q a b)) r := by
  unfold ifs; split
  · rename_i e; simp only [Bool.and_eq_true] at e
    have e1 := oneSs_eq e.1; have e2 := oneSs_eq e.2; subst e1; subst e2
    have r' : r = .ret (.bool tt) := by
      cases tt
      · exact gives_one_value g (ss_leave (st_ret (word_ev hE hc (by decide) rfl)) nofun)
      · exact gives_one_value g (ss_leave (st_ret (word_ev hE hc (by decide) rfl)) nofun)
    subst r'; exact ss_leave (st_ret h) nofun
  · exact ss_one (st_if h (no_named h) g)
omit [JHost] in
theorem case_cls {n} : isCase M v (.cls n) = isOf M v n := rfl
omit [JHost] in
/-- The label of a case is the string that it is for. -/
theorem label_ok (hs : State W R c ρ σ) {n y} (h : exStr wr c t n = some y) : ∃ v, Dy.label y = some v ∧ Same W t (.str n) v := by
  unfold exStr at h; split at h
  · cases h; exact ⟨_, rfl, .str⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    split at h <;> cases h
    rename_i he
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at he
    obtain ⟨he, fs, hl⟩ := he
    rw [hs.data] at hd
    exact ⟨.sym (W.word n), by rw [show c.word = W.word by rw [← hs.w]; rfl]; rfl, .enum hd he (mem_lookup hl)⟩
/-- `x` is what the cases are asked of, and the label of each asks for the string that it is for. -/
theorem subject_ok (L : Laws wr W R K M) (hr : Good W R K M r) (hs : State W R c ρ σ) {k s label} (h : subject r c k = some (x, label)) (hw : DEv K ρ k (.str s)) :
    ∃ v, Evals M σ x v ∧ ∀ n y, label n = some y → isCase M v y = decide (s = n) := by
  unfold subject at h; split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, d, hd, h⟩ := h
    split at h <;> cases h
    rename_i hu; have hu := eq_of_beq hu
    rw [hs.data] at hd
    cases hw with | mem hw ho =>
    obtain ⟨_, v, hv, sv⟩ := on_does hr hs hp hw
    obtain ⟨k, fs, _, _, hl, _, e, rfl, _⟩ := same_union hs.ok sv hd hu
    cases e; simp [List.lookup] at ho; subst ho
    refine ⟨_, hv, fun n y hy => ?_⟩
    dsimp only at hy; split at hy <;> cases hy
    rename_i hn; obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 hn
    rw [case_cls, show Cx.ctor c d = W.ctor d by rw [← hs.w]; rfl]
    exact L.is hd hu hl (mem_lookup hn)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, h⟩ := h
    cases h
    obtain ⟨_, v, hv, sv⟩ := on_does hr hs hp hw
    refine ⟨v, hv, fun n y hy => ?_⟩
    obtain ⟨u, h1, su⟩ := label_ok hs hy
    obtain ⟨a, b, h2, e⟩ := strs_are hs.ok sv su
    rw [← decide_eq_decide.2 e]
    simp only [isCase, h1]
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rfl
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
theorem switch_ok (hE : Env' W R M) (L : Laws wr W R K M) : SwitchOk how.switch W R K M := by
  intro r c k as d ss ρ σ s x hr h hs hk hx
  unfold how at h; dsimp only at h; split at h
  · cases h; exact hx
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨q, hq, rfl⟩ := h
    have hv := bool_does hr hs hq (.eqs (s := _) hk)
    rw [chosen, contains_one] at hx
    refine ifs_ok hv ?_ hE hs.clear
    simpa only [chosen, decide_eq_true_eq] using hx
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨y, label⟩, hp, cs, hc, rfl⟩ := h
    obtain ⟨v, hv, hl⟩ := subject_ok L hr hs hp hk
    exact ss_one (st_switch hv (case_ok hl hc) hx)
end Leanto.Backend.Ruby.Tree
