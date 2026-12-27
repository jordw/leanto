import Leanto.Backend.Dyn.OpsProof
/-!
# Operations where every number is a whole number of one kind

`whole_does` and `unlike_does`, for Python and Ruby: a language whose operators are as `Ints` says.
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn
attribute [local instance] Plain.plainLang

variable [JHost] [Dy] [Hold] {W : W} {R : String → Prop} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Dyn.Env} {t u : Ty} {e : JE} {w j k : J} {v a b : Val}
  {x y z : X} {f : String} {xs : List X} {vs us : List Val} {S : Words} {div : String}

/-- What the operators give, of two whole numbers. -/
def arith (o : String) (a b : Int) : Option Val := match o with
  | "+" => some (.int (a + b)) | "-" => some (.int (a - b)) | "*" => some (.int (a * b))
  | "==" => some (.bool (decide (a = b))) | "!=" => some (.bool !(decide (a = b)))
  | "<" => some (.bool (decide (a < b))) | "<=" => some (.bool (decide (a ≤ b)))
  | ">" => some (.bool (decide (b < a))) | ">=" => some (.bool (decide (b ≤ a)))
  | _ => none
structure Ints (div : String) : Prop where
  chr : ∀ n, Hold.chr n = .int n
  u : ∀ w n, Hold.u w n = .int n
  int : ∀ n, Dy.int n "" = some (.int n)
  ints : ∀ {o a b v}, arith o a b = some v → Dy.binop o (.int a) (.int b) = some v
  divides : div ≠ "&&" ∧ div ≠ "||"
  div : ∀ (a : Int) {b : Int}, 0 < b → Dy.binop div (.int a) (.int b) = some (.int (a / b))
  mod : ∀ (a : Int) {b : Int}, 0 < b → Dy.binop "%" (.int a) (.int b) = some (.int (a % b))
  mask : ∀ (w : Nat) (a : Int), Dy.binop "&" (.int a) (.int (2 ^ w - 1 : Nat)) = some (.int (a % 2 ^ w))
  xor : ∀ a b : Nat, Dy.binop "^" (.int a) (.int b) = some (.int (a ^^^ b : Nat))
  shr : ∀ a b : Nat, Dy.binop ">>" (.int a) (.int b) = some (.int (a >>> b : Nat))
  strEq : ∀ a b : String, Dy.binop "==" (.str a) (.str b) = some (.bool (decide (a = b)))
  strNe : ∀ a b : String, Dy.binop "!=" (.str a) (.str b) = some (.bool !(decide (a = b)))
  strLt : ∀ a b : String, Dy.binop "<" (.str a) (.str b) = some (.bool (decide (a < b)))
  index : ∀ (vs : List Val) (n : Nat), Dy.index (.tup vs) (.int n) = vs[n]?

section
omit [JHost]
theorem Ints.same_u {k} (L : Ints div) (h : Same W (.u k) w v) : ∃ n : Nat, n < 2 ^ k ∧ w = .num n ∧ v = .int n := by
  obtain ⟨n, a, b, c⟩ := Tree.same_u h; exact ⟨n, a, b, c.trans (L.u _ _)⟩
theorem Ints.same_chr (L : Ints div) (h : Same W .char w v) : ∃ n : Nat, n.isValidChar ∧ w = .num n ∧ v = .int n := by
  obtain ⟨n, a, b, c⟩ := Tree.same_chr h; exact ⟨n, a, b, c.trans (L.chr _)⟩
theorem Ints.u_same (L : Ints div) {k n : Nat} {i : Int} (h : n < 2 ^ k) (e : i = n) : Same W (.u k) (.num n) (.int i) := by subst e; rw [← L.u k]; exact .u h
omit [Dy] in
theorem nat_same {i : Int} (h : 0 ≤ i) : Same W .nat (.big i) (.int i) := by
  have : i = ((i.toNat : Nat) : Int) := by omega
  rw [this]; exact .nat
theorem int_ev (L : Ints div) {n : Nat} : Evals M σ (.int n) (.int n) := ev_int (L.int n)
theorem low_ev (L : Ints div) {i : Int} (h : Evals M σ x (.int i)) (w) : Evals M σ (low w x) (.int (i % 2 ^ w)) := ev_bin ⟨by decide, by decide⟩ h (int_ev L) (L.mask w i)
end
omit [Dy] [Hold] in
theorem pos_ev {e : JE} {j} (h : positive e = true) (hw : DEv K ρ e j) : ∃ i, j = .big i ∧ 0 < i := by
  unfold positive at h; split at h
  · rename_i i nat
    simp only [decide_eq_true_eq] at h
    cases hw; cases nat
    · exact ⟨i, rfl, h⟩
    · exact ⟨i, congrArg J.big (show ((i.toNat : Nat) : Int) = i by omega), h⟩
  · cases h
theorem ofNat_does (L : Ints div) (hr : Good W R K M r) (hs : State W R c ρ σ) {k : Nat} {e : JE} {j} (h : exOfNat r c k e = some x) (hw : DEv K ρ e j) (ho : Plain.plainOp (.uOfNat k) [j] = some w) :
    ∃ n : Nat, n < 2 ^ k ∧ w = .num n ∧ Evals M σ x (.int n) := by
  have lt : ∀ n : Nat, n % 2 ^ k < 2 ^ k := fun n => Nat.mod_lt _ (Nat.two_pow_pos k)
  have low' : ∀ {n : Nat} {x}, Evals M σ x (.int n) → Evals M σ (low k x) (.int (n % 2 ^ k : Nat)) := fun {n x} h => by
    have := low_ev L h k; rwa [show (n : Int) % 2 ^ k = ((n % 2 ^ k : Nat) : Int) by simp] at this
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
    have ho : some (J.num (m.toNat % 2 ^ k)) = some w := ho
    cases ho
    exact ⟨_, lt _, rfl, (int_ev L)⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    cases hw with | prim h1 h2 =>
    obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs hy h1
    obtain ⟨n, hn, rfl, rfl⟩ := L.same_u sa
    cases h2; cases ho
    exact ⟨_, lt n, rfl, fit hn ha⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    cases hw with | prim h1 h2 =>
    obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs hy h1
    obtain ⟨n, hn, rfl, rfl⟩ := L.same_chr sa
    cases h2; cases ho
    exact ⟨_, lt n, rfl, fit (b := 32) (by rcases hn with h | h <;> omega) ha⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨_, ha, sa⟩ := hr hs hy hw
    obtain ⟨n, rfl, rfl⟩ := same_nat sa
    cases ho
    exact ⟨_, lt n, rfl, low' ha⟩
theorem by_does (L : Ints div) (hr : Good W R K M r) (hs : State W R c ρ σ) {k : Nat} (hk : ToJS.width k = true) {e : JE} {m : Nat} (h : exBy r c k e = some x) (hw : DEv K ρ e (.num m)) : Evals M σ x (.int (m % k : Nat)) := by
  unfold exBy at h; split at h
  · split at h <;> cases h
    rename_i e; subst e
    generalize hj : J.num m = j at hw
    cases hw with | prim h1 h2 =>
    cases h1 with | cons h1 h3 =>
    cases h3; cases h1
    rename_i b v n
    have h2 : some (J.num (n.toNat % 2 ^ v)) = some _ := h2
    cases h2; cases hj
    exact (int_ev L)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨_, ha, sa⟩ := hr hs hy hw
    obtain ⟨n, _, e, rfl⟩ := L.same_u sa; cases e
    refine ev_bin ⟨by decide, by decide⟩ ha (int_ev L) ?_
    obtain ⟨i, rfl⟩ : ∃ i, k = 2 ^ i := by
      have : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 := by simpa [ToJS.width, or_assoc] using hk
      rcases this with rfl | rfl | rfl | rfl; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩; exact ⟨6, rfl⟩
    refine (L.mask i m).trans ?_; simp
set_option hygiene false in
macro "two_nats" : tactic => `(tactic| (obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs (by first | exact L.divides | exact ⟨by decide, by decide⟩) h hw; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb))
set_option hygiene false in
macro "two_ints" : tactic => `(tactic| (obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs (by first | exact L.divides | exact ⟨by decide, by decide⟩) h hw; obtain ⟨n, rfl, rfl⟩ := same_int sa; obtain ⟨m, rfl, rfl⟩ := same_int sb))
set_option hygiene false in
macro "two_strs" : tactic => `(tactic| (obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs (by first | exact L.divides | exact ⟨by decide, by decide⟩) h hw; obtain ⟨n, rfl, rfl⟩ := same_str sa; obtain ⟨m, rfl, rfl⟩ := same_str sb))
theorem whole_does (C : Spelled S R M) (L : Ints div) (hr : Good W R K M r) (hs : State W R c ρ σ) {o : Op} {es : List JE} {ws} (ht : loose (.prim o es) = true ∨ ty c (.prim o es) = some t)
    (h : whole S div r c t o es = some x) (hw : DEvs K ρ es ws) (ho : Plain.plainOp o ws = some w) : ∃ v, Evals M σ x v ∧ Same W t w v := by
  rw [whole.eq_def] at h
  split at h
  · cases ty_is rfl ht rfl; two_nats; cases ho; exact ⟨_, hx _ (L.ints rfl), nat_same (by omega)⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ (L.ints rfl), .int⟩
  · cases ty_is rfl ht rfl; two_nats; cases ho; exact ⟨_, hx _ (L.ints rfl), nat_same (Int.mul_nonneg (by omega) (by omega))⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ (L.ints rfl), .int⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ (L.ints rfl), .int⟩
  · -- natDiv
    cases ty_is rfl ht rfl
    split at h
    · rename_i hp
      have hp := fun {j} => pos_ev (K := K) (ρ := ρ) (j := j) hp
      two_nats
      cases hw with | cons _ h2 => cases h2 with | cons h2 _ =>
      obtain ⟨i, e, hi⟩ := hp h2; cases e
      cases ho
      exact ⟨_, hx _ (L.div _ hi), .nat⟩
    · exact common_does C hr hs ht h hw ho
  · -- natMod
    cases ty_is rfl ht rfl
    split at h
    · rename_i hp
      have hp := fun {j} => pos_ev (K := K) (ρ := ρ) (j := j) hp
      two_nats
      cases hw with | cons _ h2 => cases h2 with | cons h2 _ =>
      obtain ⟨i, e, hi⟩ := hp h2; cases e
      cases ho
      exact ⟨_, hx _ (L.mod _ hi), .nat⟩
    · exact common_does C hr hs ht h hw ho
  · -- intDiv
    cases ty_is rfl ht rfl
    split at h
    · rename_i hp
      have hp := fun {j} => pos_ev (K := K) (ρ := ρ) (j := j) hp
      two_ints
      cases hw with | cons _ h2 => cases h2 with | cons h2 _ =>
      obtain ⟨i, e, hi⟩ := hp h2; cases e
      cases ho
      exact ⟨_, hx _ (L.div _ hi), .int⟩
    · exact common_does C hr hs ht h hw ho
  · -- intMod
    cases ty_is rfl ht rfl
    split at h
    · rename_i hp
      have hp := fun {j} => pos_ev (K := K) (ρ := ρ) (j := j) hp
      two_ints
      cases hw with | cons _ h2 => cases h2 with | cons h2 _ =>
      obtain ⟨i, e, hi⟩ := hp h2; cases e
      cases ho
      exact ⟨_, hx _ (L.mod _ hi), .int⟩
    · exact common_does C hr hs ht h hw ho
  · cases ty_is rfl ht rfl; two_nats; cases ho; exact ⟨_, hx _ (L.ints rfl), .bool⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ (L.ints rfl), .bool⟩
  · cases ty_is rfl ht rfl; two_nats; cases ho; exact ⟨_, hx _ (L.ints rfl), .bool⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ (L.ints rfl), .bool⟩
  · cases ty_is rfl ht rfl; two_nats; cases ho; exact ⟨_, hx _ (L.ints rfl), .bool⟩
  · cases ty_is rfl ht rfl; two_ints; cases ho; exact ⟨_, hx _ (L.ints rfl), .bool⟩
  · cases ty_is rfl ht rfl; two_strs; cases ho; exact ⟨_, hx _ (L.strEq _ _), .bool⟩
  · cases ty_is rfl ht rfl; two_strs; cases ho; exact ⟨_, hx _ (L.strLt _ _), .bool⟩
  · -- charToNat
    cases ty_is rfl ht rfl; obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs h hw
    obtain ⟨n, _, rfl, rfl⟩ := L.same_chr sa; cases ho; exact ⟨_, ha, .nat⟩
  · -- uToNat
    cases ty_is rfl ht rfl; obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs h hw
    obtain ⟨n, _, rfl, rfl⟩ := L.same_u sa; cases ho; exact ⟨_, ha, .nat⟩
  · -- uOfNat
    cases ty_is rfl ht rfl
    split at h
    · cases hw with | cons h1 h2 =>
      cases h2
      obtain ⟨n, hn, rfl, hx⟩ := ofNat_does L hr hs h h1 ho; exact ⟨_, hx, L.u_same hn rfl⟩
    · cases h
  · -- uAdd
    rename_i k _ _
    cases ty_is rfl ht rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, h, rfl⟩ := h
    obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, _, rfl, rfl⟩ := L.same_u sa; obtain ⟨m, _, rfl, rfl⟩ := L.same_u sb
    cases ho
    exact ⟨_, low_ev L (hx _ (L.ints rfl)) k, L.u_same (Nat.mod_lt _ (Nat.two_pow_pos k)) (by simp)⟩
  · -- uSub
    rename_i k _ _
    cases ty_is rfl ht rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, h, rfl⟩ := h
    obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, _, rfl, rfl⟩ := L.same_u sa; obtain ⟨m, _, rfl, rfl⟩ := L.same_u sb
    cases ho
    have pw : (0 : Int) < 2 ^ k := by have := Nat.two_pow_pos k; have e : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
                                      omega
    have h1 := Int.emod_nonneg ((n : Int) - m) (Int.ne_of_gt pw)
    have h2 := Int.emod_lt_of_pos ((n : Int) - m) pw
    refine ⟨_, low_ev L (hx _ (L.ints rfl)) k, L.u_same ?_ (by omega)⟩
    have e : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
    omega
  · -- uMul
    rename_i k _ _
    cases ty_is rfl ht rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, h, rfl⟩ := h
    obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, _, rfl, rfl⟩ := L.same_u sa; obtain ⟨m, _, rfl, rfl⟩ := L.same_u sb
    cases ho
    exact ⟨_, low_ev L (hx _ (L.ints rfl)) k, L.u_same (Nat.mod_lt _ (Nat.two_pow_pos k)) (by simp)⟩
  · -- uXor
    cases ty_is rfl ht rfl
    obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw; obtain ⟨n, hn, rfl, rfl⟩ := L.same_u sa; obtain ⟨m, hm, rfl, rfl⟩ := L.same_u sb
    cases ho
    exact ⟨_, hx _ (L.xor n m), L.u_same (Nat.xor_lt_two_pow hn hm) (by simp)⟩
  · -- uShr
    cases ty_is rfl ht rfl
    split at h
    · rename_i hk
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 =>
      cases h3
      obtain ⟨_, ha, sa⟩ := hr hs hx h1
      obtain ⟨n, hn, rfl, rfl⟩ := L.same_u sa
      rename_i j
      cases j <;> try (cases ho; done)
      rename_i m
      cases ho
      refine ⟨_, ev_bin ⟨by decide, by decide⟩ ha (by_does L hr hs hk hy h2) (L.shr n _), L.u_same (shr_lt _ hn) rfl⟩
    · cases h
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
    exact ⟨v, ev_index he hi ((L.index vs n).trans h1), h2⟩
  · exact common_does C hr hs ht h hw ho
/-- `!=`, `>=` and `>` are the opposites. -/
theorem unlike_does (L : Ints div) (hr : Good W R K M r) (hs : State W R c ρ σ) {o : Op} {es : List JE} {ws} (h : unlike r c o es = some (some x)) (hw : DEvs K ρ es ws) (ho : Plain.plainOp o ws = some w) :
    ∃ b, w = .bool b ∧ Evals M σ x (.bool !b) := by
  rw [unlike.eq_def] at h
  split at h <;> try cases h
  all_goals rename_i a b; replace h := Option.some.inj h
  · two_nats; cases ho; exact ⟨_, rfl, hx _ (L.ints rfl)⟩
  · two_ints; cases ho; exact ⟨_, rfl, hx _ (L.ints rfl)⟩
  · two_strs; cases ho; exact ⟨_, rfl, hx _ (L.strNe _ _)⟩
  · two_nats; cases ho; exact ⟨_, rfl, hx _ ((L.ints rfl).trans (by rw [← decide_not]; exact congrArg (fun b => some (Val.bool b)) (decide_eq_decide.2 (by omega))))⟩
  · two_ints; cases ho; exact ⟨_, rfl, hx _ ((L.ints rfl).trans (by rw [← decide_not]; exact congrArg (fun b => some (Val.bool b)) (decide_eq_decide.2 (by omega))))⟩
  · two_nats; cases ho; exact ⟨_, rfl, hx _ ((L.ints rfl).trans (by rw [← decide_not]; exact congrArg (fun b => some (Val.bool b)) (decide_eq_decide.2 (by omega))))⟩
  · two_ints; cases ho; exact ⟨_, rfl, hx _ ((L.ints rfl).trans (by rw [← decide_not]; exact congrArg (fun b => some (Val.bool b)) (decide_eq_decide.2 (by omega))))⟩

end Leanto.Backend.Dyn.Tree
