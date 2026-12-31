import Leanto.Backend.Rust.RustState
import Leanto.Backend.Rust.RustUnused
import Leanto.Backend.Typed.Build
/-!
# The Rust tree means what the proved tree means

One theorem for each function of RustTree.lean that writes a form of expression. `Good r`: what `r` writes gives, wherever the
expression gives a value, the same value. Each form is good if what writes the expressions in it is.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Read Model
open Correctness.Runtime.Rust (Z.ofNat_spec natAdd_spec natSub_spec natMul_spec natDiv_spec natRem_spec intAdd_spec intSub_spec intMul_spec
  intDiv_spec intRem_spec)

attribute [local instance] rustLang

variable [JHost] {W : W} {K : Calls} {M : Module}

/-- Rust's `ModSpec` for `Typed.File` / `Typed.Build`. -/
@[reducible] def rustModSpec : Typed.ModSpec Val (List String) (List (String × String)) where
  state := rustStateSpec
  Fn := Read.Fn
  fnName := Read.Fn.name
  Mod := Module
  modFns := Module.fns
  modHost := Module.host
  modCall := Model.call
  builtins := ["Some"]

/-- The functions of the file, and those of the host, do what those of the proved tree do. -/
abbrev World (W : Tree.W) (K : Calls) (M : Module) : Prop := Typed.World rustModSpec W K M

/-- Rust's `Typed.Sem` for `Typed.OpsProof` / `Typed.ExprProof`. -/
@[reducible] def rustSem : Typed.Sem Typed.Eff.opt rustModSpec RE where
  Ctx := Unit
  Ok _ _ := True
  Gets M m _ σ Q := ∀ x, m = some x → ∃ v, Evals M σ x v ∧ Q v
  GetsL M m _ σ Q := ∀ xs, m = some xs → ∃ vs, EvalsL M σ xs vs ∧ Q vs
  Has M _ σ x v := Evals M σ x v
  HasL M _ σ xs vs := EvalsL M σ xs vs
  Step _ _ _ σ σ' := σ' = σ
  gets_pure hx hq := fun _ h => by cases h; exact ⟨_, hx, hq⟩
  gets_fail := fun _ h => by cases h
  gets_ofOpt h := fun x hm => by
    obtain ⟨a, ha, hq⟩ := Option.bind_eq_some_iff.1 hm
    exact h a ha x hq
  gets_imp h hi := fun x hm => by
    obtain ⟨v, hx, hp⟩ := h x hm; exact ⟨v, hx, hi v hp⟩
  gets_bind hp hq := fun y hm => by
    obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨v, hv, pv⟩ := hp x hx
    exact hq x v () _ rfl hv pv y hy
  getsL_bind hp hq := fun y hm => by
    obtain ⟨xs, hxs, hy⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨vs, hvs, pvs⟩ := hp xs hxs
    exact hq xs vs () _ rfl hvs pvs y hy
  getsL_nil := fun _ h => by cases h; exact ⟨[], evl_nil, rfl⟩
  getsL_fail := fun _ h => by cases h
  getsL_cons hp hps := fun xs hm => by
    obtain ⟨x, hx, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨xs', hxs, hm⟩ := Option.bind_eq_some_iff.1 hm
    cases hm
    obtain ⟨v, hv, pv⟩ := hp x hx
    obtain ⟨vs, hvs, pvs⟩ := hps x v () _ rfl hv pv xs' hxs
    exact ⟨v :: vs, evl_cons hv hvs, v, vs, rfl, pv, pvs⟩
  getsL_imp h hi := fun xs hm => by
    obtain ⟨vs, hvs, hp⟩ := h xs hm; exact ⟨vs, hvs, hi vs hp⟩
  step_state hs hl h := h ▸ ⟨hs, hl⟩
  has_step hx h := h ▸ hx
  hasL_nil := evl_nil
  hasL_cons := evl_cons

/-- `x` gives what `e` gives, a value of type `t`. -/
def Does (W : Tree.W) (K : Calls) (M : Module) (ρ : JEnv) (σ : Model.Env) (t : Ty) (e : JE) (x : RE) : Prop :=
  ∀ w, DEv K ρ e w → ∃ v, Evals M σ x v ∧ Same W t w v
def Good (W : Tree.W) (K : Calls) (M : Module) (r : Rec) : Prop :=
  ∀ c t e x ρ σ, State W c ρ σ → r c t e = some x → Does W K M ρ σ t e x

/-- Lift a single-context `rustSem.Good1` translator to `Good` at context `c`. -/
theorem good1_at {r' : Ty → JE → Option RE} {c : Cx} (hr : rustSem.Good1 W K M c r')
    {t e x ρ σ} (hs : State W c ρ σ) (hx : r' t e = some x) : Does W K M ρ σ t e x :=
  fun w hw => hr t e () ρ σ w hs trivial hw x hx

theorem good_to_good1 {r : Rec} {c : Cx} (hr : Good W K M r) : rustSem.Good1 W K M c (r c) :=
  fun t e _ ρ σ w hs _ hw x hx => hr c t e x ρ σ hs hx w hw

variable {r : Rec} {c : Cx} {ρ : JEnv} {σ : Model.Env}

/-! ## Literals and variables -/

omit [JHost] in
theorem ev_bool (hs : State W c ρ σ) (b : Bool) : Evals M σ (bool b) (.bool b) := by
  cases b
  · exact ev_name (hs.unbound (by simp [Tree.W.reserved])) (by simp [global])
  · exact ev_name (hs.unbound (by simp [Tree.W.reserved])) (by simp [global])
theorem var_does (hs : State W c ρ σ) {x y t t'} (hx : c.vars.lookup x = some (y, t)) (hu : c.unset.contains x = false) (ht : t' = t) :
    Does W K M ρ σ t' (.var x) (.path [y]) := by
  intro w h; cases h with | var h =>
  obtain ⟨v, hv, hw⟩ := hs.vars x y t w hx hu h
  exact ⟨v, ev_var hv, ht ▸ hw⟩

omit [JHost] in
theorem ev_lit (i : Int) : Evals M σ (if i < 0 then .un "-" (num i.natAbs) else num i.natAbs) (.lit i) := by
  split
  · exact ev_un ev_int (by simp [unop, arcNew]; omega)
  · have := ev_int (M := M) (σ := σ) (n := i.natAbs)
    rwa [show ((i.natAbs : Nat) : Int) = i by omega] at this
/-- What a literal of the operators' own small numbers gives. -/
theorem small_does {e x w} (h : small e = some x) (he : DEv K ρ e w) :
    (∃ n : Nat, w = .rnat (natOf n) ∧ n < 2 ^ 64 ∧ Evals M σ x (.lit n)) ∨
    (∃ i : Int, w = .rint (intOf i) ∧ -(2 ^ 63) ≤ i ∧ i < 2 ^ 63 ∧ Evals M σ x (.lit i)) := by
  unfold small at h
  split at h
  · rename_i i nat
    split at h <;> try cases h
    rename_i hb
    cases he
    cases nat
    · simp at hb; exact .inr ⟨i, rfl, by omega, by omega, ev_lit i⟩
    · simp at hb
      refine .inl ⟨i.toNat, rfl, by omega, ?_⟩
      rw [show ((i.toNat : Nat) : Int) = i by omega]; exact ev_lit i
  · rename_i i nat
    split at h <;> try cases h
    rename_i hb
    cases he with | prim hs ho =>
    cases hs with | cons h1 hs =>
    cases hs; cases h1
    cases nat
    · simp [Lang.op, rsop] at ho
    · replace ho : some (J.rint (Correctness.Runtime.Rust.Z.ofNat (natOf i.toNat))) = some w := ho
      rw [Option.some.injEq] at ho
      have := Z.ofNat_spec (natOf_spec i.toNat).1
      rw [(natOf_spec i.toNat).2] at this
      refine .inr ⟨i, ?_, by omega, hb.2, ?_⟩
      · rw [← ho]; show J.rint _ = _; rw [int_uniq this, show ((i.toNat : Nat) : Int) = i by omega]
      · have := ev_lit (M := M) (σ := σ) i; rwa [ite_eq_right (by omega)] at this
  · cases h

theorem big_does {i nat x} (h : exForm r c (if nat then .nat else .int) (.big i nat) = some x) :
    Does W K M ρ σ (if nat then .nat else .int) (.big i nat) x := by
  intro w hw
  have hw' := hw; cases hw'
  unfold exForm at h; dsimp only at h
  split at h; · cases h
  rename_i hn
  split at h
  · rename_i h0; cases h; simp at h0; subst h0
    cases nat
    · exact ⟨.int 0, ev_global (by simp [global]), .int⟩
    · exact ⟨.nat 0, ev_global (by simp [global]), .nat⟩
  · split at h <;> cases h
    · rename_i n hsm
      cases nat
      · obtain ⟨_, e, _⟩ | ⟨j, e, h1, h2, hv⟩ := small_does (M := M) (σ := σ) hsm hw
        · simp at e
        · replace e : J.rint (intOf i) = J.rint (intOf j) := e
          rw [J.rint.injEq] at e
          have : i = j := by rw [← (intOf_spec i).2, ← (intOf_spec j).2]; exact congrArg _ e
          subst this
          exact ⟨.int i, ev_static (evl_one hv) (by simp [static]), .int⟩
      · obtain ⟨j, e, h1, hv⟩ | ⟨_, e, _⟩ := small_does (M := M) (σ := σ) hsm hw
        · replace e : J.rnat (natOf i.toNat) = J.rnat (natOf j) := e
          rw [J.rnat.injEq] at e
          have : i.toNat = j := by rw [← (natOf_spec i.toNat).2, ← (natOf_spec j).2]; exact congrArg _ e
          subst this
          exact ⟨.nat i.toNat, ev_static (evl_one hv) (by simp [static, like]; omega), .nat⟩
        · simp at e
    · cases nat
      · exact ⟨.int i, ev_static (evl_one ev_str) (by
          simp only [static]; simp only [show ("lit" = "from") = False by simp, ite_false, ite_true, show ("Int" = "Nat") = False by simp, Bool.false_eq_true]
          rw [signed_repr]; rfl), .int⟩
      · simp at hn
        exact ⟨.nat i.toNat, ev_static (evl_one ev_str) (by
          simp only [static]; simp only [show ("lit" = "from") = False by simp, ite_false, ite_true]
          obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
          rw [show toString (n : Int) = Nat.repr n from rfl, decimal_repr]; rfl), .nat⟩

/-! ## Arithmetic -/

/-- `v` is the number `w`: of its type, or (`lit`) a literal, which an operator takes for one. -/
inductive Num : Bool → J → Val → Prop where
  | nat {l n} : Num l (.rnat (natOf n)) (.nat n)
  | int {l i} : Num l (.rint (intOf i)) (.int i)
  | natL {n : Nat} : n < 2 ^ 64 → Num true (.rnat (natOf n)) (.lit n)
  | intL {i : Int} : -(2 ^ 63) ≤ i → i < 2 ^ 63 → Num true (.rint (intOf i)) (.lit i)

theorem side_does1 {r' : Ty → JE → Option RE} (hr : rustSem.Good1 W K M c r') (hs : State W c ρ σ)
    {t e lit x w} (ht : t = .nat ∨ t = .int) (h : side1 r' t e lit = some x)
    (he : DEv K ρ e w) : ∃ v, Evals M σ x v ∧ Num (lit && (small e).isSome) w v := by
  unfold side1 at h
  split at h
  · rename_i y hy
    cases lit <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hy; · cases hy
    cases h; rw [hy]
    obtain ⟨n, rfl, hn, hv⟩ | ⟨i, rfl, h1, h2, hv⟩ := small_does (M := M) (σ := σ) hy he
    · exact ⟨_, hv, .natL hn⟩
    · exact ⟨_, hv, .intL h1 h2⟩
  · obtain ⟨v, hv, hw⟩ := hr t e () ρ σ w hs trivial he x h
    refine ⟨v, hv, ?_⟩
    rcases ht with rfl | rfl
    · obtain ⟨n, rfl, rfl⟩ := same_nat hw; exact .nat
    · obtain ⟨n, rfl, rfl⟩ := same_int hw; exact .int

theorem side_does (hr : Good W K M r) (hs : State W c ρ σ) {t e lit x w} (ht : t = .nat ∨ t = .int) (h : side r c t e lit = some x)
    (he : DEv K ρ e w) : ∃ v, Evals M σ x v ∧ Num (lit && (small e).isSome) w v :=
  side_does1 (good_to_good1 hr) hs ht h he

omit [JHost] in
theorem like_nat {n m : Nat} (h : n < 2 ^ 64) : like (.nat m) (.lit n) = some (.nat n) := by
  simp only [like]; rw [ite_eq_left (by omega)]; rfl
omit [JHost] in
theorem like_int {i j : Int} (h : -(2 ^ 63) ≤ i) (h' : i < 2 ^ 63) : like (.int j) (.lit i) = some (.int i) := by
  simp only [like]; rw [ite_eq_left ⟨h, h'⟩]
omit [JHost] in
/-- An operator on two numbers, one of which at most is a literal, is that on numbers of their type. -/
theorem num_bin {l l' a b v v' o} (hl : l = false ∨ l' = false) (ha : Num l (.rnat a) v) (hb : Num l' (.rnat b) v') :
    ∃ m n, a = natOf m ∧ b = natOf n ∧ binop o v v' = binop o (.nat m) (.nat n) := by
  cases ha with
  | nat => cases hb with
    | nat => exact ⟨_, _, rfl, rfl, rfl⟩
    | natL h => refine ⟨_, _, rfl, rfl, ?_⟩; unfold binop; rw [like_nat h]; rfl
  | natL h => cases hb with
    | nat => refine ⟨_, _, rfl, rfl, ?_⟩; unfold binop; rw [like_nat h]; rfl
    | natL h' => rcases hl with h | h <;> cases h
omit [JHost] in
theorem int_bin {l l' a b v v' o} (hl : l = false ∨ l' = false) (ha : Num l (.rint a) v) (hb : Num l' (.rint b) v') :
    ∃ m n, a = intOf m ∧ b = intOf n ∧ binop o v v' = binop o (.int m) (.int n) := by
  cases ha with
  | int => cases hb with
    | int => exact ⟨_, _, rfl, rfl, rfl⟩
    | intL h h' => refine ⟨_, _, rfl, rfl, ?_⟩; unfold binop; rw [like_int h h']; rfl
  | intL h h' => cases hb with
    | int => refine ⟨_, _, rfl, rfl, ?_⟩; unfold binop; rw [like_int h h']; rfl
    | intL _ _ => rcases hl with h | h <;> cases h

/-- `s` on two numbers does what `o` does, by `Q`. -/
def OpIs (s : String) (o : Op) (Q : J → Val → Prop) : Prop :=
  (∀ m n j, rsop o [.rnat (natOf m), .rnat (natOf n)] = some j → ∃ u, binop s (.nat m) (.nat n) = some u ∧ Q j u) ∧
  (∀ m n j, rsop o [.rint (intOf m), .rint (intOf n)] = some j → ∃ u, binop s (.int m) (.int n) = some u ∧ Q j u) ∧
  ∀ a b, rsop o [.rnat a, .rint b] = none ∧ rsop o [.rint b, .rnat a] = none

theorem arith_does1 {r' : Ty → JE → Option RE} (hr : rustSem.Good1 W K M c r') (hs : State W c ρ σ) {s t a b x o j} {Q : J → Val → Prop} (ht : t = .nat ∨ t = .int)
    (hs' : s ≠ "&&" ∧ s ≠ "||") (ho : OpIs s o Q)
    (h : (do some (.bin s (← side1 r' t a (small b).isNone) (← side1 r' t b true))) = some x) (hd : DEv K ρ (.prim o [a, b]) j) :
    ∃ u, Evals M σ x u ∧ Q j u := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x1, h1, x2, h2, rfl⟩ := h
  cases hd with | prim hd hop =>
  cases hd with | cons d1 hd =>
  cases hd with | cons d2 hd =>
  cases hd
  obtain ⟨v1, e1, n1⟩ := side_does1 hr hs ht h1 d1
  obtain ⟨v2, e2, n2⟩ := side_does1 hr hs ht h2 d2
  have hl : ((small b).isNone && (small a).isSome) = false ∨ (true && (small b).isSome) = false := by cases small b <;> simp
  have key : ∀ {l l' g g' v v'}, Num l g v → Num l' g' v' → (∃ n n', g = .rnat n ∧ g' = .rnat n') ∨ (∃ n n', g = .rint n ∧ g' = .rint n') ∨
      (∃ n n', g = .rnat n ∧ g' = .rint n') ∨ ∃ n n', g = .rint n ∧ g' = .rnat n' := by
    intro _ _ _ _ _ _ h h'; cases h <;> cases h' <;> simp
  obtain ⟨n, n', rfl, rfl⟩ | ⟨n, n', rfl, rfl⟩ | ⟨n, n', rfl, rfl⟩ | ⟨n, n', rfl, rfl⟩ := key n1 n2
  · obtain ⟨m, k, rfl, rfl, hb⟩ := num_bin (o := s) hl n1 n2
    obtain ⟨u, hu, hq⟩ := ho.1 m k j hop
    exact ⟨u, ev_bin hs' e1 e2 (hb.trans hu), hq⟩
  · obtain ⟨m, k, rfl, rfl, hb⟩ := int_bin (o := s) hl n1 n2
    obtain ⟨u, hu, hq⟩ := ho.2.1 m k j hop
    exact ⟨u, ev_bin hs' e1 e2 (hb.trans hu), hq⟩
  · have h := (ho.2.2 n n').1; rw [show Lang.op = rsop from rfl, h] at hop; cases hop
  · have h := (ho.2.2 n' n).2; rw [show Lang.op = rsop from rfl, h] at hop; cases hop

theorem arith_does (hr : Good W K M r) (hs : State W c ρ σ) {s t a b x o j} {Q : J → Val → Prop} (ht : t = .nat ∨ t = .int)
    (hs' : s ≠ "&&" ∧ s ≠ "||") (ho : OpIs s o Q)
    (h : (do some (.bin s (← side r c t a (small b).isNone) (← side r c t b true))) = some x) (hd : DEv K ρ (.prim o [a, b]) j) :
    ∃ u, Evals M σ x u ∧ Q j u :=
  arith_does1 (good_to_good1 hr) hs ht hs' ho h hd

/-- The opposite of a `bool`. -/
def Opp (j : J) (v : Val) : Prop := ∃ b, j = .bool b ∧ v = .bool !b
macro "op_is" l:term : tactic => `(tactic|
  (refine ⟨fun m n j h => ?_, fun m n j h => ?_, fun _ _ => ⟨rfl, rfl⟩⟩ <;> first
    | (cases h; done)
    | (simp only [rsop, Option.some.injEq, $l:term] at h; subst h; exact ⟨_, rfl, by constructor⟩)))
omit [JHost] in
theorem is_natAdd : OpIs "+" .natAdd (Same W .nat) := by op_is (natBin natAdd_spec)
omit [JHost] in
theorem is_natSub : OpIs "-" .natSub (Same W .nat) := by op_is (natBin natSub_spec)
omit [JHost] in
theorem is_natMul : OpIs "*" .natMul (Same W .nat) := by op_is (natBin natMul_spec)
omit [JHost] in
theorem is_natDiv : OpIs "/" .natDiv (Same W .nat) := by op_is (natBin natDiv_spec)
omit [JHost] in
theorem is_natMod : OpIs "%" .natMod (Same W .nat) := by op_is (natBin natRem_spec)
omit [JHost] in
theorem is_intAdd : OpIs "+" .intAdd (Same W .int) := by op_is (intBin intAdd_spec)
omit [JHost] in
theorem is_intSub : OpIs "-" .intSub (Same W .int) := by op_is (intBin intSub_spec)
omit [JHost] in
theorem is_intMul : OpIs "*" .intMul (Same W .int) := by op_is (intBin intMul_spec)
omit [JHost] in
theorem is_intDiv : OpIs "/" .intDiv (Same W .int) := by op_is (intBin intDiv_spec)
omit [JHost] in
theorem is_intMod : OpIs "%" .intMod (Same W .int) := by op_is (intBin intRem_spec)
omit [JHost] in
theorem same_bool {b b'} (h : b = b') : Same W boolTy (.bool b) (.bool b') := h ▸ .bool
omit [JHost] in
theorem opp_bool {b b'} (h : b' = !b) : Opp (.bool b) (.bool b') := ⟨b, rfl, by rw [h]⟩
macro "cmp_is" l:term : tactic => `(tactic|
  (refine ⟨fun m n j h => ?_, fun m n j h => ?_, fun _ _ => ⟨rfl, rfl⟩⟩ <;> first
    | (cases h; done)
    | (simp only [rsop, Option.some.injEq, $l:term] at h; subst h
       refine ⟨_, rfl, ?_⟩
       first | apply same_bool | apply opp_bool
       first | rfl | (rw [Bool.eq_iff_iff]; simp; try omega))))
omit [JHost] in
theorem is_natLt : OpIs "<" .natLt (Same W boolTy) := by cmp_is natLt_eq
omit [JHost] in
theorem is_natLe : OpIs "<=" .natLe (Same W boolTy) := by cmp_is natLe_eq
omit [JHost] in
theorem is_natEq : OpIs "==" .natEq (Same W boolTy) := by cmp_is natEq_eq
omit [JHost] in
theorem is_intLt : OpIs "<" .intLt (Same W boolTy) := by cmp_is intLt_eq
omit [JHost] in
theorem is_intLe : OpIs "<=" .intLe (Same W boolTy) := by cmp_is intLe_eq
omit [JHost] in
theorem is_intEq : OpIs "==" .intEq (Same W boolTy) := by cmp_is intEq_eq
omit [JHost] in
theorem no_natLt : OpIs ">=" .natLt Opp := by cmp_is natLt_eq
omit [JHost] in
theorem no_natLe : OpIs ">" .natLe Opp := by cmp_is natLe_eq
omit [JHost] in
theorem no_natEq : OpIs "!=" .natEq Opp := by cmp_is natEq_eq
omit [JHost] in
theorem no_intLt : OpIs ">=" .intLt Opp := by cmp_is intLt_eq
omit [JHost] in
theorem no_intLe : OpIs ">" .intLe Opp := by cmp_is intLe_eq
omit [JHost] in
theorem no_intEq : OpIs "!=" .intEq Opp := by cmp_is intEq_eq

/-! ## Truth values -/

theorem not_does {ρ' e x} (hb : W.ok = true) (h : Does W K M ρ' σ boolTy e x) : Does W K M ρ' σ boolTy (.not e) (.un "!" x) := by
  intro w hw; cases hw with | not hw =>
  obtain ⟨v, hv, hs⟩ := h _ hw
  obtain ⟨b, e, rfl⟩ := same_boolTy hb hs; cases e
  exact ⟨_, ev_un hv (by simp [unop, arcNew]), .bool⟩
theorem and_does {a b x y} (hb : W.ok = true) (ha : Does W K M ρ σ boolTy a x)
    (h : DEv K ρ a (.bool true) → Does W K M ρ σ boolTy b y) : Does W K M ρ σ boolTy (.and a b) (.bin "&&" x y) := by
  intro w hw; cases hw with
  | andF hw =>
    obtain ⟨v, hv, hs⟩ := ha _ hw
    obtain ⟨b, e, rfl⟩ := same_boolTy hb hs; cases e
    exact ⟨.bool false, ev_and hv (fun h => by cases h) (fun _ => rfl), .bool⟩
  | andT hw hw' =>
    obtain ⟨v, hv, hs⟩ := ha _ hw
    obtain ⟨b, e, rfl⟩ := same_boolTy hb hs; cases e
    obtain ⟨u, hu, hs'⟩ := h hw _ hw'
    exact ⟨u, ev_and hv (fun _ => hu) (fun h => by cases h), hs'⟩
theorem or_does {a b x y} (hb : W.ok = true) (ha : Does W K M ρ σ boolTy a x)
    (h : DEv K ρ a (.bool false) → Does W K M ρ σ boolTy b y) : Does W K M ρ σ boolTy (.or a b) (.bin "||" x y) := by
  intro w hw; cases hw with
  | orT hw =>
    obtain ⟨v, hv, hs⟩ := ha _ hw
    obtain ⟨b, e, rfl⟩ := same_boolTy hb hs; cases e
    exact ⟨.bool true, ev_or hv (fun h => by cases h) (fun _ => rfl), .bool⟩
  | orF hw hw' =>
    obtain ⟨v, hv, hs⟩ := ha _ hw
    obtain ⟨b, e, rfl⟩ := same_boolTy hb hs; cases e
    obtain ⟨u, hu, hs'⟩ := h hw _ hw'
    exact ⟨u, ev_or hv (fun _ => hu) (fun h => by cases h), hs'⟩
theorem if_does {t q a b x y z} (hb : W.ok = true) (hq : Does W K M ρ σ boolTy q x)
    (h1 : DEv K ρ q (.bool true) → Does W K M ρ σ t a y) (h2 : DEv K ρ q (.bool false) → Does W K M ρ σ t b z) :
    Does W K M ρ σ t (.cond q a b) (.ifE x (one y) (some (one z))) := by
  intro w hw; cases hw with | @cond _ _ _ u _ hw hw' =>
  obtain ⟨v, hv, hs⟩ := hq _ hw
  obtain ⟨b, e, rfl⟩ := same_boolTy hb hs; cases e
  cases u
  · obtain ⟨u, hu, hs⟩ := h2 hw _ hw'; exact ⟨u, ev_if hv hu, hs⟩
  · obtain ⟨u, hu, hs⟩ := h1 hw _ hw'; exact ⟨u, ev_if hv hu, hs⟩

/-! ## Strings -/

theorem append_does (hr : Good W K M r) (hs : State W c ρ σ) {a b x y} (h1 : r c .str a = some x) (h2 : r c .str b = some y) :
    Does W K M ρ σ .str (.prim .strAppend [a, b]) (.bin "+" x y) := by
  intro w hw
  cases hw with | prim hd ho =>
  cases hd with | cons d1 hd =>
  cases hd with | cons d2 hd =>
  cases hd
  obtain ⟨v, e1, s1⟩ := hr _ _ _ _ _ _ hs h1 _ d1
  obtain ⟨u, e2, s2⟩ := hr _ _ _ _ _ _ hs h2 _ d2
  obtain ⟨m, rfl, rfl⟩ := same_str s1
  obtain ⟨n, rfl, rfl⟩ := same_str s2
  cases ho
  exact ⟨_, ev_bin (by simp) e1 e2 rfl, .str⟩

end Leanto.Backend.Rust.Tree
