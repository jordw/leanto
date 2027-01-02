import Leanto.Backend.Go.GoOpProof
import Leanto.Backend.Typed.Build
/-!
# Calls, and the operations' trees

What a call of a name gives: a function of the runtime, a conversion, a function of the file, or one of the host. Then: what
GoTree.lean writes of each operation gives what the operation gives.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open RuntimeGo
open Check.Code Model
attribute [local instance] goLang

variable [JHost] {W : W} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {w : J} {s : Out} {sure : Bool}

/-- Go's `ModSpec` for `Typed.File`. -/
@[reducible] def goModSpec : Typed.ModSpec Val String String where
  state := goStateSpec
  Fn := Fun
  fnName := Fun.name
  Mod := Module
  modFns := Module.fns
  modHost := Module.host
  modCall := Model.call
  builtins := builtins

/-- The functions of the file, and those of the host, do what those of the proved tree do; no function of the file has a name of the runtime's. -/
abbrev World (W : Tree.W) (K : Calls) (M : Module) : Prop := Typed.World goModSpec W K M

/-- Go's `Typed.Sem` for `Typed.OpsProof` / `Typed.ExprProof`. -/
@[reducible] def goSem : Typed.Sem goEff goModSpec X where
  Ctx := Out
  Ok c s := ∀ y ∈ c.taken, y ∈ s.taken
  Gets := Gets
  GetsL := GetsL
  Has := Has
  HasL := HasL
  Step := Step
  gets_pure := Gets.pure
  gets_fail := Gets.none
  gets_ofOpt := Gets.of
  gets_imp := Gets.imp
  gets_bind := Gets.bind
  getsL_bind := GetsL.bind
  getsL_nil := fun _ _ e => by obtain ⟨rfl, rfl⟩ := pure_eq.1 e; exact ⟨_, [], .refl _ _, .nil, rfl⟩
  getsL_fail := fun _ _ e => by cases e
  getsL_cons hp hps := fun xs s' e => by
    obtain ⟨x, s₁, e1, e⟩ := bind_eq.1 e
    obtain ⟨xs', s₂, e2, e⟩ := bind_eq.1 e
    obtain ⟨rfl, rfl⟩ := pure_eq.1 e
    obtain ⟨σ₁, v, st1, hx, pv⟩ := hp _ _ e1
    obtain ⟨σ₂, vs, st2, hxs, pvs⟩ := hps x v s₁ σ₁ st1 hx pv _ _ e2
    exact ⟨σ₂, v :: vs, st1.trans st2, .cons (hx.step st2) hxs, v, vs, rfl, pv, pvs⟩
  getsL_imp h hi := fun xs s' e => by
    obtain ⟨σ', vs, st, hx, pv⟩ := h xs s' e; exact ⟨σ', vs, st, hx, hi vs pv⟩
  step_state hs hl st := State.step hs hl st
  has_step hx st := hx.step st
  hasL_nil := HasL.nil
  hasL_cons := HasL.cons

/-! ## Calls of names -/

section
omit [JHost]
theorem no_dots {n} : ∀ {xs vs}, evals n M σ xs = some vs → xs.any isDots = false
  | [], _, _ => rfl
  | x :: xs, vs, h => by
    cases n with
    | zero => simp [evals] at h
    | succ n =>
      rw [evals] at h
      obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨us, h3, _⟩ := Option.map_eq_some_iff.1 h2
      have hx : isDots x = false := by
        cases x <;> first | rfl | (cases n <;> simp [eval] at h1)
      rw [List.any_cons, hx, no_dots h3]; rfl
theorem EvalsL.dots {xs vs} (h : EvalsL M σ xs vs) : xs.any isDots = false := by
  obtain ⟨n, h⟩ := h; exact no_dots (h n (by omega))

/-- `f` is a name of the runtime's: no variable's, and no function's of the file. -/
def Builtin (M : Module) (σ : Model.Env) (f : String) : Prop := σ.lookup f = none ∧ M.fns.find? (·.name == f) = none
theorem rt_name (f : String) : ("rt." ++ f).startsWith "rt." = true ∧ (("rt." ++ f).drop 3).toString = f := by
  constructor
  · simp
  · apply String.toList_inj.1; exact (String.Slice.toList_copy_drop (s := ("rt." ++ f).toSlice)).trans (by simp)
theorem ev_rt {f xs vs v} (hb : Builtin M σ ("rt." ++ f)) (hf : f ≠ "CharsOf") (h : EvalsL M σ xs vs) (hv : Model.rt f vs = some v) : Evals M σ (rt f xs) v :=
  ev_call h.dots h ⟨0, fun n _ => (by
    have hc : "rt." ++ f ≠ "rt.CharsOf" := fun e => hf (by
      have := congrArg String.toList e; simp at this; exact String.toList_inj.1 (by simpa using this))
    simp only [callId, hb.1, hb.2, Option.isSome_none, Bool.false_eq_true, ite_false, hc, (rt_name f).1, (rt_name f).2, ite_true]; exact hv)⟩
theorem ev_conv {f x v w} (hb : Builtin M σ f) (hf : f ∈ ["uint8", "uint16", "uint32", "uint64", "rune"]) (h : Evals M σ x v) (hv : convert f v = some w) :
    Evals M σ (conv f x) w := by
  refine ev_call (evl_one h).dots (evl_one h) ⟨0, fun n _ => ?_⟩
  have h1 : f ≠ "rt.CharsOf" := by rintro rfl; simp at hf
  have h2 : f.startsWith "rt." = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp
  simp only [callId, hb.1, hb.2, Option.isSome_none, Bool.false_eq_true, ite_false, h1, h2]; exact hv
end

/-- No variable has a name of the runtime's, now or later. -/
theorem State.builtin (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (hM : World W K M) {f} (hf : f ∈ builtins) {σ'} (h : More s.taken σ σ') :
    Builtin M σ' f := by
  have hr : f ∈ W.reserved := by simp only [Tree.W.reserved, List.mem_append]; exact .inl (.inl (.inr hf))
  exact ⟨by rw [h.lookup (hl _ (hs.reserved f hr)), hs.unbound hr], hM.builtin f hf⟩
theorem has_rt (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (hM : World W K M) {f xs vs v} (hf : "rt." ++ f ∈ builtins) (hc : f ≠ "CharsOf")
    (h : HasL M s σ xs vs) (hv : Model.rt f vs = some v) : Has M s σ (rt f xs) v := fun _ hm => ev_rt (hs.builtin hl hM hf hm) hc (h _ hm) hv
theorem has_conv (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (hM : World W K M) {f x v w} (hf : f ∈ ["uint8", "uint16", "uint32", "uint64", "rune"])
    (h : Has M s σ x v) (hv : convert f v = some w) : Has M s σ (conv f x) w :=
  fun _ hm => ev_conv (hs.builtin hl hM (List.mem_append_left _ hf) hm) hf (h _ hm) hv
omit [JHost] in
theorem has_method {m x xs v vs w} (h : Has M s σ x v) (hs : HasL M s σ xs vs) (hv : method v m vs = some w) : Has M s σ (meth x m xs) w :=
  fun _ hm => ev_method (h _ hm) (hs _ hm) hv
omit [JHost] in
theorem has_bin {o a b v w u} (ho : o ≠ "&&" ∧ o ≠ "||") (ha : Has M s σ a v) (hb : Has M s σ b w) (h : binop o v w = some u) : Has M s σ (.bin o a b) u :=
  fun _ hm => ev_bin ho (ha _ hm) (hb _ hm) h

/-! ## Two operands -/

theorem two_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {t u a b wa wb} {q : X → X → X} {Q : Val → Prop}
    (ha : DEv K ρ a wa) (hb : DEv K ρ b wb)
    (h : ∀ x y v v' s' σ', State W c ρ σ' → (∀ y ∈ c.taken, y ∈ s'.taken) → Has M s' σ' x v → Has M s' σ' y v' → Same W t wa v → Same W u wb v' →
      ∃ z, Has M s' σ' (q x y) z ∧ Q z) :
    Gets M (do let x ← r c sure t a; let y ← r c sure u b; pure (q x y)) s σ Q :=
  (hr _ _ _ _ _ _ _ _ hs hl ha).bind fun x v s₁ σ₁ h1 hx sx => by
    obtain ⟨hs₁, hl₁⟩ := hs.step hl h1
    refine (hr _ _ _ _ _ _ _ _ hs₁ hl₁ hb).bind fun y v' s₂ σ₂ h2 hy sy => ?_
    obtain ⟨hs₂, hl₂⟩ := hs₁.step hl₁ h2
    obtain ⟨z, hz, hq⟩ := h x y v v' s₂ σ₂ hs₂ hl₂ (hx.step h2) hy sx sy
    exact .pure hz hq
theorem one_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {t a wa} {q : X → X} {Q : Val → Prop}
    (ha : DEv K ρ a wa) (h : ∀ x v s' σ', State W c ρ σ' → (∀ y ∈ c.taken, y ∈ s'.taken) → Has M s' σ' x v → Same W t wa v → ∃ z, Has M s' σ' (q x) z ∧ Q z) :
    Gets M (do let x ← r c sure t a; pure (q x)) s σ Q :=
  (hr _ _ _ _ _ _ _ _ hs hl ha).bind fun x v s₁ σ₁ h1 hx sx => by
    obtain ⟨hs₁, hl₁⟩ := hs.step hl h1
    obtain ⟨z, hz, hq⟩ := h x v s₁ σ₁ hs₁ hl₁ hx sx
    exact .pure hz hq
theorem fn_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {f ts es ws} {Q : Val → Prop}
    (hf : "rt." ++ f ∈ builtins) (hc : f ≠ "CharsOf") (hd : DEvs K ρ es ws) (h : ∀ vs, SameL W ts ws vs → ∃ v, Model.rt f vs = some v ∧ Q v) :
    Gets M (do let xs ← all (r c sure) ts es; pure (rt f xs)) s σ Q :=
  (all_does hr hs hl hd).bind fun xs vs s₁ σ₁ h1 hx sx => by
    obtain ⟨hs₁, hl₁⟩ := hs.step hl h1
    obtain ⟨v, hv, hq⟩ := h vs sx
    exact .pure (has_rt hs₁ hl₁ hM hf hc hx hv) hq

theorem prim_inv {o es} (h : DEv K ρ (.prim o es) w) : ∃ ws, DEvs K ρ es ws ∧ gop o ws = some w := Typed.prim_inv h
theorem des1 {a ws} (h : DEvs K ρ [a] ws) : ∃ j, ws = [j] ∧ DEv K ρ a j := Typed.des1 h
theorem des2 {a b ws} (h : DEvs K ρ [a, b] ws) : ∃ j j', ws = [j, j'] ∧ DEv K ρ a j ∧ DEv K ρ b j' := Typed.des2 h

/-- `v.m(u)` is what `o` gives of two values of type `t`. -/
def OpIs (m : String) (o : Op) (t u : Ty) : Prop :=
  ∀ {W : Tree.W} {j j' w v v'}, Same W t j v → Same W t j' v' → gop o [j, j'] = some w → ∃ z, method v m [v'] = some z ∧ Same W u w z
theorem calls_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {m o t u a b} (ho : OpIs m o t u)
    (hw : DEv K ρ (.prim o [a, b]) w) : Gets M (calls r c sure m t a b) s σ (Same W u w) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  exact two_does hr hs hl d1 d2 fun x y v v' s' σ' _ _ hx hy sx sy => by
    obtain ⟨z, h1, h2⟩ := ho sx sy hop
    exact ⟨z, has_method hx (.cons hy .nil) h1, h2⟩
omit [JHost] in
theorem same_bool {b b'} (h : b = b') : Same W boolTy (.bool b) (.bool b') := h ▸ .bool

omit [JHost] in
theorem nat_op {m o} {f : Nat → Nat → Nat} (h : ∀ a b, gop o [.gnat (natOf a), .gnat (natOf b)] = some (.gnat (natOf (f a b))))
    (h' : ∀ a b, method (.nat a) m [.nat b] = some (.nat (f a b))) : OpIs m o .nat .nat := by
  intro W j j' w v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_nat h1
  obtain ⟨b, rfl, rfl⟩ := same_nat h2
  rw [h] at ho; cases ho; exact ⟨_, h' a b, .nat⟩
omit [JHost] in
theorem nat_cmp {m o} {f : Nat → Nat → Bool} (h : ∀ a b, gop o [.gnat (natOf a), .gnat (natOf b)] = some (.bool (f a b)))
    (h' : ∀ a b, method (.nat a) m [.nat b] = some (.bool (f a b))) : OpIs m o .nat boolTy := by
  intro W j j' w v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_nat h1
  obtain ⟨b, rfl, rfl⟩ := same_nat h2
  rw [h] at ho; cases ho; exact ⟨_, h' a b, .bool⟩
omit [JHost] in
theorem int_op {m o} {f : Int → Int → Int} (h : ∀ a b, gop o [.gint (intOwned a), .gint (intOwned b)] = some (.gint (intOwned (f a b))))
    (h' : ∀ a b, method (.int a) m [.int b] = some (.int (f a b))) : OpIs m o .int .int := by
  intro W j j' w v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_int h1
  obtain ⟨b, rfl, rfl⟩ := same_int h2
  rw [h] at ho; cases ho; exact ⟨_, h' a b, .int⟩
omit [JHost] in
theorem int_cmp {m o} {f : Int → Int → Bool} (h : ∀ a b, gop o [.gint (intOwned a), .gint (intOwned b)] = some (.bool (f a b)))
    (h' : ∀ a b, method (.int a) m [.int b] = some (.bool (f a b))) : OpIs m o .int boolTy := by
  intro W j j' w v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_int h1
  obtain ⟨b, rfl, rfl⟩ := same_int h2
  rw [h] at ho; cases ho; exact ⟨_, h' a b, .bool⟩
omit [JHost] in
theorem is_natAdd : OpIs "Add" .natAdd .nat .nat := nat_op (f := (· + ·)) (fun a b => by simp only [gop, natBin natAdd_correct]) fun a b => by simp [method]
omit [JHost] in
theorem is_natSub : OpIs "Sub" .natSub .nat .nat := nat_op (f := (· - ·)) (fun a b => by simp only [gop, natBin natSub_correct]) fun a b => by simp [method]
omit [JHost] in
theorem is_natMul : OpIs "Mul" .natMul .nat .nat := nat_op (f := (· * ·)) (fun a b => by simp only [gop, natBin natMul_correct]) fun a b => by simp [method]
omit [JHost] in
theorem is_natDiv : OpIs "Div" .natDiv .nat .nat := nat_op (f := (· / ·)) (fun a b => by simp only [gop, natBin natDiv_correct]) fun a b => by simp [method]
omit [JHost] in
theorem is_natMod : OpIs "Mod" .natMod .nat .nat := nat_op (f := (· % ·)) (fun a b => by simp only [gop, natBin natMod_correct]) fun a b => by simp [method]
omit [JHost] in
theorem is_natLt : OpIs "Lt" .natLt .nat boolTy := nat_cmp (f := fun a b => decide (a < b)) (fun a b => by simp only [gop, natLt_eq]) fun a b => by simp [method]
omit [JHost] in
theorem is_natLe : OpIs "Le" .natLe .nat boolTy := nat_cmp (f := fun a b => decide (a ≤ b)) (fun a b => by simp only [gop, natLe_eq]) fun a b => by simp [method]
omit [JHost] in
theorem is_intAdd : OpIs "Add" .intAdd .int .int := int_op (f := (· + ·)) (fun a b => by simp only [gop, intBin intAdd_correct]) fun a b => by simp [method]
omit [JHost] in
theorem is_intSub : OpIs "Sub" .intSub .int .int := int_op (f := (· - ·)) (fun a b => by simp only [gop, intBin intSub_correct]) fun a b => by simp [method]
omit [JHost] in
theorem is_intMul : OpIs "Mul" .intMul .int .int := int_op (f := (· * ·)) (fun a b => by simp only [gop, intBin intMul_correct]) fun a b => by simp [method]
omit [JHost] in
theorem is_intDiv : OpIs "Div" .intDiv .int .int := int_op (f := (· / ·)) (fun a b => by simp only [gop, intBin intDiv_correct]) fun a b => by simp [method]
omit [JHost] in
theorem is_intMod : OpIs "Mod" .intMod .int .int := int_op (f := (· % ·)) (fun a b => by simp only [gop, intBin intMod_correct]) fun a b => by simp [method]
omit [JHost] in
theorem is_intLt : OpIs "Lt" .intLt .int boolTy := int_cmp (f := fun a b => decide (a < b)) (fun a b => by simp only [gop, intLt_eq]) fun a b => by simp [method]
omit [JHost] in
theorem is_intLe : OpIs "Le" .intLe .int boolTy := int_cmp (f := fun a b => decide (a ≤ b)) (fun a b => by simp only [gop, intLe_eq]) fun a b => by simp [method]

end Leanto.Backend.Go.Tree
