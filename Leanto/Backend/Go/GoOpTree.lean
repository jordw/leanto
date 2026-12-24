import Leanto.Backend.Go.GoCallProof
/-!
# Each operation's tree

`op_does`: what `exOp` writes of an operation gives what the operation gives.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open RuntimeGo
open Check.Read Model
attribute [local instance] goLang

variable [JHost] {W : W} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {w : J} {s : Out} {sure : Bool}

/-! ## Operators -/

/-- `v s v'` is what `o` gives of two values of type `t`. -/
def BinIs (s : String) (o : Op) (t u : Ty) : Prop :=
  ∀ {W : Tree.W} {j j' w v v'}, Same W t j v → Same W t j' v' → gop o [j, j'] = some w → ∃ z, binop s v v' = some z ∧ Same W u w z
theorem arith_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {m o t u a b} (hm : m ≠ "&&" ∧ m ≠ "||")
    (ho : BinIs m o t u) (hw : DEv K ρ (.prim o [a, b]) w) : Gets M (arith r c sure m t a b) s σ (Same W u w) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  exact two_does hr hs hl d1 d2 fun x y v v' s' σ' _ _ hx hy sx sy => by
    obtain ⟨z, h1, h2⟩ := ho sx sy hop
    exact ⟨z, has_bin hm hx hy h1, h2⟩
omit [JHost] in
theorem is_natEq : BinIs "==" .natEq .nat boolTy := by
  intro W j j' w v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_nat h1
  obtain ⟨b, rfl, rfl⟩ := same_nat h2
  simp only [gop, natEq_eq] at ho; cases ho
  exact ⟨.bool (decide (a = b)), by simp [binop, like, plainEq], .bool⟩
omit [JHost] in
theorem is_intEq : BinIs "==" .intEq .int boolTy := by
  intro W j j' w v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_int h1
  obtain ⟨b, rfl, rfl⟩ := same_int h2
  simp only [gop, intEq_eq] at ho; cases ho
  exact ⟨.bool (decide (a = b)), by simp [binop, like, plainEq], .bool⟩
omit [JHost] in
theorem is_strEq : BinIs "==" .strEq .str boolTy := by
  intro W j j' w v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_str h1
  obtain ⟨b, rfl, rfl⟩ := same_str h2
  simp only [gop] at ho; cases ho
  exact ⟨.bool (decide (a = b)), by simp [binop, like, plainEq], .bool⟩
omit [JHost] in
theorem is_append : BinIs "+" .strAppend .str .str := by
  intro W j j' w v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_str h1
  obtain ⟨b, rfl, rfl⟩ := same_str h2
  simp only [gop] at ho; cases ho
  exact ⟨.str (a ++ b), by simp [binop, like], .str⟩

/-! ## Machine numbers -/

omit [JHost] in
theorem mod_lt' {a k : Nat} : a % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
omit [JHost] in
theorem width_is {k} (h : ToJS.width k = true) : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 := by simp [ToJS.width] at h; omega
omit [JHost] in
theorem width_name {k} (h : ToJS.width k = true) : Model.width (uint k) = some k ∧ uint k ∈ ["uint8", "uint16", "uint32", "uint64", "rune"] := by
  rcases width_is h with rfl | rfl | rfl | rfl <;> decide
theorem has_same (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (hM : World W K M) {k n x b} (h : Has M s σ x (.u k n)) :
    Has M s σ (same b x) (.u k n) := by
  cases b
  · exact h
  · exact has_rt hs hl hM (by decide) (by decide) (.cons h .nil) (by simp [Model.rt, Model.rt.one])
theorem wrap_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {k m o a b} {f : Nat → Nat → Nat}
    (hm : m ≠ "&&" ∧ m ≠ "||")
    (ho : ∀ i j, i < 2 ^ k → j < 2 ^ k → gop o [.num i, .num j] = some (.num (f i j)) ∧ f i j < 2 ^ k ∧ binop m (.u k i) (.u k j) = some (.u k (f i j)))
    (hw : DEv K ρ (.prim o [a, b]) w) : Gets M (exWrap r c sure k m a b) s σ (Same W (.u k) w) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  exact two_does (q := fun x y => .bin m (same (isConst a && isConst b) x) y) hr hs hl d1 d2 fun x y v v' s' σ' hs' hl' hx hy sx sy => by
    obtain ⟨i, hi, rfl, rfl⟩ := same_u sx
    obtain ⟨j, hj, rfl, rfl⟩ := same_u sy
    obtain ⟨a1, a2, a3⟩ := ho i j hi hj
    rw [a1] at hop; cases hop
    exact ⟨_, has_bin hm (has_same hs' hl' hM hx) hy a3, .u a2⟩
theorem sub_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {k a b}
    (hw : DEv K ρ (.prim (.uSub k) [a, b]) w) : Gets M (exWrap r c sure k "-" a b) s σ (Same W (.u k) w) :=
  wrap_does (f := fun i j => (((i : Int) - j) % 2 ^ k).toNat) hM hr hs hl (by simp)
    (fun i j _ hj => ⟨rfl, by rw [sub_mod hj, Int.toNat_natCast]; exact mod_lt', by simp [binop, like]⟩) hw
omit [JHost] in
theorem mask {k n : Nat} (hk : ToJS.width k = true) : n &&& (k - 1) = n % k := by
  rcases width_is hk with rfl | rfl | rfl | rfl
  · exact Nat.and_two_pow_sub_one_eq_mod n 3
  · exact Nat.and_two_pow_sub_one_eq_mod n 4
  · exact Nat.and_two_pow_sub_one_eq_mod n 5
  · exact Nat.and_two_pow_sub_one_eq_mod n 6
omit [JHost] in
theorem small_width {k n : Nat} (hk : ToJS.width k = true) (h : n < k) : n < 2 ^ k := by
  rcases width_is hk with rfl | rfl | rfl | rfl <;> omega
omit [JHost] in
theorem like_u {k n m : Nat} (h : n < 2 ^ k) : like (.u k m) (.lit n) = some (.u k n) := by
  simp only [like]; rw [ite_eq_left]; rfl
  refine ⟨by omega, ?_⟩; exact_mod_cast h
theorem lit_num {k i nat} (hk : ToJS.width k = true) (h : DEv K ρ (.prim (.uOfNat k) [.big i nat]) w) : w = .num (i.toNat % 2 ^ k) := by
  obtain ⟨_, hd, ho⟩ := prim_inv h
  obtain ⟨_, rfl, h1⟩ := des1 hd
  cases h1; cases nat
  · cases ho
  · replace ho : some (J.num (natLow64 (natOf i.toNat) % 2 ^ k)) = some w := ho
    cases ho; rw [low_mod (width_le hk).2]
theorem shr_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {k a b} (hk : ToJS.width k = true)
    (hw : DEv K ρ (.prim (.uShr k) [a, b]) w) : Gets M (exShr r c sure k a b) s σ (Same W (.u k) w) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  have h0 := (width_le hk).1
  refine (hr _ _ _ _ _ _ _ _ hs hl d1).bind fun x v s₁ σ₁ h1 hx sx => ?_
  obtain ⟨hs₁, hl₁⟩ := hs.step hl h1
  obtain ⟨i, hi, rfl, rfl⟩ := same_u sx
  -- what it is shifted by, below the width
  have by' : Gets M (exBy r c sure k b) s₁ σ₁ (fun z => ∃ m, m < k ∧ (z = .u k m ∨ z = .lit m) ∧ w = .num (i >>> m)) := by
    unfold exBy; split
    · split
      · rename_i e; subst e
        have := lit_num hk d2; subst this
        cases hop
        exact .pure (fun _ _ => ev_int) ⟨_, Nat.mod_lt _ h0, .inr rfl, rfl⟩
      · exact .none
    · refine one_does (q := fun y => .bin "&" y (.int (k - 1))) hr hs₁ hl₁ d2 fun y v s₂ σ₂ _ _ hy sy => ?_
      obtain ⟨j, hj, rfl, rfl⟩ := same_u sy
      cases hop
      refine ⟨.u k (j % k), has_bin (by simp) hy (fun _ _ => ev_int) ?_, _, Nat.mod_lt _ h0, .inl rfl, rfl⟩
      unfold binop; rw [like_u (small_width hk (by omega))]; simp [like, mask hk]
  refine by'.bind fun y v s₂ σ₂ h2 hy sy => ?_
  obtain ⟨hs₂, hl₂⟩ := hs₁.step hl₁ h2
  obtain ⟨m, hm, sy, rfl⟩ := sy
  refine .pure (v := .u k (i >>> m)) (has_bin (by simp) (has_same hs₂ hl₂ hM (hx.step h2)) hy ?_) (.u (shr_lt _ hi))
  rcases sy with rfl | rfl
  · simp [binop, like]
  · unfold binop; rw [like_u (small_width hk hm)]; simp [like]

theorem conv_does (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (hM : World W K M) {k n : Nat} {x v} (hk : ToJS.width k = true)
    (hv : v = .chr n ∨ ∃ k', v = .u k' n) (h : Has M s σ x v) : Has M s σ (conv (uint k) x) (.u k (n % 2 ^ k)) := by
  refine has_conv hs hl hM (width_name hk).2 h ?_
  rcases hv with rfl | ⟨k', rfl⟩ <;> simp only [convert, (width_name hk).1]
theorem ofNat_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {k a} (hk : ToJS.width k = true)
    (hw : DEv K ρ (.prim (.uOfNat k) [a]) w) : Gets M (exOfNat r c sure k a) s σ (Same W (.u k) w) := by
  unfold exOfNat; split
  · cases lit_num hk hw
    refine .pure (has_conv hs hl hM (width_name hk).2 (fun _ _ => ev_int) ?_) (.u mod_lt')
    simp only [convert, (width_name hk).1]; exact like_u mod_lt'
  · obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    obtain ⟨_, hd, hop'⟩ := prim_inv d1
    obtain ⟨_, rfl, d2⟩ := des1 hd
    refine one_does (q := conv (uint k)) hr hs hl d2 fun x v s₁ σ₁ hs₁ hl₁ hx sx => ?_
    obtain ⟨n, hv, rfl, rfl⟩ := same_chr sx
    simp only [gop] at hop'; split at hop' <;> cases hop'
    rename_i h64
    rw [small_nat h64] at hop
    cases hop; rw [low_mod (width_le hk).2]
    exact ⟨_, conv_does hs₁ hl₁ hM hk (.inl rfl) hx, .u mod_lt'⟩
  · obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    obtain ⟨_, hd, hop'⟩ := prim_inv d1
    obtain ⟨_, rfl, d2⟩ := des1 hd
    refine one_does (q := conv (uint k)) hr hs hl d2 fun x v s₁ σ₁ hs₁ hl₁ hx sx => ?_
    obtain ⟨n, hn, rfl, rfl⟩ := same_u sx
    simp only [gop] at hop'; split at hop' <;> cases hop'
    rename_i h64
    rw [small_nat h64] at hop
    cases hop; rw [low_mod (width_le hk).2]
    exact ⟨_, conv_does hs₁ hl₁ hM hk (.inr ⟨_, rfl⟩) hx, .u mod_lt'⟩
  · obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    refine one_does (q := fun x => if k == 64 then meth x "Low64" else conv (uint k) (meth x "Low64")) hr hs hl d1 fun x v s₁ σ₁ hs₁ hl₁ hx sx => ?_
    obtain ⟨n, rfl, rfl⟩ := same_nat sx
    cases hop; rw [low_mod (width_le hk).2]
    have h64 : Has M s₁ σ₁ (meth x "Low64") (.u 64 (n % 2 ^ 64)) := has_method hx .nil (by simp [method])
    refine ⟨.u k (n % 2 ^ k), ?_, .u mod_lt'⟩
    split
    · rename_i e; have e := eq_of_beq e; subst e; exact h64
    · have := conv_does hs₁ hl₁ hM hk (.inr ⟨_, rfl⟩) h64
      rwa [show n % 2 ^ 64 % 2 ^ k = n % 2 ^ k from Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (width_le hk).2)] at this
theorem natOf_does (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (hM : World W K M) {n : Nat} {x} (h : Has M s σ x (.u 64 n)) :
    Has M s σ (rt "NatOf" [x]) (.nat n) := has_rt hs hl hM (by decide) (by decide) (.cons h .nil) (by simp [Model.rt])
theorem toNat_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {k a}
    (hw : DEv K ρ (.prim (.uToNat k) [a]) w) :
    Gets M (do let x ← r c sure (.u k) a; pure (rt "NatOf" [if k == 64 then x else conv "uint64" x])) s σ (Same W .nat w) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, rfl, d1⟩ := des1 hd
  refine one_does (q := fun x => rt "NatOf" [if k == 64 then x else conv "uint64" x]) hr hs hl d1 fun x v s₁ σ₁ hs₁ hl₁ hx sx => ?_
  obtain ⟨n, hn, rfl, rfl⟩ := same_u sx
  simp only [gop] at hop; split at hop <;> cases hop
  rename_i h64
  rw [small_nat h64]
  refine ⟨_, natOf_does hs₁ hl₁ hM ?_, .nat⟩
  split
  · rename_i e; have e := eq_of_beq e; subst e; exact hx
  · have := conv_does (k := 64) hs₁ hl₁ hM (by decide) (.inr ⟨_, rfl⟩) hx
    rwa [Nat.mod_eq_of_lt h64] at this
theorem ofChar_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {a}
    (hw : DEv K ρ (.prim .charToNat [a]) w) :
    Gets M (do let x ← r c sure .char a; pure (rt "NatOf" [conv "uint64" x])) s σ (Same W .nat w) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, rfl, d1⟩ := des1 hd
  refine one_does (q := fun x => rt "NatOf" [conv "uint64" x]) hr hs hl d1 fun x v s₁ σ₁ hs₁ hl₁ hx sx => ?_
  obtain ⟨n, hn, rfl, rfl⟩ := same_chr sx
  simp only [gop] at hop; split at hop <;> cases hop
  rename_i h64
  rw [small_nat h64]
  refine ⟨_, natOf_does hs₁ hl₁ hM ?_, .nat⟩
  have := conv_does (k := 64) hs₁ hl₁ hM (by decide) (.inl rfl) hx
  rwa [Nat.mod_eq_of_lt h64] at this

/-! ## Arrays -/

omit [JHost] in
theorem arr_type {a u} (h : arrOf a = some u) : a = .arr u := by unfold arrOf at h; split at h <;> cases h; rfl
omit [JHost] in
theorem arr_of_some {t} (h : (arrOf t).isSome = true) : ∃ u, t = .arr u := by
  obtain ⟨u, h⟩ := Option.isSome_iff_exists.1 h; exact ⟨u, arr_type h⟩
theorem on_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {e} (hw : DEv K ρ e w) :
    Gets M (on r c sure e) s σ (fun v => ∃ t, ty c e = some t ∧ Same W t w v) := by
  unfold on; exact .of fun t ht => (hr _ _ _ _ _ _ _ _ hs hl hw).imp fun v hv => ⟨t, ht, hv⟩
theorem index_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {i j} (hw : DEv K ρ i (.gnat j)) :
    Gets M (exIndex r c sure i) s σ (fun v => v = .index j.val ∨ v = .lit j.val) := by
  unfold exIndex; split
  · rename_i n nat
    split
    · rename_i h0
      generalize hg : J.gnat j = g at hw
      cases hw; cases nat
      · cases hg
      · have hg : J.gnat j = J.gnat (natOf n.toNat) := hg
        cases hg; rw [(natOf_spec _).2]
        exact .pure (fun _ _ => ev_int) (.inr rfl)
    · exact .none
  · refine one_does (q := fun x => meth x "Int") hr hs hl hw fun x v s₁ σ₁ _ _ hx sx => ?_
    obtain ⟨n, e, rfl⟩ := same_nat sx
    cases e; rw [(natOf_spec _).2]
    exact ⟨_, has_method hx .nil (by simp [method]), .inl rfl⟩
theorem get_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {a i u} (hu : (ty c a).bind arrOf = some u)
    (hw : DEv K ρ (.prim .arrGet [a, i]) w) :
    Gets M (do let y ← exIndex r c sure i; let x ← on r c sure a; pure (.idx x y)) s σ (Same W u w) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨ja, ji, rfl, d1, d2⟩ := des2 hd
  obtain ⟨js, g, rfl, rfl, hg⟩ : ∃ js g, ja = .arr js ∧ ji = .gnat g ∧ js[g.val]? = some w := by
    cases ja <;> cases ji <;> first | (cases hop; done) | exact ⟨_, _, rfl, rfl, hop⟩
  refine (index_does hr hs hl d2).bind fun y vi s₁ σ₁ h1 hy sy => ?_
  obtain ⟨hs₁, hl₁⟩ := hs.step hl h1
  refine (on_does hr hs₁ hl₁ d1).bind fun x v s₂ σ₂ h2 hx sx => ?_
  obtain ⟨t', ht, sx⟩ := sx
  rw [ht] at hu; cases arr_type hu
  obtain ⟨_, vs, e, rfl, b⟩ := same_arr sx
  cases e
  obtain ⟨v, h3, h4⟩ := b.get hg
  exact .pure (fun _ hm => ev_index (hx _ hm) ((hy.step h2) _ hm) ⟨_, sy, h3⟩) h4

/-! ## All of them -/

omit [JHost] in
theorem chars_type (hs : State W c ρ σ) {t} (h : (kindOf c t == some .chars) = true) : Chars W t := by
  unfold kindOf at h
  rw [hs.data] at h
  cases hd : W.data t with
  | none => rw [hd] at h; cases h
  | some d => rw [hd] at h; exact ⟨d, hd, by simpa using h⟩
omit [JHost] in
theorem list_type (hs : State W c ρ σ) {t u} (h : elemOf c t = some u) :
    (Chars W t ∧ u = .char) ∨ (¬ (kindOf c t == some .chars) = true ∧ ∃ d n k, W.data t = some d ∧ d.kind = .list ∧ d.ctors = [n, (k, [("head", u), ("tail", t)])]) := by
  obtain ⟨d, n, k, hd, hc, hk | ⟨hk, hu⟩⟩ := elem_of hs.w hs.ok h
  · refine .inr ⟨?_, d, n, k, hd, hk, hc⟩
    unfold kindOf; rw [hs.data, hd]; simp [hk]
  · exact .inl ⟨⟨d, hd, hk⟩, hu⟩
omit [JHost] in
/-- `rt.CharsOf(x...)` -/
theorem has_charsOf (_hs : State W c ρ σ) (_hl : ∀ y ∈ c.taken, y ∈ s.taken) {x vs cs} (h : Has M s σ x (.arr vs)) (hv : runes vs = some cs) :
    Has M s σ (rt "CharsOf" [.dots x]) (.chars cs) := fun _ hm => ev_dots (h _ hm) hv

theorem op_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {o es}
    (ht : loose (.prim o es) = true ∨ ty c (.prim o es) = some t) (hw : DEv K ρ (.prim o es) w) : Gets M (exOp r c sure t o es) s σ (Same W t w) := by
  have hc := hs.w; have hW := hs.ok
  unfold exOp
  dsimp only
  split
  all_goals try (rw [ty.eq_def] at ht; simp only [loose, Bool.false_eq_true, false_or, Option.some.injEq] at ht; subst ht)
  all_goals try first
    | exact calls_does hr hs hl is_natAdd hw | exact calls_does hr hs hl is_intAdd hw
    | exact calls_does hr hs hl is_natSub hw | exact calls_does hr hs hl is_intSub hw
    | exact calls_does hr hs hl is_natMul hw | exact calls_does hr hs hl is_intMul hw
    | exact calls_does hr hs hl is_natDiv hw | exact calls_does hr hs hl is_intDiv hw
    | exact calls_does hr hs hl is_natMod hw | exact calls_does hr hs hl is_intMod hw
    | exact calls_does hr hs hl is_natLt hw | exact calls_does hr hs hl is_intLt hw
    | exact calls_does hr hs hl is_natLe hw | exact calls_does hr hs hl is_intLe hw
    | exact arith_does hr hs hl (by simp) is_natEq hw | exact arith_does hr hs hl (by simp) is_intEq hw
    | exact arith_does hr hs hl (by simp) is_strEq hw | exact arith_does hr hs hl (by simp) is_append hw
  all_goals obtain ⟨ws, hd, hop⟩ := prim_inv hw
  · -- intOfNat
    obtain ⟨_, rfl, d1⟩ := des1 hd
    refine one_does (q := fun x => meth x "ToInt") hr hs hl d1 fun x v s₁ σ₁ _ _ hx sx => ?_
    obtain ⟨n, rfl, rfl⟩ := same_nat sx
    cases hop
    have := natToInt_correct _ (natOf_spec n).1
    rw [(natOf_spec n).2] at this
    exact ⟨.int n, has_method hx .nil (by simp [method]), by rw [int_uniq this]; exact .int⟩
  · -- intToNat
    obtain ⟨_, rfl, d1⟩ := des1 hd
    refine one_does (q := fun x => meth x "ToNat") hr hs hl d1 fun x v s₁ σ₁ _ _ hx sx => ?_
    obtain ⟨n, rfl, rfl⟩ := same_int sx
    cases hop
    have := intToNat_correct _ (intOwned_spec n).1
    rw [(intOwned_spec n).2] at this
    exact ⟨.nat n.toNat, has_method hx .nil (by simp [method]), by rw [nat_uniq this]; exact .nat⟩
  · split
    · rename_i hk; exact ofNat_does hM hr hs hl hk hw
    · exact .none
  · exact toNat_does hM hr hs hl hw
  · exact ofChar_does hM hr hs hl hw
  · exact wrap_does hM hr hs hl (by simp) (fun i j _ _ => ⟨rfl, mod_lt', by simp [binop, like]⟩) hw
  · exact sub_does hM hr hs hl hw
  · exact wrap_does hM hr hs hl (by simp) (fun i j _ _ => ⟨rfl, mod_lt', by simp [binop, like]⟩) hw
  · exact wrap_does hM hr hs hl (by simp) (fun i j hi hj => ⟨rfl, Nat.xor_lt_two_pow hi hj, by simp [binop, like]⟩) hw
  · split
    · rename_i hk; exact shr_does hM hr hs hl hk hw
    · exact .none
  · exact fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_strLt h hop
  · split
    · rename_i hk; exact fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_chars hW (chars_type hs hk) h hop
    · exact .none
  · split
    · rename_i hk; exact fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_string hW (chars_type hs hk) h hop
    · exact .none
  · -- natRepr
    obtain ⟨_, rfl, d1⟩ := des1 hd
    refine one_does (q := fun x => meth x "String") hr hs hl d1 fun x v s₁ σ₁ _ _ hx sx => ?_
    obtain ⟨n, rfl, rfl⟩ := same_nat sx
    cases hop
    rw [goNatString_spec (natOf_spec n).1, (natOf_spec n).2]
    exact ⟨_, has_method hx .nil (by simp [method]), .str⟩
  · exact fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_charOf h hop
  · cases hd; cases hop
    exact .pure (fun _ _ => ev_obj (vs := []) evl_nil rfl (by simp [make])) (.arr .nil)
  · exact .of fun u _ => fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_len h hop
  · exact get_does hr hs hl (by simpa [loose, ty.eq_def c (.prim ..)] using ht) hw
  · refine .of fun u hu => ?_
    cases arr_type hu
    exact fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_set h hop
  · refine .of fun u hu => ?_
    cases arr_type hu
    exact fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_push h hop
  · split
    · rename_i hu; obtain ⟨u, rfl⟩ := arr_of_some hu
      exact fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_append h hop
    · exact .none
  · split
    · rename_i hu; obtain ⟨u, rfl⟩ := arr_of_some hu
      exact fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_slice h hop
    · exact .none
  · -- listRevAppend
    split
    · exact .none
    rename_i hu
    obtain ⟨u, hu⟩ : ∃ u, elemOf c t = some u := by cases h : elemOf c t; simp [h] at hu; exact ⟨_, rfl⟩
    obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
    rcases list_type hs hu with ⟨hch, _⟩ | ⟨hn, d, n, k, h1, h2, h3⟩
    · have hk : (kindOf c t == some .chars) = true := by
        obtain ⟨d, h1, h2⟩ := hch; unfold kindOf; rw [hs.data, h1]; simp [h2]
      rw [ite_eq_left hk]
      split
      · cases d2
        exact fn_does hM hr hs hl (by decide) (by decide) (.cons d1 .nil) fun vs h => rt_reverseChars1 hW hch h hop
      · exact fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_reverseChars hW hch h hop
    · rw [ite_eq_right hn]
      split
      · cases d2
        exact fn_does hM hr hs hl (by decide) (by decide) (.cons d1 .nil) fun vs h => rt_reverse1 hW h1 h2 h3 h hop
      · exact fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_reverse hW h1 h2 h3 h hop
  · refine .of fun u hu => ?_
    cases arr_type hu
    split
    · rename_i hu
      rcases list_type hs hu with ⟨hch, rfl⟩ | ⟨hn, d, n, k, h1, h2, h3⟩
      · have hk : (kindOf c (listOf .char) == some .chars) = true := by
          obtain ⟨d, h1, h2⟩ := hch; unfold kindOf; rw [hs.data, h1]; simp [h2]
        rw [ite_eq_left hk]
        exact fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_sliceOfChars hW hch h hop
      · rw [ite_eq_right hn]
        exact fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_ofList hW h1 h2 h3 h hop
    · exact .none
  · refine .of fun u hu => ?_
    rcases list_type hs hu with ⟨hch, rfl⟩ | ⟨hn, d, n, k, h1, h2, h3⟩
    · have hk : (kindOf c t == some .chars) = true := by
        obtain ⟨d, h1, h2⟩ := hch; unfold kindOf; rw [hs.data, h1]; simp [h2]
      rw [ite_eq_left hk]
      obtain ⟨_, rfl, d1⟩ := des1 hd
      refine one_does (q := fun x => rt "CharsOf" [.dots x]) hr hs hl d1 fun x v s₁ σ₁ hs₁ hl₁ hx sx => ?_
      obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr sx
      obtain ⟨cs, rfl, rfl, hv⟩ := nums_each b
      cases hop
      exact ⟨.chars cs, has_charsOf hs₁ hl₁ hx (runes_of cs), chars_same hW hch hv⟩
    · rw [ite_eq_right hn]
      exact fn_does hM hr hs hl (by decide) (by decide) hd fun vs h => rt_toList h1 h2 h3 h hop
  · exact .none

end Leanto.Backend.Go.Tree
