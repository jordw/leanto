import Leanto.Backend.Go.GoCallProof
import Leanto.Backend.Typed.OpsProof
/-!
# Each operation's tree

`op_does`: what `exOp` writes of an operation gives what the operation gives (via `Typed.op_does`).
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open RuntimeGo
open Check.Code Model
attribute [local instance] goLang goOps

variable [JHost] {W : W} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {w : J} {s : Out} {sure : Bool}

/-! ## Operators -/

/-- `v s v'` is what `o` gives of two values of type `t`. -/
def BinIs (s : String) (o : Op) (t u : Ty) : Prop :=
  ∀ {W : Tree.W} {j j' w v v'}, Same W t j v → Same W t j' v' → gop o [j, j'] = some w → ∃ z, binop s v v' = some z ∧ Same W u w z

theorem arith_does1 {r' : Ty → JE → G X} (hr : goSem.Good1 W K M c r') (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken)
    {m o t u a b} (hm : m ≠ "&&" ∧ m ≠ "||") (ho : BinIs m o t u) (hw : DEv K ρ (.prim o [a, b]) w) :
    Gets M (do let x ← r' t a; let y ← r' t b; pure (.bin m x y)) s σ (Same W u w) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  exact goSem.two_does hr hs hl d1 d2 fun x y v v' s' σ' _ _ hx hy sx sy => by
    obtain ⟨z, h1, h2⟩ := ho sx sy hop
    exact ⟨z, has_bin hm hx hy h1, h2⟩

theorem arith_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {m o t u a b} (hm : m ≠ "&&" ∧ m ≠ "||")
    (ho : BinIs m o t u) (hw : DEv K ρ (.prim o [a, b]) w) : Gets M (arith r c sure m t a b) s σ (Same W u w) :=
  arith_does1 (fun t e s ρ σ w hs hl hw => hr c sure t e s ρ σ w hs hl hw) hs hl hm ho hw

theorem calls_does1 {r' : Ty → JE → G X} (hr : goSem.Good1 W K M c r') (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken)
    {m o t u a b} (ho : OpIs m o t u) (hw : DEv K ρ (.prim o [a, b]) w) :
    Gets M (do let x ← r' t a; let y ← r' t b; pure (meth x m [y])) s σ (Same W u w) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  exact goSem.two_does hr hs hl d1 d2 fun x y v v' s' σ' _ _ hx hy sx sy => by
    obtain ⟨z, h1, h2⟩ := ho sx sy hop
    exact ⟨z, has_method hx (.cons hy .nil) h1, h2⟩

omit [JHost] in
private theorem go_all_eq (r' : Ty → JE → G X) : ∀ ts es, all r' ts es = goEff.all r' ts es
  | [], [] => rfl
  | _ :: ts, _ :: es => by simp only [all, Typed.Eff.all, go_all_eq r' ts es]
  | [], _ :: _ | _ :: _, [] => rfl

theorem fn_does1 (hM : World W K M) {r' : Ty → JE → G X} (hr : goSem.Good1 W K M c r') (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken)
    {f ts es ws} {Q : Val → Prop} (hf : "rt." ++ f ∈ builtins) (hc : f ≠ "CharsOf") (hd : DEvs K ρ es ws)
    (h : ∀ vs, SameL W ts ws vs → ∃ v, Model.rt f vs = some v ∧ Q v) :
    Gets M (do let xs ← all r' ts es; pure (rt f xs)) s σ Q := by
  rw [go_all_eq]
  exact (goSem.all_does hr hs hl hd).bind fun xs vs s₁ σ₁ h1 hx sx => by
    obtain ⟨hs₁, hl₁⟩ := State.step hs hl h1
    obtain ⟨v, hv, hq⟩ := h vs sx
    exact .pure (has_rt hs₁ hl₁ hM hf hc hx hv) hq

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

/-! ## Machine numbers -/

omit [JHost] in
theorem width_name {k} (h : ToJS.width k = true) : Model.width (uint k) = some k ∧ uint k ∈ ["uint8", "uint16", "uint32", "uint64", "rune"] := by
  rcases width_is h with rfl | rfl | rfl | rfl <;> decide
theorem has_same (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (hM : World W K M) {k n x b} (h : Has M s σ x (.u k n)) :
    Has M s σ (same b x) (.u k n) := by
  cases b
  · exact h
  · exact has_rt hs hl hM (by decide) (by decide) (.cons h .nil) (by simp [Model.rt, Model.rt.one])
theorem wrap_does1 (hM : World W K M) {r' : Ty → JE → G X} (hr : goSem.Good1 W K M c r') (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken)
    {k m o a b} {f : Nat → Nat → Nat} (hm : m ≠ "&&" ∧ m ≠ "||")
    (ho : ∀ i j, i < 2 ^ k → j < 2 ^ k → gop o [.num i, .num j] = some (.num (f i j)) ∧ f i j < 2 ^ k ∧ binop m (.u k i) (.u k j) = some (.u k (f i j)))
    (hw : DEv K ρ (.prim o [a, b]) w) :
    Gets M (do let x ← r' (.u k) a; let y ← r' (.u k) b; pure (.bin m (same (isConst a && isConst b) x) y)) s σ (Same W (.u k) w) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  exact goSem.two_does (q := fun x y => .bin m (same (isConst a && isConst b) x) y) hr hs hl d1 d2 fun x y v v' s' σ' hs' hl' hx hy sx sy => by
    obtain ⟨i, hi, rfl, rfl⟩ := same_u sx
    obtain ⟨j, hj, rfl, rfl⟩ := same_u sy
    obtain ⟨a1, a2, a3⟩ := ho i j hi hj
    rw [a1] at hop; cases hop
    exact ⟨_, has_bin hm (has_same hs' hl' hM hx) hy a3, .u a2⟩
omit [JHost] in
theorem like_u {k n m : Nat} (h : n < 2 ^ k) : like (.u k m) (.lit n) = some (.u k n) := by
  simp only [like]; rw [ite_eq_left]; rfl
  refine ⟨by omega, ?_⟩; exact_mod_cast h
theorem conv_does (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (hM : World W K M) {k n : Nat} {x v} (hk : ToJS.width k = true)
    (hv : v = .chr n ∨ ∃ k', v = .u k' n) (h : Has M s σ x v) : Has M s σ (conv (uint k) x) (.u k (n % 2 ^ k)) := by
  refine has_conv hs hl hM (width_name hk).2 h ?_
  rcases hv with rfl | ⟨k', rfl⟩ <;> simp only [convert, (width_name hk).1]
theorem natOf_does (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (hM : World W K M) {n : Nat} {x} (h : Has M s σ x (.u 64 n)) :
    Has M s σ (rt "NatOf" [x]) (.nat n) := has_rt hs hl hM (by decide) (by decide) (.cons h .nil) (by simp [Model.rt])

/-! ## Arrays and lists -/

theorem on_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {e} (hw : DEv K ρ e w) :
    Gets M (on r c sure e) s σ (fun v => ∃ t, ty c e = some t ∧ Same W t w v) := by
  unfold on; exact .of fun t ht => (hr _ _ _ _ _ _ _ _ hs hl hw).imp fun v hv => ⟨t, ht, hv⟩

theorem index_does1 {r' : Ty → JE → G X} (hr : goSem.Good1 W K M c r') (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {i j} (hw : DEv K ρ i (.gnat j)) :
    Gets M (exIndex1 r' i) s σ (fun v => v = .index j.val ∨ v = .lit j.val) := by
  unfold exIndex1; cases i with
  | big n nat =>
    dsimp only; split
    · generalize hg : J.gnat j = g at hw
      cases hw; cases nat
      · cases hg
      · have hg : J.gnat j = J.gnat (natOf n.toNat) := hg
        cases hg; rw [(natOf_spec _).2]
        exact .pure (fun _ _ => ev_int) (.inr rfl)
    · exact .none
  | _ =>
    refine goSem.one_does (q := fun x => meth x "Int") hr hs hl hw fun x v s₁ σ₁ _ _ hx sx => ?_
    obtain ⟨n, e, rfl⟩ := same_nat sx
    cases e; rw [(natOf_spec _).2]
    exact ⟨_, has_method hx .nil (by simp [method]), .inl rfl⟩

omit [JHost] in
theorem chars_type (hs : State W c ρ σ) {t} (h : (kindOf c t == some .chars) = true) : Chars W t := by
  unfold kindOf at h; rw [hs.data] at h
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

/-! ## `Typed.OpLaws` for Go -/

theorem goOpLaws (hM : World W K M) :
    @Typed.OpLaws goEff Val String String X _ goModSpec goSem goOpWr
      (fun k m v => v = .u k m ∨ v = .lit m) goLang goOps _ W K M where
  jnat_eq _ := rfl
  jint_eq _ := rfl
  u_eq _ _ := rfl
  uOfNat_int_none _ _ := rfl
  uToNat_val k n w _ hop := by
    simp only [Lang.op, gop] at hop; split at hop <;> cases hop
    rename_i h64; exact ⟨h64, by rw [small_nat h64]; rfl⟩
  charToNat_val n w _ hop := by
    simp only [Lang.op, gop] at hop; split at hop <;> cases hop
    rename_i h64; exact ⟨h64, by rw [small_nat h64]; rfl⟩
  natBin_ok hr hs hl hres hw := by
    rename_i o _ _ _ _
    cases o <;> simp only [Typed.natBinRes] at hres <;> try cases hres
    · exact calls_does1 hr hs hl is_natAdd hw
    · exact calls_does1 hr hs hl is_natSub hw
    · exact calls_does1 hr hs hl is_natMul hw
    · exact calls_does1 hr hs hl is_natDiv hw
    · exact calls_does1 hr hs hl is_natMod hw
    · exact calls_does1 hr hs hl is_natLt hw
    · exact calls_does1 hr hs hl is_natLe hw
    · exact arith_does1 hr hs hl (by simp) is_natEq hw
  intBin_ok hr hs hl hres hw := by
    rename_i o _ _ _ _
    cases o <;> simp only [Typed.intBinRes] at hres <;> try cases hres
    · exact calls_does1 hr hs hl is_intAdd hw
    · exact calls_does1 hr hs hl is_intSub hw
    · exact calls_does1 hr hs hl is_intMul hw
    · exact calls_does1 hr hs hl is_intDiv hw
    · exact calls_does1 hr hs hl is_intMod hw
    · exact calls_does1 hr hs hl is_intLt hw
    · exact calls_does1 hr hs hl is_intLe hw
    · exact arith_does1 hr hs hl (by simp) is_intEq hw
  strEq_ok hr hs hl hw := arith_does1 hr hs hl (by simp) is_strEq hw
  strLt_ok hr hs hl hw := by
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    exact fn_does1 hM hr hs hl (by decide) (by decide) hd fun vs h => rt_strLt h hop
  strAppend_ok _ _ hx hy := has_bin (by simp) hx hy (by simp [binop, like])
  intOfNat_ok hr hs hl hw := by
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    refine goSem.one_does (q := fun x => meth x "ToInt") hr hs hl d1 fun x v s₁ σ₁ _ _ hx sx => ?_
    obtain ⟨n, rfl, rfl⟩ := same_nat sx
    cases hop
    have := natToInt_correct _ (natOf_spec n).1
    rw [(natOf_spec n).2] at this
    exact ⟨.int n, has_method hx .nil (by simp [method]), by rw [int_uniq this]; exact .int⟩
  intToNat_ok _ _ hx := has_method hx .nil (by simp [method])
  uLit_ok hs hl hk hn :=
    has_conv hs hl hM (width_name hk).2 (fun _ _ => ev_int) (by simp only [convert, (width_name hk).1]; exact like_u hn)
  uCastU_ok hs hl hk _ hx := conv_does hs hl hM hk (.inr ⟨_, rfl⟩) hx
  uCastChar_ok hs hl hk _ hx := conv_does hs hl hM hk (.inl rfl) hx
  uFromNat_ok hs hl hk hx := by
    rename_i k n x
    dsimp only [Held.nat, Held.u, goOpWr] at hx ⊢
    have h64 : Has M _ _ (meth x "Low64") (.u 64 (n % 2 ^ 64)) := has_method hx .nil (by simp [method])
    split
    · rename_i e; have e := eq_of_beq e; subst e; exact h64
    · have := conv_does hs hl hM hk (.inr ⟨_, rfl⟩) h64
      rwa [show n % 2 ^ 64 % 2 ^ k = n % 2 ^ k from Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (width_le hk).2)] at this
  uToNat_ok hs hl _ _ h64 hx := by
    dsimp only [goOpWr]; refine natOf_does hs hl hM ?_; split
    · rename_i e; have e := eq_of_beq e; subst e; exact hx
    · have := conv_does (k := 64) hs hl hM (by decide) (.inr ⟨_, rfl⟩) hx
      rwa [Nat.mod_eq_of_lt h64] at this
  charToNat_ok hs hl _ h64 hx := by
    refine natOf_does hs hl hM ?_
    have := conv_does (k := 64) hs hl hM (by decide) (.inl rfl) hx
    rwa [Nat.mod_eq_of_lt h64] at this
  uBin_ok := fun {c r s ρ σ k o a b w} hr hs hl ho hw => by
    rcases ho with rfl | rfl | rfl | rfl
    · exact wrap_does1 hM hr hs hl (by simp) (fun i j _ _ => ⟨rfl, Typed.mod_lt', by simp [binop, like]⟩) hw
    · exact wrap_does1 (f := fun i j => (((i : Int) - j) % 2 ^ k).toNat) hM hr hs hl (by simp)
        (fun i j _ hj => ⟨rfl, by rw [sub_mod hj, Int.toNat_natCast]; exact Typed.mod_lt', by simp [binop, like]⟩) hw
    · exact wrap_does1 hM hr hs hl (by simp) (fun i j _ _ => ⟨rfl, Typed.mod_lt', by simp [binop, like]⟩) hw
    · exact wrap_does1 hM hr hs hl (by simp) (fun i j hi hj => ⟨rfl, Nat.xor_lt_two_pow hi hj, by simp [binop, like]⟩) hw
  shrLeft_ok := fun {c r s ρ σ k a w} hr hs hl _ d1 => by
    exact goSem.one_does (q := same (isConst a)) hr hs hl d1 fun x v s₁ σ₁ hs₁ hl₁ hx sx => by
      obtain ⟨i, hi, rfl, rfl⟩ := same_u sx
      exact ⟨_, has_same hs₁ hl₁ hM hx, .u hi⟩
  shrLit_ok _ _ _ _ := ⟨_, fun _ _ => ev_int, .inr rfl⟩
  shrMask_ok _ _ hk _ hy := by
    dsimp only [Held.u, goOpWr] at hy ⊢
    have h0 := (width_le hk).1
    exact ⟨_, has_bin (by simp) hy (fun _ _ => ev_int) (by unfold binop; rw [like_u (Typed.small_width hk (by omega)).2]; simp [like, mask hk]), .inl rfl⟩
  shrJoin_ok _ _ hk _ hm hx hy hsh := by
    dsimp only [Held.u, goOpWr] at hx hy ⊢
    refine has_bin (by simp) hx hy ?_
    rcases hsh with rfl | rfl
    · simp [binop, like]
    · unfold binop; rw [like_u (Typed.small_width hk hm).2]; simp [like]
  strChars_ok hr hs hl hw := by
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    dsimp only [goOpWr]; split
    · rename_i hk; exact fn_does1 hM hr hs hl (by decide) (by decide) hd fun vs h => rt_chars hs.ok (chars_type hs hk) h hop
    · exact .none
  strOfChars_ok hr hs hl hw := by
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    dsimp only [goOpWr]; split
    · rename_i hk; exact fn_does1 hM hr hs hl (by decide) (by decide) hd fun vs h => rt_string hs.ok (chars_type hs hk) h hop
    · exact .none
  natRepr_ok _ _ hx := has_method hx .nil (by simp [method])
  charOfNat_ok hs hl hx :=
    has_rt hs hl hM (by decide) (by decide) (.cons hx .nil) (by simp [Model.rt])
  arrEmpty_ok _ _ := fun _ _ => ev_obj (vs := []) evl_nil rfl (by simp [make])
  arrSize_ok hs hl hx :=
    has_rt hs hl hM (by decide) (by decide) (.cons hx .nil) (by simp [Model.rt])
  arrGet_ok := fun {c r s ρ σ u a i w} hr hs hl hu hw => by
    dsimp only [goOpWr]
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨ja, ji, rfl, d1, d2⟩ := des2 hd
    obtain ⟨js, g, rfl, rfl, hg⟩ : ∃ js g, ja = .arr js ∧ ji = .gnat g ∧ js[g.val]? = some w := by
      cases ja <;> cases ji <;> first | (cases hop; done) | exact ⟨_, _, rfl, rfl, hop⟩
    refine (index_does1 hr hs hl d2).bind fun y vi s₁ σ₁ h1 hy sy => ?_
    obtain ⟨hs₁, hl₁⟩ := State.step hs hl h1
    refine Gets.of fun t' ht => (hr t' a s₁ ρ σ₁ _ hs₁ hl₁ d1).bind fun x v s₂ σ₂ h2 hx sx => ?_
    rw [ht] at hu; cases Typed.arr_type hu
    obtain ⟨_, vs, e, rfl, b⟩ := same_arr sx; cases e
    obtain ⟨v, h3, h4⟩ := b.get hg
    exact .pure (fun _ hm => ev_index (hx _ hm) ((hy.step h2) _ hm) ⟨_, sy, h3⟩) h4
  arrSet_ok hr hs hl hw := by
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    exact fn_does1 hM hr hs hl (by decide) (by decide) hd fun vs h => rt_set h hop
  arrPush_ok hr hs hl hw := by
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    exact fn_does1 hM hr hs hl (by decide) (by decide) hd fun vs h => rt_push h hop
  arrAppend_ok hr hs hl hw := by
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    exact fn_does1 hM hr hs hl (by decide) (by decide) hd fun vs h => rt_append h hop
  arrSlice_ok hr hs hl hw := by
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    exact fn_does1 hM hr hs hl (by decide) (by decide) hd fun vs h => rt_slice h hop
  arrOfList_ok := fun {c r s ρ σ u es w} hr hs hl hu hw => by
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    dsimp only [goOpWr]
    rcases list_type hs hu with ⟨hch, rfl⟩ | ⟨hn, d, n, k, h1, h2, h3⟩
    · have hk : (kindOf c (listOf .char) == some .chars) = true := by
        obtain ⟨d, h1, h2⟩ := hch; unfold kindOf; rw [hs.data, h1]; simp [h2]
      rw [ite_eq_left hk]
      exact fn_does1 hM hr hs hl (by decide) (by decide) hd fun vs h => rt_sliceOfChars hs.ok hch h hop
    · rw [ite_eq_right hn]
      exact fn_does1 hM hr hs hl (by decide) (by decide) hd fun vs h => rt_ofList hs.ok h1 h2 h3 h hop
  arrToList_ok := fun {c r s ρ σ t u es w} hr hs hl hu hw => by
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    dsimp only [goOpWr]; split
    · rcases list_type hs hu with ⟨hch, rfl⟩ | ⟨hn, d, n, k, h1, h2, h3⟩
      · have hk : (kindOf c t == some .chars) = true := by
          obtain ⟨d, h1, h2⟩ := hch; unfold kindOf; rw [hs.data, h1]; simp [h2]
        rw [ite_eq_left hk]
        obtain ⟨_, rfl, d1⟩ := des1 hd
        refine goSem.one_does (q := fun x => rt "CharsOf" [.dots x]) hr hs hl d1 fun x v s₁ σ₁ hs₁ hl₁ hx sx => ?_
        obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr sx
        obtain ⟨cs, rfl, rfl, hv⟩ := nums_each b
        cases hop
        exact ⟨.chars cs, has_charsOf hs₁ hl₁ hx (runes_of cs), chars_same hs.ok hch hv⟩
      · rw [ite_eq_right hn]
        exact fn_does1 hM hr hs hl (by decide) (by decide) hd fun vs h => rt_toList h1 h2 h3 h hop
    · exact .none
  listRev_ok := fun {c r s ρ σ t u a w} hr hs hl hu hw => by
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd; cases d2
    dsimp only [goOpWr]
    rcases list_type hs hu with ⟨hch, _⟩ | ⟨hn, d, n, k, h1, h2, h3⟩
    · have hk : (kindOf c t == some .chars) = true := by
        obtain ⟨d, h1, h2⟩ := hch; unfold kindOf; rw [hs.data, h1]; simp [h2]
      rw [ite_eq_left hk]
      exact fn_does1 hM hr hs hl (by decide) (by decide) (.cons d1 .nil) fun vs h => rt_reverseChars1 hs.ok hch h hop
    · rw [ite_eq_right hn]
      exact fn_does1 hM hr hs hl (by decide) (by decide) (.cons d1 .nil) fun vs h => rt_reverse1 hs.ok h1 h2 h3 h hop
  listRevOnto_ok := fun {c r s ρ σ t u a b w} hr hs hl hu hw => by
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    dsimp only [goOpWr]
    rcases list_type hs hu with ⟨hch, _⟩ | ⟨hn, d, n, k, h1, h2, h3⟩
    · have hk : (kindOf c t == some .chars) = true := by
        obtain ⟨d, h1, h2⟩ := hch; unfold kindOf; rw [hs.data, h1]; simp [h2]
      rw [ite_eq_left hk]
      exact fn_does1 hM hr hs hl (by decide) (by decide) hd fun vs h => rt_reverseChars hs.ok hch h hop
    · rw [ite_eq_right hn]
      exact fn_does1 hM hr hs hl (by decide) (by decide) hd fun vs h => rt_reverse hs.ok h1 h2 h3 h hop

theorem op_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {o es}
    (ht : loose (.prim o es) = true ∨ ty c (.prim o es) = some t) (hw : DEv K ρ (.prim o es) w) : Gets M (exOp r c sure t o es) s σ (Same W t w) :=
  @Typed.op_does goEff Val String String X _ goModSpec goSem goOpWr (fun k m v => v = .u k m ∨ v = .lit m) goLang goOps _ W K M c (r c sure) ρ σ s
    (goOpLaws hM) (fun t e s ρ σ w hs hl hw => hr c sure t e s ρ σ w hs hl hw) hs hl t o es w ht hw

end Leanto.Backend.Go.Tree
