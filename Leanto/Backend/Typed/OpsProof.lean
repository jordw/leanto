import Leanto.Backend.Typed.Ops
/-!
# Soundness of `Typed.exOp` (`op_does`)

Proves `op_does` once for all 33 `Core.Op` constructors given per-language leaf `OpLaws`.
All argument inversion (`prim_inv`, `des1`/`des2`/`des3`), `uOfNat` 4-way specialization,
`uShr` shift-count specialization, and `ty`/`arrOf`/`elemOf` guards are proved once here.
-/
namespace Leanto.Backend.Typed
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree

/-- Whether `o` is a binary `Nat` operation, and its result type. -/
def natBinRes : Op → Option Ty
  | .natAdd | .natSub | .natMul | .natDiv | .natMod => some .nat
  | .natLt | .natLe | .natEq => some boolTy
  | _ => none

/-- Whether `o` is a binary `Int` operation, and its result type. -/
def intBinRes : Op → Option Ty
  | .intAdd | .intSub | .intMul | .intDiv | .intMod => some .int
  | .intLt | .intLe | .intEq => some boolTy
  | _ => none

/-- Per-language leaf correctness obligations for `OpWr`. -/
structure OpLaws {E : Eff} {V P β X : Type} [Held V P] {T : ModSpec V P β}
    (Sm : Sem E T X) (W : OpWr E β X) (ShrVal : Nat → Nat → V → Prop)
    [L : Verification.Lang] [LangOps] [JHost]
    (Wr : Tree.W) (K : Calls) (M : T.Mod) : Prop where
  /-- `Held.jnat` / `Held.jint` / `Lang.u` agree with `L`. -/
  jnat_eq : ∀ n, Held.jnat (V := V) (P := P) n = L.nat n
  jint_eq : ∀ i, Held.jint (V := V) (P := P) i = L.int i
  u_eq : ∀ w n, L.u w n = .num n
  uOfNat_int_none : ∀ w i, L.op (.uOfNat w) [L.int i] = none
  /-- `uToNat` produces `Held.jnat n` with `n < 2 ^ 64` (even when `checkUToNatWidth = false`). -/
  uToNat_val : ∀ k n w, n < 2 ^ k → L.op (.uToNat k) [.num n] = some w → n < 2 ^ 64 ∧ w = Held.jnat (V := V) (P := P) n
  /-- `charToNat` produces `Held.jnat n` with `n < 2 ^ 64`. -/
  charToNat_val : ∀ n w, n.isValidChar → L.op .charToNat [.num n] = some w → n < 2 ^ 64 ∧ w = Held.jnat (V := V) (P := P) n
  natBin_ok : ∀ {c r s ρ σ o t a b w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    natBinRes o = some t → DEv K ρ (.prim o [a, b]) w → Sm.Gets M (W.natBin r o a b) s σ (Same Wr t w)
  intBin_ok : ∀ {c r s ρ σ o t a b w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    intBinRes o = some t → DEv K ρ (.prim o [a, b]) w → Sm.Gets M (W.intBin r o a b) s σ (Same Wr t w)
  strEq_ok : ∀ {c r s ρ σ a b w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.prim .strEq [a, b]) w → Sm.Gets M (W.strEq r a b) s σ (Same Wr boolTy w)
  strLt_ok : ∀ {c r s ρ σ es w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.prim .strLt es) w → Sm.Gets M (W.strLt r es) s σ (Same Wr boolTy w)
  strAppend_ok : ∀ {c s ρ σ x y a b}, State T.state Wr c ρ σ → Sm.Ok c s →
    Sm.Has M s σ x (Held.str a) → Sm.Has M s σ y (Held.str b) →
    Sm.Has M s σ (W.strAppend x y) (Held.str (a ++ b))
  intOfNat_ok : ∀ {c r s ρ σ a w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.prim .intOfNat [a]) w → Sm.Gets M (W.intOfNat r a) s σ (Same Wr .int w)
  intToNat_ok : ∀ {c s ρ σ x i}, State T.state Wr c ρ σ → Sm.Ok c s →
    Sm.Has M s σ x (Held.int i) → Sm.Has M s σ (W.intToNat x) (Held.nat i.toNat)
  uLit_ok : ∀ {c s ρ σ k n}, State T.state Wr c ρ σ → Sm.Ok c s → ToJS.width k = true → n < 2 ^ k →
    Sm.Has M s σ (W.uLit k n) (Held.u k n)
  uCastU_ok : ∀ {c s ρ σ v k n x}, State T.state Wr c ρ σ → Sm.Ok c s → ToJS.width k = true → n < 2 ^ v →
    Sm.Has M s σ x (Held.u v n) → Sm.Has M s σ (W.uCastU v k x) (Held.u k (n % 2 ^ k))
  uCastChar_ok : ∀ {c s ρ σ k n x}, State T.state Wr c ρ σ → Sm.Ok c s → ToJS.width k = true → n.isValidChar →
    Sm.Has M s σ x (Held.chr n) → Sm.Has M s σ (W.uCastChar k x) (Held.u k (n % 2 ^ k))
  uFromNat_ok : ∀ {c s ρ σ k n x}, State T.state Wr c ρ σ → Sm.Ok c s → ToJS.width k = true →
    Sm.Has M s σ x (Held.nat n) → Sm.Has M s σ (W.uFromNat k x) (Held.u k (n % 2 ^ k))
  uToNat_ok : ∀ {c s ρ σ k n x}, State T.state Wr c ρ σ → Sm.Ok c s →
    (W.checkUToNatWidth = true → ToJS.width k = true) → n < 2 ^ k → n < 2 ^ 64 →
    Sm.Has M s σ x (Held.u k n) → Sm.Has M s σ (W.uToNat k x) (Held.nat n)
  charToNat_ok : ∀ {c s ρ σ n x}, State T.state Wr c ρ σ → Sm.Ok c s → n.isValidChar → n < 2 ^ 64 →
    Sm.Has M s σ x (Held.chr n) → Sm.Has M s σ (W.charToNat x) (Held.nat n)
  uBin_ok : ∀ {c r s ρ σ k o a b w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    (o = .uAdd k ∨ o = .uSub k ∨ o = .uMul k ∨ o = .uXor k) →
    DEv K ρ (.prim o [a, b]) w → Sm.Gets M (W.uBin r k o a b) s σ (Same Wr (.u k) w)
  shrLeft_ok : ∀ {c r s ρ σ k a w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    ToJS.width k = true → DEv K ρ a w → Sm.Gets M (W.shrLeft r k a) s σ (Same Wr (.u k) w)
  shrLit_ok : ∀ {c s ρ σ k m}, State T.state Wr c ρ σ → Sm.Ok c s → ToJS.width k = true → m < k →
    ∃ v, Sm.Has M s σ (W.shrLit k m) v ∧ ShrVal k m v
  shrMask_ok : ∀ {c s ρ σ k j y}, State T.state Wr c ρ σ → Sm.Ok c s → ToJS.width k = true → j < 2 ^ k →
    Sm.Has M s σ y (Held.u k j) → ∃ v, Sm.Has M s σ (W.shrMask k y) v ∧ ShrVal k (j % k) v
  shrJoin_ok : ∀ {c s ρ σ k i m x y v}, State T.state Wr c ρ σ → Sm.Ok c s → ToJS.width k = true →
    i < 2 ^ k → m < k → Sm.Has M s σ x (Held.u k i) → Sm.Has M s σ y v → ShrVal k m v →
    Sm.Has M s σ (W.shrJoin k x y) (Held.u k (i >>> m))
  strChars_ok : ∀ {c r s ρ σ t es w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.prim .strChars es) w → Sm.Gets M (W.strChars r c t es) s σ (Same Wr t w)
  strOfChars_ok : ∀ {c r s ρ σ es w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.prim .strOfChars es) w → Sm.Gets M (W.strOfChars r c es) s σ (Same Wr .str w)
  natRepr_ok : ∀ {c s ρ σ n x}, State T.state Wr c ρ σ → Sm.Ok c s →
    Sm.Has M s σ x (Held.nat n) → Sm.Has M s σ (W.natRepr x) (Held.str (Nat.repr n))
  charOfNat_ok : ∀ {c s ρ σ n x}, State T.state Wr c ρ σ → Sm.Ok c s →
    Sm.Has M s σ x (Held.nat n) → Sm.Has M s σ (W.charOfNat x) (Held.chr (Char.ofNat n).toNat)
  arrEmpty_ok : ∀ {c s ρ σ}, State T.state Wr c ρ σ → Sm.Ok c s →
    Sm.Has M s σ W.arrEmpty (Held.arr [])
  arrSize_ok : ∀ {c s ρ σ vs x}, State T.state Wr c ρ σ → Sm.Ok c s →
    Sm.Has M s σ x (Held.arr vs) → Sm.Has M s σ (W.arrSize x) (Held.nat vs.length)
  arrGet_ok : ∀ {c r s ρ σ u a i w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    (ty c a).bind arrOf = some u → DEv K ρ (.prim .arrGet [a, i]) w →
    Sm.Gets M (W.arrGet r c a i) s σ (Same Wr u w)
  arrSet_ok : ∀ {c r s ρ σ u es w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.prim .arrSet es) w → Sm.Gets M (W.arrSet r (.arr u) u es) s σ (Same Wr (.arr u) w)
  arrPush_ok : ∀ {c r s ρ σ u es w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.prim .arrPush es) w → Sm.Gets M (W.arrPush r (.arr u) u es) s σ (Same Wr (.arr u) w)
  arrAppend_ok : ∀ {c r s ρ σ u es w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.prim .arrAppend es) w → Sm.Gets M (W.arrAppend r (.arr u) es) s σ (Same Wr (.arr u) w)
  arrSlice_ok : ∀ {c r s ρ σ u es w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.prim .arrSlice es) w → Sm.Gets M (W.arrSlice r (.arr u) es) s σ (Same Wr (.arr u) w)
  arrOfList_ok : ∀ {c r s ρ σ u es w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    elemOf c (listOf u) = some u → DEv K ρ (.prim .arrOfList es) w →
    Sm.Gets M (W.arrOfList r c u es) s σ (Same Wr (.arr u) w)
  arrToList_ok : ∀ {c r s ρ σ t u es w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    elemOf c t = some u → DEv K ρ (.prim .arrToList es) w →
    Sm.Gets M (W.arrToList r c t u es) s σ (Same Wr t w)
  listRev_ok : ∀ {c r s ρ σ t u a w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    elemOf c t = some u → DEv K ρ (.prim .listRevAppend [a, .null]) w →
    Sm.Gets M (W.listRev r c t a) s σ (Same Wr t w)
  listRevOnto_ok : ∀ {c r s ρ σ t u a b w}, Sm.Good1 Wr K M c r → State T.state Wr c ρ σ → Sm.Ok c s →
    elemOf c t = some u → DEv K ρ (.prim .listRevAppend [a, b]) w →
    Sm.Gets M (W.listRevOnto r c t a b) s σ (Same Wr t w)

section
variable {E : Eff} {V P β X : Type} [Held V P] {T : ModSpec V P β}
variable {Sm : Sem E T X} {W : OpWr E β X} {ShrVal : Nat → Nat → V → Prop}
variable [L : Verification.Lang] [LO : LangOps] [JHost]
variable {Wr : Tree.W} {K : Calls} {M : T.Mod} {c : Cx β} {r : Ty → JE → E.M X} {ρ : JEnv} {σ : Env V} {s : Sm.Ctx}

/-- `uOfNat k`: all 4 cases (`big`, `uToNat`, `charToNat`, general `Nat`). -/
theorem ofNat_does (hL : OpLaws Sm W ShrVal Wr K M) (hr : Sm.Good1 Wr K M c r)
    (hs : State T.state Wr c ρ σ) (hl : Sm.Ok c s) {k a w} (hk : ToJS.width k = true)
    (hw : DEv K ρ (.prim (.uOfNat k) [a]) w) :
    Sm.Gets M (exOfNat E W r k a) s σ (Same Wr (.u k) w) := by
  unfold exOfNat; split
  · cases lit_num hL.u_eq hL.uOfNat_int_none hk hw
    exact Sm.gets_pure (hL.uLit_ok hs hl hk mod_lt') (.u mod_lt')
  · rename_i v a'
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    obtain ⟨_, hd', hop'⟩ := prim_inv d1
    obtain ⟨_, rfl, d2⟩ := des1 hd'
    refine Sm.one_does hr hs hl d2 fun x val s₁ σ₁ hs₁ hl₁ hx sx => ?_
    obtain ⟨n, hn, rfl, rfl⟩ := same_u sx
    obtain ⟨_, rfl⟩ := hL.uToNat_val v n _ hn hop'
    rw [hL.jnat_eq, LO.uOfNat hk, hL.u_eq] at hop; cases hop
    exact ⟨_, hL.uCastU_ok hs₁ hl₁ hk hn hx, .u mod_lt'⟩
  · rename_i a'
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    obtain ⟨_, hd', hop'⟩ := prim_inv d1
    obtain ⟨_, rfl, d2⟩ := des1 hd'
    refine Sm.one_does hr hs hl d2 fun x val s₁ σ₁ hs₁ hl₁ hx sx => ?_
    obtain ⟨n, hn, rfl, rfl⟩ := same_chr sx
    obtain ⟨_, rfl⟩ := hL.charToNat_val n _ hn hop'
    rw [hL.jnat_eq, LO.uOfNat hk, hL.u_eq] at hop; cases hop
    exact ⟨_, hL.uCastChar_ok hs₁ hl₁ hk hn hx, .u mod_lt'⟩
  · obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    refine Sm.one_does hr hs hl d1 fun x val s₁ σ₁ hs₁ hl₁ hx sx => ?_
    obtain ⟨n, rfl, rfl⟩ := same_nat sx
    rw [hL.jnat_eq, LO.uOfNat hk, hL.u_eq] at hop; cases hop
    exact ⟨_, hL.uFromNat_ok hs₁ hl₁ hk hx, .u mod_lt'⟩

/-- `uShr k`: constant shift count or masked variable shift count. -/
theorem shr_does (hL : OpLaws Sm W ShrVal Wr K M) (hr : Sm.Good1 Wr K M c r)
    (hs : State T.state Wr c ρ σ) (hl : Sm.Ok c s) {k a b w} (hk : ToJS.width k = true)
    (hw : DEv K ρ (.prim (.uShr k) [a, b]) w) :
    Sm.Gets M (exShr E W r k a b) s σ (Same Wr (.u k) w) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  have h0 := (width_le hk).1
  refine Sm.gets_bind (hL.shrLeft_ok hr hs hl hk d1) fun x vx s₁ σ₁ st1 hx sx => ?_
  obtain ⟨hs₁, hl₁⟩ := Sm.step_state hs hl st1
  obtain ⟨i, hi, rfl, rfl⟩ := same_u sx
  have hby : Sm.Gets M (exBy E W r k b) s₁ σ₁ (fun z => ∃ m, m < k ∧ ShrVal k m z ∧ w = .num (i >>> m)) := by
    unfold exBy; split
    · rename_i v n nat
      split
      · rename_i hv; subst hv
        have := lit_num hL.u_eq hL.uOfNat_int_none hk d2; subst this
        have hop' := LO.uShr hk hi (mod_lt' (a := n.toNat) (k := v))
        rw [hL.u_eq, hL.u_eq, hL.u_eq] at hop'
        rw [hop'] at hop; cases hop
        have hm := Nat.mod_lt (n.toNat % 2 ^ v) h0
        obtain ⟨z, hz, hsh⟩ := hL.shrLit_ok hs₁ hl₁ hk hm
        exact Sm.gets_pure hz ⟨_, hm, hsh, rfl⟩
      · exact Sm.gets_fail
    · refine Sm.one_does hr hs₁ hl₁ d2 fun y vy s₂ σ₂ hs₂ hl₂ hy sy => ?_
      obtain ⟨j, hj, rfl, rfl⟩ := same_u sy
      have hop' := LO.uShr hk hi hj
      rw [hL.u_eq, hL.u_eq, hL.u_eq] at hop'
      rw [hop'] at hop; cases hop
      obtain ⟨z, hz, hsh⟩ := hL.shrMask_ok hs₂ hl₂ hk hj hy
      exact ⟨z, hz, _, Nat.mod_lt j h0, hsh, rfl⟩
  refine Sm.gets_bind hby fun y vy s₂ σ₂ st2 hy sy => ?_
  obtain ⟨hs₂, hl₂⟩ := Sm.step_state hs₁ hl₁ st2
  obtain ⟨m, hm, hsh, rfl⟩ := sy
  exact Sm.gets_pure (hL.shrJoin_ok hs₂ hl₂ hk hi hm (Sm.has_step hx st2) hy hsh) (.u (shr_lt _ hi))

/-- **Every `Core.Op` translated by `Typed.exOp` evaluates to the same value.** -/
theorem op_does (hL : OpLaws Sm W ShrVal Wr K M) (hr : Sm.Good1 Wr K M c r)
    (hs : State T.state Wr c ρ σ) (hl : Sm.Ok c s) {t o es w}
    (ht : loose (.prim o es) = true ∨ ty c (.prim o es) = some t)
    (hw : DEv K ρ (.prim o es) w) :
    Sm.Gets M (exOp E W r c t o es) s σ (Same Wr t w) := by
  unfold exOp
  split
  all_goals try (rw [ty.eq_def] at ht; simp only [loose, Bool.false_eq_true, false_or, Option.some.injEq] at ht; subst ht)
  -- 8 Nat binary ops
  · exact hL.natBin_ok hr hs hl rfl hw
  · exact hL.natBin_ok hr hs hl rfl hw
  · exact hL.natBin_ok hr hs hl rfl hw
  · exact hL.natBin_ok hr hs hl rfl hw
  · exact hL.natBin_ok hr hs hl rfl hw
  · exact hL.natBin_ok hr hs hl rfl hw
  · exact hL.natBin_ok hr hs hl rfl hw
  · exact hL.natBin_ok hr hs hl rfl hw
  -- 8 Int binary ops
  · exact hL.intBin_ok hr hs hl rfl hw
  · exact hL.intBin_ok hr hs hl rfl hw
  · exact hL.intBin_ok hr hs hl rfl hw
  · exact hL.intBin_ok hr hs hl rfl hw
  · exact hL.intBin_ok hr hs hl rfl hw
  · exact hL.intBin_ok hr hs hl rfl hw
  · exact hL.intBin_ok hr hs hl rfl hw
  · exact hL.intBin_ok hr hs hl rfl hw
  -- strEq, strLt, strAppend
  · exact hL.strEq_ok hr hs hl hw
  · exact hL.strLt_ok hr hs hl hw
  · obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
    refine Sm.two_does hr hs hl d1 d2 fun x y v1 v2 s₂ σ₂ hs₂ hl₂ hx hy s1 s2 => ?_
    obtain ⟨a, rfl, rfl⟩ := same_str s1
    obtain ⟨b, rfl, rfl⟩ := same_str s2
    rw [LO.strAppend] at hop; cases hop
    exact ⟨_, hL.strAppend_ok hs₂ hl₂ hx hy, .str⟩
  -- intOfNat, intToNat
  · exact hL.intOfNat_ok hr hs hl hw
  · obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    refine Sm.one_does hr hs hl d1 fun x vx s₁ σ₁ hs₁ hl₁ hx sx => ?_
    obtain ⟨i, rfl, rfl⟩ := same_int sx
    rw [hL.jint_eq, LO.intToNat] at hop; cases hop
    exact ⟨_, hL.intToNat_ok hs₁ hl₁ hx, by rw [← hL.jnat_eq]; exact .nat⟩
  -- uOfNat
  · split
    · rename_i hk; exact ofNat_does hL hr hs hl hk hw
    · exact Sm.gets_fail
  -- uToNat
  · split
    · exact Sm.gets_fail
    · rename_i hchk
      have hwk : W.checkUToNatWidth = true → ToJS.width _ = true := fun hc => by
        simp [hc] at hchk; exact hchk
      obtain ⟨_, hd, hop⟩ := prim_inv hw
      obtain ⟨_, rfl, d1⟩ := des1 hd
      refine Sm.one_does hr hs hl d1 fun x vx s₁ σ₁ hs₁ hl₁ hx sx => ?_
      obtain ⟨n, hn, rfl, rfl⟩ := same_u sx
      obtain ⟨h64, rfl⟩ := hL.uToNat_val _ n _ hn hop
      exact ⟨_, hL.uToNat_ok hs₁ hl₁ hwk hn h64 hx, .nat⟩
  -- charToNat
  · obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    refine Sm.one_does hr hs hl d1 fun x vx s₁ σ₁ hs₁ hl₁ hx sx => ?_
    obtain ⟨n, hn, rfl, rfl⟩ := same_chr sx
    obtain ⟨h64, rfl⟩ := hL.charToNat_val n _ hn hop
    exact ⟨_, hL.charToNat_ok hs₁ hl₁ hn h64 hx, .nat⟩
  -- uAdd, uSub, uMul, uXor
  · exact hL.uBin_ok hr hs hl (.inl rfl) hw
  · exact hL.uBin_ok hr hs hl (.inr (.inl rfl)) hw
  · exact hL.uBin_ok hr hs hl (.inr (.inr (.inl rfl))) hw
  · exact hL.uBin_ok hr hs hl (.inr (.inr (.inr rfl))) hw
  -- uShr
  · split
    · rename_i hk; exact shr_does hL hr hs hl hk hw
    · exact Sm.gets_fail
  -- strChars, strOfChars
  · exact hL.strChars_ok hr hs hl hw
  · exact hL.strOfChars_ok hr hs hl hw
  -- natRepr
  · obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    refine Sm.one_does hr hs hl d1 fun x vx s₁ σ₁ hs₁ hl₁ hx sx => ?_
    obtain ⟨n, rfl, rfl⟩ := same_nat sx
    rw [hL.jnat_eq, LO.natRepr] at hop; cases hop
    exact ⟨_, hL.natRepr_ok hs₁ hl₁ hx, .str⟩
  -- charOfNat
  · obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    refine Sm.one_does hr hs hl d1 fun x vx s₁ σ₁ hs₁ hl₁ hx sx => ?_
    obtain ⟨n, rfl, rfl⟩ := same_nat sx
    rw [hL.jnat_eq, LO.charOfNat] at hop; cases hop
    exact ⟨_, hL.charOfNat_ok hs₁ hl₁ hx, .chr (valid_char _)⟩
  -- arrEmpty
  · obtain ⟨_, hd, hop⟩ := prim_inv hw
    cases hd; rw [LO.arrEmpty] at hop; cases hop
    exact Sm.gets_pure (hL.arrEmpty_ok hs hl) (.arr .nil)
  -- arrSize
  · obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    refine Sm.gets_ofOpt fun u _ => ?_
    refine Sm.one_does hr hs hl d1 fun x vx s₁ σ₁ hs₁ hl₁ hx sx => ?_
    obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr sx
    rw [LO.arrSize, b.length] at hop; cases hop
    exact ⟨_, hL.arrSize_ok hs₁ hl₁ hx, by rw [← hL.jnat_eq]; exact .nat⟩
  -- arrGet
  · exact hL.arrGet_ok hr hs hl (by simpa [loose, ty.eq_def c (.prim ..)] using ht) hw
  -- arrSet
  · refine Sm.gets_ofOpt fun u hu => ?_
    cases arr_type hu
    exact hL.arrSet_ok hr hs hl hw
  -- arrPush
  · refine Sm.gets_ofOpt fun u hu => ?_
    cases arr_type hu
    exact hL.arrPush_ok hr hs hl hw
  -- arrAppend
  · split
    · rename_i hu; obtain ⟨u, rfl⟩ := arr_of_some hu
      exact hL.arrAppend_ok hr hs hl hw
    · exact Sm.gets_fail
  -- arrSlice
  · split
    · rename_i hu; obtain ⟨u, rfl⟩ := arr_of_some hu
      exact hL.arrSlice_ok hr hs hl hw
    · exact Sm.gets_fail
  -- arrOfList
  · refine Sm.gets_ofOpt fun u hu => ?_
    cases arr_type hu
    split
    · rename_i heq; exact hL.arrOfList_ok hr hs hl (eq_of_beq heq) hw
    · exact Sm.gets_fail
  -- arrToList
  · refine Sm.gets_ofOpt fun u hu => ?_
    exact hL.arrToList_ok hr hs hl hu hw
  -- listRevAppend
  · split
    · exact Sm.gets_fail
    · rename_i hu
      obtain ⟨u, hu⟩ : ∃ u, elemOf c t = some u := by cases h : elemOf c t; simp [h] at hu; exact ⟨_, rfl⟩
      split
      · exact hL.listRev_ok hr hs hl hu hw
      · exact hL.listRevOnto_ok hr hs hl hu hw
  -- fallback
  · exact Sm.gets_fail

end
end Leanto.Backend.Typed
