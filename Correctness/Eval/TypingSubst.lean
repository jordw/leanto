import Correctness.Eval.TypingEq

/-!
# Type substitutions

The check keeps a function's type parameters rigid (`.var`); a call or a
closure instantiates them. The evaluator's typing (part (b)) is stated at an
instantiation `ρ : String → Ty` of the current function's parameters:
`Ty.substF ρ`. `Ty.subst σ` (the check's, by an association list) is
`substF` of `σ`'s lookup (`subst_eq`), and two instantiations compose
(`substF_substF`).
-/

namespace Leanto.IR.Typing

open Leanto.IR

mutual
/-- `t` with each type parameter `n` replaced by `ρ n`. -/
def _root_.Leanto.IR.Ty.substF (ρ : String → Ty) : Ty → Ty
  | .list t => .list (Leanto.IR.Ty.substF ρ t)
  | .array t => .array (Leanto.IR.Ty.substF ρ t)
  | .option t => .option (Leanto.IR.Ty.substF ρ t)
  | .except e a => .except (Leanto.IR.Ty.substF ρ e) (Leanto.IR.Ty.substF ρ a)
  | .prod a b => .prod (Leanto.IR.Ty.substF ρ a) (Leanto.IR.Ty.substF ρ b)
  | .map k v => .map (Leanto.IR.Ty.substF ρ k) (Leanto.IR.Ty.substF ρ v)
  | .tmap k v => .tmap (Leanto.IR.Ty.substF ρ k) (Leanto.IR.Ty.substF ρ v)
  | .fn as r => .fn (Leanto.IR.Ty.substFs ρ as) (Leanto.IR.Ty.substF ρ r)
  | .named n as => .named n (Leanto.IR.Ty.substFs ρ as)
  | .var n => ρ n
  | t => t

def _root_.Leanto.IR.Ty.substFs (ρ : String → Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => Leanto.IR.Ty.substF ρ t :: Leanto.IR.Ty.substFs ρ ts
end

/-- The instantiation an association list is. -/
def lookupSub (σ : List (String × Ty)) (n : String) : Ty := (σ.lookup n).getD (.var n)

theorem _root_.Leanto.IR.Ty.substFs_eq_map (ρ : String → Ty) :
    ∀ ts : List Ty, Ty.substFs ρ ts = ts.map (Ty.substF ρ)
  | [] => rfl
  | t :: ts => by rw [Ty.substFs, List.map_cons, Ty.substFs_eq_map ρ ts]

mutual
theorem _root_.Leanto.IR.Ty.subst_eq (σ : List (String × Ty)) :
    ∀ t : Ty, Ty.subst σ t = Ty.substF (lookupSub σ) t
  | .list t | .array t | .option t => by
    simp only [Ty.subst, Ty.substF, Ty.subst_eq σ t]
  | .except a b | .prod a b | .map a b | .tmap a b => by
    simp only [Ty.subst, Ty.substF, Ty.subst_eq σ a, Ty.subst_eq σ b]
  | .fn as r => by simp only [Ty.subst, Ty.substF, Ty.substs_eq σ as, Ty.subst_eq σ r]
  | .named n as => by simp only [Ty.subst, Ty.substF, Ty.substs_eq σ as]
  | .var n => rfl
  | .nat | .int | .bool | .string | .unit | .float | .char | .uint _ | .sint _ | .index
  | .bounded _ | .strBuf => rfl

theorem _root_.Leanto.IR.Ty.substs_eq (σ : List (String × Ty)) :
    ∀ ts : List Ty, Ty.substs σ ts = Ty.substFs (lookupSub σ) ts
  | [] => rfl
  | t :: ts => by simp only [Ty.substs, Ty.substFs, Ty.subst_eq σ t, Ty.substs_eq σ ts]
end

mutual
/-- Two instantiations in turn are one. -/
theorem _root_.Leanto.IR.Ty.substF_substF (ρ₁ ρ₂ : String → Ty) :
    ∀ t : Ty, Ty.substF ρ₂ (Ty.substF ρ₁ t) = Ty.substF (fun n => Ty.substF ρ₂ (ρ₁ n)) t
  | .list t | .array t | .option t => by
    simp only [Ty.substF, Ty.substF_substF ρ₁ ρ₂ t]
  | .except a b | .prod a b | .map a b | .tmap a b => by
    simp only [Ty.substF, Ty.substF_substF ρ₁ ρ₂ a, Ty.substF_substF ρ₁ ρ₂ b]
  | .fn as r => by simp only [Ty.substF, Ty.substFs_substFs ρ₁ ρ₂ as, Ty.substF_substF ρ₁ ρ₂ r]
  | .named n as => by simp only [Ty.substF, Ty.substFs_substFs ρ₁ ρ₂ as]
  | .var n => rfl
  | .nat | .int | .bool | .string | .unit | .float | .char | .uint _ | .sint _ | .index
  | .bounded _ | .strBuf => rfl

theorem _root_.Leanto.IR.Ty.substFs_substFs (ρ₁ ρ₂ : String → Ty) :
    ∀ ts : List Ty, Ty.substFs ρ₂ (Ty.substFs ρ₁ ts) = Ty.substFs (fun n => Ty.substF ρ₂ (ρ₁ n)) ts
  | [] => rfl
  | t :: ts => by simp only [Ty.substFs, Ty.substF_substF ρ₁ ρ₂ t, Ty.substFs_substFs ρ₁ ρ₂ ts]
end

mutual
/-- The instance that keeps every parameter. -/
theorem _root_.Leanto.IR.Ty.substF_var : ∀ t : Ty, Ty.substF Ty.var t = t
  | .list t | .array t | .option t => by simp only [Ty.substF, Ty.substF_var t]
  | .except a b | .prod a b | .map a b | .tmap a b => by simp only [Ty.substF, Ty.substF_var a, Ty.substF_var b]
  | .fn as r => by simp only [Ty.substF, Ty.substFs_var as, Ty.substF_var r]
  | .named n as => by simp only [Ty.substF, Ty.substFs_var as]
  | .var n => rfl
  | .nat | .int | .bool | .string | .unit | .float | .char | .uint _ | .sint _ | .index
  | .bounded _ | .strBuf => rfl

theorem _root_.Leanto.IR.Ty.substFs_var : ∀ ts : List Ty, Ty.substFs Ty.var ts = ts
  | [] => rfl
  | t :: ts => by simp only [Ty.substFs, Ty.substF_var t, Ty.substFs_var ts]
end

theorem _root_.Leanto.IR.Ty.subst_nil (t : Ty) : t.subst [] = t := by
  rw [Ty.subst_eq]
  exact Ty.substF_var t

mutual
/-- A type with no parameter is its own instance. -/
theorem _root_.Leanto.IR.Ty.substF_closed (ρ : String → Ty) :
    ∀ t : Ty, t.hasVar = false → Ty.substF ρ t = t
  | .list t, h | .array t, h | .option t, h => by
    simp only [Ty.hasVar] at h; simp only [Ty.substF, Ty.substF_closed ρ t h]
  | .except a b, h | .prod a b, h | .map a b, h | .tmap a b, h => by
    simp only [Ty.hasVar, Bool.or_eq_false_iff] at h
    simp only [Ty.substF, Ty.substF_closed ρ a h.1, Ty.substF_closed ρ b h.2]
  | .fn as r, h => by
    simp only [Ty.hasVar, Bool.or_eq_false_iff] at h
    simp only [Ty.substF, Ty.substFs_closed ρ as h.1, Ty.substF_closed ρ r h.2]
  | .named n as, h => by
    simp only [Ty.hasVar] at h; simp only [Ty.substF, Ty.substFs_closed ρ as h]
  | .var n, h => by simp [Ty.hasVar] at h
  | .nat, _ | .int, _ | .bool, _ | .string, _ | .unit, _ | .float, _ | .char, _ | .uint _, _
  | .sint _, _ | .index, _ | .bounded _, _ | .strBuf, _ => rfl

theorem _root_.Leanto.IR.Ty.substFs_closed (ρ : String → Ty) :
    ∀ ts : List Ty, tysHaveVar ts = false → Ty.substFs ρ ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tysHaveVar, Bool.or_eq_false_iff] at h
    simp only [Ty.substFs, Ty.substF_closed ρ t h.1, Ty.substFs_closed ρ ts h.2]
end

/-- A key type has no parameter. -/
theorem keyTy_substF (ρ : String → Ty) : ∀ {k : Ty}, keyTy k = true → Ty.substF ρ k = k
  | .prod a b, h => by
    simp only [keyTy, Bool.and_eq_true] at h
    simp only [Ty.substF, keyTy_substF ρ h.1, keyTy_substF ρ h.2]
  | .nat, _ | .int, _ | .uint _, _ | .sint _, _ | .bool, _ | .string, _ | .char, _ | .bounded _, _ => rfl
  | .list _, h | .array _, h | .option _, h | .except _ _, h | .map _ _, h | .tmap _ _, h | .fn _ _, h
  | .named _ _, h | .var _, h | .unit, h | .float, h | .index, h | .strBuf, h => by simp [keyTy] at h

theorem seqK_substF (ρ : String → Ty) (k : SeqK) (a : Ty) :
    Ty.substF ρ (k.ty a) = k.ty (Ty.substF ρ a) := by
  cases k <;> rfl

/-! ## Every signature rule holds at every instance -/

theorem fixedSig_closed (ρ : String → Ty) {op : Prim} {ts : List Ty} {r : Ty}
    (h : fixedSig op = some (ts, r)) : ts.map (Ty.substF ρ) = ts ∧ Ty.substF ρ r = r := by
  unfold fixedSig at h
  split at h <;> (try split at h) <;> (cases h; try exact ⟨rfl, rfl⟩)

/-- Every signature an optional result holds is closed. -/
def OptC (ρ : String → Ty) (x : Option (List Ty × Ty)) : Prop :=
  ∀ ts r, x = some (ts, r) → ts.map (Ty.substF ρ) = ts ∧ Ty.substF ρ r = r

theorem optC_ite {ρ : String → Ty} {c : Prop} [Decidable c] {a b : Option (List Ty × Ty)}
    (ha : OptC ρ a) (hb : OptC ρ b) : OptC ρ (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem optC_some {ρ : String → Ty} {ts : List Ty} {r : Ty} (h1 : ts.map (Ty.substF ρ) = ts)
    (h2 : Ty.substF ρ r = r) : OptC ρ (some (ts, r)) := by
  intro _ _ h; cases h; exact ⟨h1, h2⟩

theorem optC_none {ρ : String → Ty} : OptC ρ none := by
  intro _ _ h; cases h

theorem uSig_closed (ρ : String → Ty) {b : Nat} {o : String} {ts : List Ty} {r : Ty}
    (h : uSig b o = some (ts, r)) : ts.map (Ty.substF ρ) = ts ∧ Ty.substF ρ r = r := by
  have : OptC ρ (uSig b o) := by
    unfold uSig uSigW
    repeat (first | apply optC_ite | exact optC_some rfl rfl | exact optC_none)
  exact this ts r h

theorem sSig_closed (ρ : String → Ty) {b : Nat} {o : String} {ts : List Ty} {r : Ty}
    (h : sSig b o = some (ts, r)) : ts.map (Ty.substF ρ) = ts ∧ Ty.substF ρ r = r := by
  have : OptC ρ (sSig b o) := by
    unfold sSig sSigW
    repeat (first | apply optC_ite | exact optC_some rfl rfl | exact optC_none)
  exact this ts r h

/-- A signature rule at an instance of its types is a rule. -/
theorem Sig.substF (ρ : String → Ty) {op : Prim} {ts : List Ty} {r : Ty} :
    Sig op ts r → Sig op (ts.map (Ty.substF ρ)) (Ty.substF ρ r)
  | .fixed h => by rw [(fixedSig_closed ρ h).1, (fixedSig_closed ρ h).2]; exact .fixed h
  | .uint h => by rw [(uSig_closed ρ h).1, (uSig_closed ρ h).2]; exact .uint h
  | .sint h => by rw [(sSig_closed ρ h).1, (sSig_closed ρ h).2]; exact .sint h
  | panic a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.panic (Ty.substF ρ a)
  | panicUnless a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.panicUnless (Ty.substF ρ a)
  | enumEq n => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.enumEq n
  | listDone k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listDone k (Ty.substF ρ a)
  | listAt k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listAt k (Ty.substF ρ a)
  | listNil a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listNil (Ty.substF ρ a)
  | listCons k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listCons k (Ty.substF ρ a)
  | listLength k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listLength k (Ty.substF ρ a)
  | listIsEmpty k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listIsEmpty k (Ty.substF ρ a)
  | listReverse k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listReverse k (Ty.substF ρ a)
  | listAppend k k' a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listAppend k k' (Ty.substF ρ a)
  | listHead k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listHead k (Ty.substF ρ a)
  | listHeadBoxed k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listHeadBoxed k (Ty.substF ρ a)
  | listLast k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listLast k (Ty.substF ρ a)
  | listLastBoxed k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listLastBoxed k (Ty.substF ρ a)
  | listHeadD k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listHeadD k (Ty.substF ρ a)
  | listGetBang k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listGetBang k (Ty.substF ρ a)
  | listTake k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listTake k (Ty.substF ρ a)
  | listDropn k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listDropn k (Ty.substF ρ a)
  | listReplicate a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listReplicate (Ty.substF ρ a)
  | listZip k k' a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listZip k k' (Ty.substF ρ a) (Ty.substF ρ b)
  | listZipIdx k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listZipIdx k (Ty.substF ρ a)
  | listEraseIdx k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listEraseIdx k (Ty.substF ρ a)
  | listContains k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listContains k (Ty.substF ρ a)
  | listElem k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listElem k (Ty.substF ρ a)
  | listSumNat k => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listSumNat k
  | listMap k a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listMap k (Ty.substF ρ a) (Ty.substF ρ b)
  | listMapIdx k a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listMapIdx k (Ty.substF ρ a) (Ty.substF ρ b)
  | listFilter k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listFilter k (Ty.substF ρ a)
  | listFilterMap k a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listFilterMap k (Ty.substF ρ a) (Ty.substF ρ b)
  | listFilterMapBoxed k a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listFilterMapBoxed k (Ty.substF ρ a) (Ty.substF ρ b)
  | listFoldl k a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listFoldl k (Ty.substF ρ a) (Ty.substF ρ b)
  | listFoldr k a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listFoldr k (Ty.substF ρ a) (Ty.substF ρ b)
  | listAll k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listAll k (Ty.substF ρ a)
  | listAny k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listAny k (Ty.substF ρ a)
  | listFind k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listFind k (Ty.substF ρ a)
  | listFindBoxed k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listFindBoxed k (Ty.substF ρ a)
  | listPartition k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listPartition k (Ty.substF ρ a)
  | listZipWith k k' a b c => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listZipWith k k' (Ty.substF ρ a) (Ty.substF ρ b) (Ty.substF ρ c)
  | listMergeSort k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listMergeSort k (Ty.substF ρ a)
  | optionNone a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.optionNone (Ty.substF ρ a)
  | optionSome a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.optionSome (Ty.substF ρ a)
  | optionSomeBoxed a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.optionSomeBoxed (Ty.substF ρ a)
  | optionIsSome a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.optionIsSome (Ty.substF ρ a)
  | optionIsNone a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.optionIsNone (Ty.substF ρ a)
  | optionGetD a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.optionGetD (Ty.substF ρ a)
  | optionGetDBoxed a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.optionGetDBoxed (Ty.substF ρ a)
  | optionMap a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.optionMap (Ty.substF ρ a) (Ty.substF ρ b)
  | optionMapBoxedBoth a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.optionMapBoxedBoth (Ty.substF ρ a) (Ty.substF ρ b)
  | optionMapBoxedIn a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.optionMapBoxedIn (Ty.substF ρ a) (Ty.substF ρ b)
  | optionMapBoxedOut a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.optionMapBoxedOut (Ty.substF ρ a) (Ty.substF ρ b)
  | exceptOk e a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.exceptOk (Ty.substF ρ e) (Ty.substF ρ a)
  | exceptError e a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.exceptError (Ty.substF ρ e) (Ty.substF ρ a)
  | prodMk a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.prodMk (Ty.substF ρ a) (Ty.substF ρ b)
  | prodFst a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.prodFst (Ty.substF ρ a) (Ty.substF ρ b)
  | prodSnd a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.prodSnd (Ty.substF ρ a) (Ty.substF ρ b)
  | arrayEmpty a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arrayEmpty (Ty.substF ρ a)
  | arraySize k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arraySize k (Ty.substF ρ a)
  | arrayPush a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arrayPush (Ty.substF ρ a)
  | arrayGet k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arrayGet k (Ty.substF ρ a)
  | arrayGetD k a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arrayGetD k (Ty.substF ρ a)
  | arraySet a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arraySet (Ty.substF ρ a)
  | arrayModify a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arrayModify (Ty.substF ρ a)
  | arrayExtract a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arrayExtract (Ty.substF ρ a)
  | arrayToList a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arrayToList (Ty.substF ρ a)
  | listToArray a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.listToArray (Ty.substF ρ a)
  | arrayFoldl a b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arrayFoldl (Ty.substF ρ a) (Ty.substF ρ b)
  | arrayAll a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arrayAll (Ty.substF ρ a)
  | arrayAny a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arrayAny (Ty.substF ρ a)
  | arrayFilter a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arrayFilter (Ty.substF ρ a)
  | arrayEraseIdxBang a => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.arrayEraseIdxBang (Ty.substF ρ a)
  | mapEmpty k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapEmpty (Ty.substF ρ k) (Ty.substF ρ v)
  | mapSize k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapSize (Ty.substF ρ k) (Ty.substF ρ v)
  | mapIsEmpty k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapIsEmpty (Ty.substF ρ k) (Ty.substF ρ v)
  | mapContains k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapContains (Ty.substF ρ k) (Ty.substF ρ v)
  | mapGet k v hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapGet (Ty.substF ρ k) (Ty.substF ρ v) (by rw [keyTy_substF ρ hk]; exact hk)
  | mapGetD k v hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapGetD (Ty.substF ρ k) (Ty.substF ρ v) (by rw [keyTy_substF ρ hk]; exact hk)
  | mapInsert k v hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapInsert (Ty.substF ρ k) (Ty.substF ρ v) (by rw [keyTy_substF ρ hk]; exact hk)
  | mapInsertIfNew k v hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapInsertIfNew (Ty.substF ρ k) (Ty.substF ρ v) (by rw [keyTy_substF ρ hk]; exact hk)
  | mapErase k v hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapErase (Ty.substF ρ k) (Ty.substF ρ v) (by rw [keyTy_substF ρ hk]; exact hk)
  | mapKeys k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapKeys (Ty.substF ρ k) (Ty.substF ρ v)
  | mapValues k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapValues (Ty.substF ρ k) (Ty.substF ρ v)
  | mapToList k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapToList (Ty.substF ρ k) (Ty.substF ρ v)
  | mapGetBoxed k v hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapGetBoxed (Ty.substF ρ k) (Ty.substF ρ v) (by rw [keyTy_substF ρ hk]; exact hk)
  | mapGetPresent k v hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapGetPresent (Ty.substF ρ k) (Ty.substF ρ v) (by rw [keyTy_substF ρ hk]; exact hk)
  | mapOfList k v hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapOfList (Ty.substF ρ k) (Ty.substF ρ v) (by rw [keyTy_substF ρ hk]; exact hk)
  | mapInsertMany k v hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapInsertMany (Ty.substF ρ k) (Ty.substF ρ v) (by rw [keyTy_substF ρ hk]; exact hk)
  | mapUnion k v hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapUnion (Ty.substF ρ k) (Ty.substF ρ v) (by rw [keyTy_substF ρ hk]; exact hk)
  | mapInter k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapInter (Ty.substF ρ k) (Ty.substF ρ v)
  | mapDiff k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapDiff (Ty.substF ρ k) (Ty.substF ρ v)
  | mapAlter k v hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapAlter (Ty.substF ρ k) (Ty.substF ρ v) (by rw [keyTy_substF ρ hk]; exact hk)
  | mapAlterBoxed k v hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapAlterBoxed (Ty.substF ρ k) (Ty.substF ρ v) (by rw [keyTy_substF ρ hk]; exact hk)
  | mapModify k v hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapModify (Ty.substF ρ k) (Ty.substF ρ v) (by rw [keyTy_substF ρ hk]; exact hk)
  | mapFilter k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapFilter (Ty.substF ρ k) (Ty.substF ρ v)
  | mapAll k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapAll (Ty.substF ρ k) (Ty.substF ρ v)
  | mapAny k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.mapAny (Ty.substF ρ k) (Ty.substF ρ v)
  | setOfList k hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.setOfList (Ty.substF ρ k) (by rw [keyTy_substF ρ hk]; exact hk)
  | setInsertMany k hk => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.setInsertMany (Ty.substF ρ k) (by rw [keyTy_substF ρ hk]; exact hk)
  | setEq k => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.setEq (Ty.substF ρ k)
  | setFilter k => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.setFilter (Ty.substF ρ k)
  | setAll k => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.setAll (Ty.substF ρ k)
  | setAny k => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.setAny (Ty.substF ρ k)
  | tmapEmpty k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapEmpty (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapInsert k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapInsert (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapErase k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapErase (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapGet k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapGet (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapGetD k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapGetD (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapContains k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapContains (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapSize k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapSize (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapIsEmpty k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapIsEmpty (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapToList k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapToList (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapKeys k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapKeys (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapValues k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapValues (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapMinKey k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapMinKey (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapMaxKey k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapMaxKey (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapOfList k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapOfList (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapSetOfList k => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapSetOfList (Ty.substF ρ k)
  | tmapFoldl k v b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapFoldl (Ty.substF ρ k) (Ty.substF ρ v) (Ty.substF ρ b)
  | tmapSetFoldl k b => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapSetFoldl (Ty.substF ρ k) (Ty.substF ρ b)
  | tmapFilter k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapFilter (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapSetFilter k => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapSetFilter (Ty.substF ρ k)
  | tmapAny k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapAny (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapAll k v => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapAll (Ty.substF ρ k) (Ty.substF ρ v)
  | tmapSetAny k => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapSetAny (Ty.substF ρ k)
  | tmapSetAll k => by
    simpa only [List.map_cons, List.map_nil, Ty.substF, Ty.substFs, seqK_substF] using Sig.tmapSetAll (Ty.substF ρ k)


/-! ## A declared type's fields at an instance -/

mutual
/-- Two instantiations that agree on the parameters `t` mentions agree on `t`. -/
theorem _root_.Leanto.IR.Ty.substF_congr {ps : List String} {ρ₁ ρ₂ : String → Ty}
    (h : ∀ n ∈ ps, ρ₁ n = ρ₂ n) : ∀ t : Ty, t.varsIn ps = true → Ty.substF ρ₁ t = Ty.substF ρ₂ t
  | .list t, hv | .array t, hv | .option t, hv => by
    simp only [Ty.varsIn] at hv; simp only [Ty.substF, Ty.substF_congr h t hv]
  | .except a b, hv | .prod a b, hv | .map a b, hv | .tmap a b, hv => by
    simp only [Ty.varsIn, Bool.and_eq_true] at hv
    simp only [Ty.substF, Ty.substF_congr h a hv.1, Ty.substF_congr h b hv.2]
  | .fn as r, hv => by
    simp only [Ty.varsIn, Bool.and_eq_true] at hv
    simp only [Ty.substF, Ty.substFs_congr h as hv.1, Ty.substF_congr h r hv.2]
  | .named n as, hv => by
    simp only [Ty.varsIn] at hv; simp only [Ty.substF, Ty.substFs_congr h as hv]
  | .var n, hv => by simp only [Ty.varsIn, List.contains_iff_mem] at hv; exact h n hv
  | .nat, _ | .int, _ | .bool, _ | .string, _ | .unit, _ | .float, _ | .char, _ | .uint _, _
  | .sint _, _ | .index, _ | .bounded _, _ | .strBuf, _ => rfl

theorem _root_.Leanto.IR.Ty.substFs_congr {ps : List String} {ρ₁ ρ₂ : String → Ty}
    (h : ∀ n ∈ ps, ρ₁ n = ρ₂ n) : ∀ ts : List Ty, Ty.varsIns ps ts = true → Ty.substFs ρ₁ ts = Ty.substFs ρ₂ ts
  | [], _ => rfl
  | t :: ts, hv => by
    simp only [Ty.varsIns, Bool.and_eq_true] at hv
    simp only [Ty.substFs, Ty.substF_congr h t hv.1, Ty.substFs_congr h ts hv.2]
end

theorem lookup_zip_map (f : Ty → Ty) :
    ∀ (ps : List String) (as : List Ty) (n : String),
      (ps.zip (as.map f)).lookup n = ((ps.zip as).lookup n).map f
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, a :: as, n => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup]
    split
    · rfl
    · exact lookup_zip_map f ps as n

theorem lookup_zip_isSome : ∀ (ps : List String) (as : List Ty) (n : String),
    as.length = ps.length → n ∈ ps → ((ps.zip as).lookup n).isSome
  | [], _, _, _, h => by cases h
  | p :: ps, [], _, hl, _ => by simp at hl
  | p :: ps, a :: as, n, hl, h => by
    simp only [List.zip_cons_cons, List.lookup]
    split
    · rfl
    · rename_i hne
      have : n ∈ ps := by
        rcases List.mem_cons.1 h with rfl | h
        · simp at hne
        · exact h
      exact lookup_zip_isSome ps as n (by simpa using hl) this

/-- A declared field type, at a named type's arguments, then at an instance:
the field type at the arguments' instances. -/
theorem field_substF (ρ : String → Ty) {ps : List String} {as : List Ty} {u : Ty}
    (hv : u.varsIn ps = true) (hl : as.length = ps.length) :
    Ty.substF ρ (u.subst (ps.zip as)) = u.subst (ps.zip (as.map (Ty.substF ρ))) := by
  rw [Ty.subst_eq, Ty.subst_eq, Ty.substF_substF]
  refine Ty.substF_congr (ps := ps) (fun n hn => ?_) u hv
  simp only [lookupSub, lookup_zip_map]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (lookup_zip_isSome ps as n hl hn)
  rw [hx]
  rfl

/-- A constructor's fields at an instance of its type: the fields at that instance. -/
theorem struct_ok {E : Env} (hd : E.declsOk = true) {n m : Lean.Name} {ps : List String} {fs : List Field}
    (h : E.types[n]? = some (.struct m ps fs)) : ∀ f ∈ fs, f.ty.varsIn ps = true := by
  have hm : (n, TypeDecl.struct m ps fs) ∈ E.types.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.2 h
  have := List.all_eq_true.1 hd _ hm
  simpa using this

theorem union_ok {E : Env} (hd : E.declsOk = true) {n m : Lean.Name} {ps : List String} {cs : List Ctor}
    (h : E.types[n]? = some (.union m ps cs)) : ∀ k ∈ cs, ∀ f ∈ k.fields, f.ty.varsIn ps = true := by
  have hm : (n, TypeDecl.union m ps cs) ∈ E.types.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.2 h
  have := List.all_eq_true.1 hd _ hm
  simpa using this

theorem ctorFields_substF (ρ : String → Ty) {E : Env} (hd : E.declsOk = true) {t : Ty} {c : String}
    {fs : List (String × Ty)} (h : ctorFields E t c = some fs) :
    ctorFields E (t.substF ρ) c = some (fs.map fun p => (p.1, p.2.substF ρ)) := by
  cases t with
  | named n as =>
    simp only [ctorFields, Ty.substF, Ty.substFs_eq_map] at h ⊢
    split at h
    · rename_i m ps fds ht
      split at h
      · rename_i hl
        cases h
        simp only [List.length_map, hl, ↓reduceIte, List.map_map, Option.some.injEq]
        refine List.map_congr_left fun f hf => ?_
        simp only [Function.comp, Prod.mk.injEq, true_and]
        exact (field_substF ρ (struct_ok hd ht f hf) (by simpa using hl)).symm
      · cases h
    · rename_i m cs tags ht
      split at h
      · cases h; simp_all
      · cases h
    · rename_i m ps cs ht
      split at h
      · rename_i hl
        simp only [List.length_map, hl, ↓reduceIte]
        cases hk : cs.find? (·.name == c) with
        | none => rw [hk] at h; cases h
        | some k =>
          rw [hk] at h
          cases h
          simp only [Option.map_some, List.map_map, Option.some.injEq]
          refine List.map_congr_left fun f hf => ?_
          simp only [Function.comp, Prod.mk.injEq, true_and]
          exact (field_substF ρ (union_ok hd ht k (List.mem_of_find?_eq_some hk) f hf) (by simpa using hl)).symm
      · cases h
    · cases h
  | _ =>
    unfold ctorFields at h ⊢
    split at h <;> first | contradiction | (cases h; first | rfl | (simp only [Ty.substF]; rfl) | simp_all [Ty.substF])
end Leanto.IR.Typing
