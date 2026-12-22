import Leanto.Backend.Rust.RustFile
/-!
# What the host's functions are taken for

`Held`: how Rust holds a value of Lean. `HostFns`: the functions that the host passes in give what the theorem takes them to
give. `text_ok` is what then holds of a file: a call of a function in it gives what the Lean function gives.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Model
attribute [local instance] rustLang

/-- `u` is how Rust holds the core value `v` of type `τ`. -/
def Held [JHost] (D : Types) (W : Tree.W) (τ : Ty) (v : V) (u : Val) : Prop := ∃ w, Rep D τ v w ∧ Same W τ w u
def HeldAll [JHost] (D : Types) (W : Tree.W) (ts : List Ty) (vs : List V) (us : List Val) : Prop := ∃ ws, RepL D ts vs ws ∧ SameL W ts ws us

mutual
/-- No function, and none inside. -/
def isData : Val → Bool
  | .fn _ => false
  | .data _ fs => isDataF fs
  | .list vs | .arr vs | .tuple vs => isDataL vs
  | .some v => isData v
  | _ => true
def isDataL : List Val → Bool | [] => true | v :: vs => isData v && isDataL vs
def isDataF : List (String × Val) → Bool | [] => true | (_, v) :: fs => isData v && isDataF fs
end
theorem isDataF_zip : ∀ {fs : List String} {vs : List Val}, fs.length = vs.length → isDataF (fs.zip vs) = isDataL vs
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.zip_cons_cons, isDataF, isDataL, isDataF_zip (Nat.succ.inj h)]
theorem zip_snd : ∀ {fs : List String} {xs ys : List Val}, fs.length = xs.length → fs.length = ys.length → fs.zip xs = fs.zip ys → xs = ys
  | [], [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h, h', e => by
    simp only [List.zip_cons_cons, List.cons.injEq, Prod.mk.injEq, true_and] at e
    rw [e.1, zip_snd (Nat.succ.inj h) (Nat.succ.inj h') e.2]

theorem same_vals {W : Tree.W} {ts js js' vs vs'} {fs : List String} (hl : fs.length = ts.length) (h : SameL W ts js vs) (h' : SameL W ts js' vs') (e : fs.zip vs = fs.zip vs') : vs = vs' :=
  zip_snd (hl.trans ((SameL.length h).1.trans (SameL.length h).2)) (hl.trans ((SameL.length h').1.trans (SameL.length h').2)) e
/-- The type's definition is the one that is known. -/
macro "same_type " hd:ident : tactic => `(tactic| (rename (Tree.W.data _ _ = some _) => hd'; rw [$hd:ident] at hd'; cases hd'))
/-- What Rust holds says what the proved tree holds. -/
theorem Same.unique {W : Tree.W} (hW : W.ok = true) {t w w' u} (h : Same W t w u) (h' : Same W t w' u) (hu : isData u = true) : w = w' := by
  refine Same.rec (motive_1 := fun t w u _ => ∀ w', Same W t w' u → isData u = true → w = w') (motive_2 := fun ts ws us _ => ∀ ws', SameL W ts ws' us → isDataL us = true → ws = ws')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h w' h' hu
  · intro _ w' h' hu; cases h' <;> first | rfl | simp_all [boolTy]
  · intro _ w' h' hu; cases h' <;> first | rfl | simp_all [boolTy]
  · intro _ w' h' hu; cases h' <;> first | rfl | simp_all [boolTy]
  · intro _ _ w' h' hu; cases h' <;> first | rfl | simp_all [boolTy]
  · intro _ _ _ w' h' hu; cases h' <;> first | rfl | simp_all [boolTy]
  · intro _ w' h' hu; cases h' <;> first | rfl | simp_all [boolTy]
  · intro _ _ _ w' h' hu; cases hu
  · intro t js vs h1 ih w' h' hu
    cases h' with | arr h' =>
    have e := (SameL.length h1).2.trans (SameL.length h').2.symm
    rw [← e] at h'; rw [ih _ h' hu]
  · intro t d hd hk w' h' hu
    generalize hv : Val.list [] = v at h'
    cases h' <;> cases hv
    rfl
  · intro t d n k a h x j vs hd hk hc h1 h2 ih1 ih2 w' h' hu
    generalize hv : Val.list (_ :: vs) = v at h'
    cases h' <;> cases hv
    same_type hd
    rename (d.ctors = _) => hc'; rw [hc] at hc'; cases hc'
    rename (Same W a _ _) => h1'; rename (Same W t _ _) => h2'
    simp only [isData, isDataL, Bool.and_eq_true] at hu
    rw [ih1 _ h1' hu.1, ih2 _ h2' (by simpa only [isData] using hu.2)]
  · intro t d hd hk w' h' hu; cases h'; rfl
  · intro t d n k f a j v hd hk hc h1 ih w' h' hu
    cases h' with | some hd' _ hc' h1' =>
    rw [hd] at hd'; cases hd'; rw [hc] at hc'; cases hc'
    rw [ih _ h1' (by simpa only [isData] using hu)]
  · intro t d hd hk w' h' hu; cases h'; rfl
  · intro t d n k fs js vs hd hk hc hf h1 ih w' h' hu
    generalize hv : Val.data ["rt", "Node"] ((fs.map (·.1)).zip vs) = v at h'
    cases h' <;> first | cases hv; done | skip
    all_goals same_type hd
    case refine_14.node.refl =>
      rename (d.ctors = _) => hc'; rw [hc] at hc'; cases hc'
      rename (SameL W _ _ _) => h1'
      have e := same_vals (by simp) h1 h1' (Val.data.inj hv).2; subst e
      rw [isData, isDataF_zip (by simpa using (SameL.length h1).1.trans (SameL.length h1).2)] at hu
      rw [ih _ h1' hu]
    all_goals (simp_all [plain]; done)
  · intro t d k fs js vs hd hp hs hc h1 ih w' h' hu
    cases h' with | pair hd' _ _ hc' h1' =>
    rw [hd] at hd'; cases hd'; rw [hc] at hc'; cases hc'
    rw [ih _ h1' (by simpa only [isData] using hu)]
  · intro t d s hd hp hs hm w' h' hu
    have hm := And.intro hm trivial
    generalize hv : Val.data (W.ctor d s) [] = v at h'
    cases h' <;> first | cases hv; done | skip
    all_goals same_type hd
    case refine_16.enum.refl =>
      rename (_ ∈ _) => hm'
      rw [ctor_inj hW hd hm.1 hm' (Val.data.inj hv).1]
    all_goals (simp_all [plain]; done)
  · intro t d k fs js vs hd hp hs hc h1 ih w' h' hu
    generalize hv : Val.data (base d) ((fs.map (W.field ·.1)).zip vs) = v at h'
    cases h' <;> first | cases hv; done | skip
    all_goals same_type hd
    case refine_17.struct.refl =>
      rename (d.ctors = _) => hc'; rw [hc] at hc'; cases hc'
      rename (SameL W _ _ _) => h1'
      have e := same_vals (by simp) h1 h1' (Val.data.inj hv).2; subst e
      rw [isData, isDataF_zip (by simpa using (SameL.length h1).1.trans (SameL.length h1).2)] at hu
      rw [ih _ h1' hu]
    all_goals (simp_all [plain]; done)
  · intro t d k fs js vs hd hp hs hc h1 ih w' h' hu
    have hc := And.intro hc trivial
    generalize hv : Val.data (W.ctor d k) ((fs.map (W.field ·.1)).zip vs) = v at h'
    cases h' <;> first | cases hv; done | skip
    all_goals same_type hd
    case refine_18.union.refl =>
      rename (d.ctors.lookup _ = _) => hc'
      have e := ctor_inj hW hd (List.mem_map_of_mem (f := (·.1)) (lookup_mem hc.1)) (List.mem_map_of_mem (f := (·.1)) (lookup_mem hc')) (Val.data.inj hv).1
      subst e; rw [hc.1] at hc'; cases hc'
      rename (SameL W _ _ _) => h1'
      have e := same_vals (by simp) h1 h1' (Val.data.inj hv).2; subst e
      rw [isData, isDataF_zip (by simpa using (SameL.length h1).1.trans (SameL.length h1).2)] at hu
      rw [ih _ h1' hu]
    all_goals (simp_all [plain]; done)
  · intro w' h' _; cases h'; rfl
  · intro t ts j js v vs h1 h2 ih1 ih2 w' h' hu
    cases h' with | cons h1' h2' =>
    simp only [isDataL, Bool.and_eq_true] at hu
    rw [ih1 _ h1' hu.1, ih2 _ h2' hu.2]

/-- The host's functions are what the theorem takes them for: where the oracle's `k` answers, Rust can hold the arguments, and
`h k`, given them, returns the answer. (Of the types that `k` takes: see `HostOK`.) -/
def HostFns [JHost] [Oracle] (D : Types) (W : Tree.W) (h : Nat → List Val → Option Val) : Prop :=
  ∀ (k : Nat) (ts : List Ty) (r : Ty) (vs : List V) (v : V) (ws : List J), (JHost.ty k).apply ts = some r → r.isFn = false → RepL D ts vs ws → Oracle.ext k vs = some v →
    (∃ us, SameL W ts ws us) ∧ ∀ us, SameL W ts ws us → ∃ u, h k us = some u ∧ isData u = true ∧ Held D W r v u
/-- With no host functions there is nothing to ask. -/
theorem HostFns.none [JHost] (D : Types) (W h) : @HostFns _ ⟨fun _ _ => Option.none⟩ D W h := by
  intro _ _ _ _ _ _ _ _ _ e; cases e
theorem uncurry_apply : ∀ {t : Ty} {ts r}, t.apply ts = some r → r.isFn = false → t.uncurry = (ts, r)
  | t, [], r, h, hr => by
    simp only [Ty.apply, Option.some.injEq] at h; subst h
    cases t <;> first | rfl | cases hr
  | .fn a r', b :: ts, r, h, hr => by
    simp only [Ty.apply] at h; split at h
    · rename_i e; subst e; simp only [Ty.uncurry, uncurry_apply h hr]
    · cases h
  | .nat, _ :: _, _, h, _ | .int, _ :: _, _, h, _ | .str, _ :: _, _, h, _ | .char, _ :: _, _, h, _ | .u _, _ :: _, _, h, _ | .arr _, _ :: _, _, h, _ | .data _, _ :: _, _, h, _ => by cases h

/-- A call in a file of the core program's functions, with host functions that are as `HostFns` says: `core_to_rs`, where nothing
is left of the proved tree. -/
theorem text_ok [J0 : JHost] [Oracle] {C : ToJS.Cfg} {P : Prog} {c : Cx} {W : Tree.W} {fns : List Read.Fn} {h : Nat → List Val → Option Val} (hT : C.TypesOK) (hh : HostFns C.D W h)
    (hJ : (ToJS.toJS C P).isSome = true) (hB : Base W c) (hN : fns.find? (·.name == "Some") = none) (H : ∀ p ∈ P, fnWritten C c fns p = true)
    {f g ps b ts r vs v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, r)) (hv : Ev P (ps.zip vs) b v) :
    ∀ us, HeldAll C.D W ts vs us → ∃ u, Held C.D W r v u ∧ Gives (Model.call · ⟨fns, h⟩ g us) u := by
  intro us ⟨ws, hr, hs⟩
  classical
  obtain ⟨JP, hJ⟩ := Option.isSome_iff_exists.1 hJ
  -- `w` is what the host's `k` returns at `ws`, for the oracle and for Rust
  let Ans (k : Nat) (τ : Ty) (ws : List J) (w : J) : Prop :=
    (∀ ts r vs v, (J0.ty k).apply ts = some r → r.isFn = false → RepL C.D ts vs ws → Oracle.ext k vs = some v → Rep C.D r v w) ∧
    ∀ us, SameL W τ.uncurry.1 ws us → ∃ u, h k us = some u ∧ Same W τ.uncurry.2 w u
  letI J1 : JHost := ⟨J0.ty, fun k τ ws => if e : ∃ w, Ans k τ ws w then some e.choose else none⟩
  have hosts : HostOk W ⟨fns, h⟩ := by
    intro k τ ws w vs e s
    change (if e : ∃ w, Ans k τ ws w then some e.choose else none) = some w at e
    split at e
    · rename_i e'; cases e; exact e'.choose_spec.2 vs s
    · cases e
  have ok : ToJS.HostOK C.D := by
    intro k ts r vs ws v ha hf hr he
    have hr := RepL.types (J := J1) (J' := J0) rfl hr
    obtain ⟨⟨us, s⟩, H⟩ := hh k ts r vs v ws ha hf hr he
    obtain ⟨u, hu, hd, w, hw, sw⟩ := H us s
    have un : (J0.ty k).uncurry = (ts, r) := uncurry_apply ha hf
    have e' : ∃ w, Ans k (J0.ty k) ws w := by
      refine ⟨w, fun ts' r' vs' v' ha' hf' hr' he' => ?_, fun us' s' => ?_⟩
      · have e := un.symm.trans (uncurry_apply ha' hf'); cases e
        obtain ⟨u', hu', _, w', hw', sw'⟩ := (hh k ts r vs' v' ws ha' hf' hr' he').2 us s
        rw [hu] at hu'; cases hu'
        rw [sw.unique hB.ok sw' hd]; exact hw'
      · have s' : SameL W (J0.ty k).uncurry.1 ws us' := s'
        rw [un] at s'
        show ∃ u, h k us' = some u ∧ Same W (J0.ty k).uncurry.2 w u
        rw [un]
        obtain ⟨u', hu', _, w', hw', sw'⟩ := H us' s'
        rw [@Rep.unique _ J0 _ _ _ _ _ hw hw']; exact ⟨u', hu', sw'⟩
    exact ⟨e'.choose, dite_eq_left e', Rep.types (J := J0) (J' := J1) rfl (e'.choose_spec.1 ts r vs v ha hf hr he)⟩
  obtain ⟨w, u, a, b, d⟩ := core_to_rs hT ok hJ hB (file_of hB.w hJ hN H) hosts hf hS (RepL.types (J := J0) (J' := J1) rfl hr) hg hsig hs hv
  exact ⟨u, ⟨w, Rep.types (J := J1) (J' := J0) rfl a, b⟩, d⟩
end Leanto.Backend.Rust.Tree
