import Leanto.Backend.TypeScript.TreeProof
/-!
# A file, function by function

`fnWritten` compares the functions that a file reads as with those that the proofs are about; the kernel works it out, some
functions at a time. `text_ok` is what then holds of the file: a call of a function in it gives what the Lean function gives.
-/
namespace Leanto.Backend.TypeScript
open Leanto.Core Leanto.Verification Correctness.Runtime
attribute [local instance] jsLang

/-! ## What a value of Lean is in TypeScript -/

/-- `u` is how TypeScript holds the core value `v` of type `τ`. -/
def Held [JHost] (D : Types) (τ : Ty) (v : V) (u : Val) : Prop := ∃ w, Rep D τ v w ∧ Same w u
def HeldAll [JHost] (D : Types) (ts : List Ty) (vs : List V) (us : List Val) : Prop := ∃ ws, RepL D ts vs ws ∧ SameAll ws us

mutual
/-- No function, and none inside. -/
def Val.isData : Val → Bool
  | .fn _ => false
  | .obj fs => Val.isDataF fs
  | .arr vs => Val.isDataL vs
  | _ => true
def Val.isDataL : List Val → Bool | [] => true | v :: vs => v.isData && Val.isDataL vs
def Val.isDataF : List (String × Val) → Bool | [] => true | (_, v) :: fs => v.isData && Val.isDataF fs
end

/-- The host's functions are what the theorem takes them for: where the oracle's `k` answers, TypeScript can hold the arguments,
and `h k`, given them, returns the answer. (Of the types that `k` takes: see `HostOK`.) -/
def HostFns [JHost] [Oracle] (D : Types) (h : Nat → List Val → Option Val) : Prop :=
  ∀ (k : Nat) (ts : List Ty) (r : Ty) (vs : List V) (v : V) (ws : List J), (JHost.ty k).apply ts = some r → r.isFn = false → RepL D ts vs ws → Oracle.ext k vs = some v →
    (∃ us, SameAll ws us) ∧ ∀ us, SameAll ws us → ∃ u, h k us = some u ∧ u.isData = true ∧ Held D r v u
/-- With no host functions there is nothing to ask. -/
theorem HostFns.none [JHost] (D : Types) (h) : @HostFns _ ⟨fun _ _ => Option.none⟩ D h := by
  intro _ _ _ _ _ _ _ _ _ e; cases e

mutual
/-- How a value is held is a matter of the types of the host's functions, not of what they return. -/
theorem Rep.types {J J' : JHost} {D τ v w} (e : J.ty = J'.ty) (h : @Rep _ J D τ v w) : @Rep _ J' D τ v w := by
  cases h with
  | nat => exact .nat
  | int => exact .int
  | str => exact .str
  | char h => exact .char h
  | fn h => exact .fn (by rw [← e]; exact h)
  | u h => exact .u h
  | arr h => exact .arr (RepL.types e h)
  | data h h' l => exact .data h h' (RepL.types e l)
theorem RepL.types {J J' : JHost} {D ts vs ws} (e : J.ty = J'.ty) (h : @RepL _ J D ts vs ws) : @RepL _ J' D ts vs ws := by
  cases h with
  | nil => exact .nil
  | cons h l => exact .cons (Rep.types e h) (RepL.types e l)
end
mutual
theorem Rep.unique [JHost] {D τ v w w'} (h : Rep D τ v w) (h' : Rep D τ v w') : w = w' := by
  cases h with
  | nat | int | str | char | fn | u => cases h'; rfl
  | arr h => cases h' with | arr h' => rw [RepL.unique h h']
  | data hd hc h => cases h' with | data hd' hc' h' =>
    rw [hd] at hd'; cases hd'; rw [hc] at hc'; cases hc'; rw [RepL.unique h h']
theorem RepL.unique [JHost] {D ts vs ws ws'} (h : RepL D ts vs ws) (h' : RepL D ts vs ws') : ws = ws' := by
  cases h with
  | nil => cases h'; rfl
  | cons h hs => cases h' with | cons h' hs' => rw [Rep.unique h h', RepL.unique hs hs']
end

mutual
theorem Same.unique {w w' u} (h : Same w u) (h' : Same w' u) (hu : u.isData = true) : w = w' := by
  cases h with
  | big | bool | null | undef => cases h'; rfl
  | @num n => generalize hx : Val.num (n : Int) = x at h'; cases h' <;> cases hx; rfl
  | @str s => generalize hx : Val.str (TSString.enc s.toList) = x at h'; cases h' <;> simp only [Val.str.injEq, reduceCtorEq] at hx; rw [String.toList_inj.1 (enc_inj hx)]
  | obj h => cases h' with | obj h' => rw [SameF.unique h h' hu]
  | arr h => cases h' with | arr h' => rw [SameAll.unique h h' hu]
  | fn => cases hu
theorem SameAll.unique {ws ws' us} (h : SameAll ws us) (h' : SameAll ws' us) (hu : Val.isDataL us = true) : ws = ws' := by
  cases h with
  | nil => cases h'; rfl
  | cons h hs => cases h' with | cons h' hs' =>
    simp only [Val.isDataL, Bool.and_eq_true] at hu
    rw [Same.unique h h' hu.1, SameAll.unique hs hs' hu.2]
theorem SameF.unique {ws ws' us} (h : SameF ws us) (h' : SameF ws' us) (hu : Val.isDataF us = true) : ws = ws' := by
  cases h with
  | nil => cases h'; rfl
  | cons h hs => cases h' with | cons h' hs' =>
    simp only [Val.isDataF, Bool.and_eq_true] at hu
    rw [Same.unique h h' hu.1, SameF.unique hs hs' hu.2]
end

/-! ## The check -/

/-- The names that no variable has. -/
def reserved (own : List Func) : List String := "rt" :: globals ++ own.map (·.name)
/-- `n` is written as a name of the file's own, not `rt.f`. -/
def isOwn (n : String) : Bool := match path n with | .id m => Names.same m n | _ => false
theorem isOwn_eq {n} (h : isOwn n = true) : path n = .id n := by
  unfold isOwn at h; split at h
  · rename_i e; rw [Names.same_eq] at h; rw [e, eq_of_beq h]
  · cases h
/-- `find`, by the names' numbers (Leanto/Core/Names.lean). -/
def findN (own : List Func) (n : String) : Option Func := List.find? (fun g => Names.same g.name n) own
theorem findN_eq (own n) : findN own n = find own n := by
  unfold findN find; congr 1; funext g; rw [Names.same_eq]; rfl
/-- A function of the program translates, and the translation is, under its name of `N`, the file's function; or it is none that
this is said of. -/
def fnWritten (C : ToJS.Cfg) (N : List (String × String)) (own : List Func) (R : List String) (p : String × List String × E) : Bool :=
  match ToJS.fnJS C 200 p.1 p.2.1 p.2.2, Names.look p.1 N with
  | none, _ => false
  | some _, none => true
  | some fn, some n => match findN own n with
    | some g => isOwn n && Names.has R n && fn.params.all (fun x => !Names.has R x) && okSs ⟨N⟩ R fn.body &&
      (funcOf ⟨N⟩ (fun _ => some "") [] p.1 fn).agrees g && Func.ok ⟨own, rt, fun _ _ => none⟩ g
    | none => false
/-- `fnWritten` of the first `k`. -/
def writtenUpTo (C : ToJS.Cfg) (N : List (String × String)) (own : List Func) (R : List String) : Nat → Prog → Bool
  | 0, _ => true
  | _, [] => true
  | k + 1, p :: l => fnWritten C N own R p && writtenUpTo C N own R k l
theorem written_upTo {C N own R} : ∀ {k : Nat} {l : Prog}, writtenUpTo C N own R k l = true →
    (∀ p ∈ l.drop k, fnWritten C N own R p = true) → ∀ p ∈ l, fnWritten C N own R p = true
  | 0, _, _, h => h
  | _ + 1, [], _, _ => nofun
  | k + 1, p :: l, hk, h => by
    simp only [writtenUpTo, Bool.and_eq_true] at hk
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hk.1
    · exact written_upTo hk.2 h q hq

theorem written_nil {C N own R} : ∀ p ∈ ([] : Prog), fnWritten C N own R p = true := nofun

/-- So the whole program translates. -/
theorem written_isSome {C N own R} {P : Prog} (hD : C.D.all (fun (_, d) => ToJS.okShape C.D d) = true)
    (H : ∀ p ∈ P, fnWritten C N own R p = true) : (ToJS.toJS C P).isSome = true := by
  refine ToJS.toJS_isSome_of hD ?_
  clear hD
  induction P with
  | nil => trivial
  | cons p l ih =>
    refine ⟨?_, ih fun q h => H q (.tail _ h)⟩
    have h := H p (.head _)
    unfold fnWritten at h
    split at h
    · cases h
    all_goals (rename_i e _; simp [ToJS.fnOK, e])

theorem fnsJS_lookup {C} : ∀ {Q : Prog} {JP : JProg} {f fn}, ToJS.fnsJS C 200 Q = some JP → JP.lookup f = some fn →
    ∃ ps e, (f, ps, e) ∈ Q ∧ ToJS.fnJS C 200 f ps e = some fn
  | [], _, _, _, h, hl => by cases h; cases hl
  | (g, ps, e) :: Q, JP, f, fn, h, hl => by
    simp only [ToJS.fnsJS, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g', hg, JP', hJ, h⟩ := h
    cases h
    simp only [List.lookup] at hl
    split at hl
    · rename_i he; cases hl; have := eq_of_beq he; subst this; exact ⟨ps, e, .head _, hg⟩
    · obtain ⟨ps', e', hm, h⟩ := fnsJS_lookup hJ hl; exact ⟨ps', e', .tail _ hm, h⟩

theorem written_of [JHost] {C : ToJS.Cfg} {P : Prog} {JP : JProg} {N own} {h : Nat → List Val → Option Val} (hJ : ToJS.toJS C P = some JP)
    (free : ("rt" :: globals).all (fun g => (find own g).isNone) = true) (H : ∀ p ∈ P, fnWritten C N own (reserved own) p = true)
    (hosts : ∀ {k τ ws vs w}, JHost.host k τ ws = some w → SameAll ws vs → ∃ v, h k vs = some v ∧ Same w v) :
    Written N JP ⟨own, rt, h⟩ (reserved own) where
  rt := rfl
  free g hg := by simpa using List.all_eq_true.1 free g (.tail _ hg)
  plain x hx := List.mem_append_left _ hx
  hosts := hosts
  fns {f n fn} hn hf := by
    unfold ToJS.toJS at hJ; split at hJ
    case isFalse => cases hJ
    obtain ⟨ps, e, hm, he⟩ := fnsJS_lookup hJ hf
    have := H _ hm
    simp only [fnWritten, Names.look_eq, hn, he, findN_eq, Names.has_eq] at this
    cases hg : find own n with
    | none => rw [hg] at this; cases this
    | some g =>
      rw [hg] at this
      refine ⟨g, ?_⟩
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at this
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
      exact ⟨h2, isOwn_eq h1, h3, h4, rfl, h5, h6⟩

/-- From Lean to the file: a call of its function `n` gives what `f` gives. -/
theorem text_ok [J0 : JHost] [Oracle] {C : ToJS.Cfg} {P : Prog} {N own} {h : Nat → List Val → Option Val} (hT : C.TypesOK) (hh : HostFns C.D h) (hJ : (ToJS.toJS C P).isSome = true)
    (free : ("rt" :: globals).all (fun g => (find own g).isNone) = true) (H : ∀ p ∈ P, fnWritten C N own (reserved own) p = true)
    {f n ps b ts r vs v} (hn : N.lookup f = some n) (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hv : Ev P (ps.zip vs) b v) :
    ∀ us, HeldAll C.D ts vs us → ∃ u, Held C.D r v u ∧ Calls ⟨own, rt, h⟩ n us u := by
  intro us ⟨ws, hr, hs⟩
  classical
  obtain ⟨JP, hJ⟩ := Option.isSome_iff_exists.1 hJ
  -- `w` is what the host's `k` returns at `ws`, for the oracle and for TypeScript
  let Ans (k : Nat) (ws : List J) (w : J) : Prop :=
    (∀ ts r vs v, (J0.ty k).apply ts = some r → r.isFn = false → RepL C.D ts vs ws → Oracle.ext k vs = some v → Rep C.D r v w) ∧
    ∀ us, SameAll ws us → ∃ u, h k us = some u ∧ Same w u
  letI J1 : JHost := ⟨J0.ty, fun k _ ws => if e : ∃ w, Ans k ws w then some e.choose else none⟩
  have hosts : ∀ {k τ ws vs w}, JHost.host k τ ws = some w → SameAll ws vs → ∃ v, h k vs = some v ∧ Same w v := by
    intro k τ ws vs w e s
    change (if e : ∃ w, Ans k ws w then some e.choose else none) = some w at e
    split at e
    · rename_i e'; cases e; exact e'.choose_spec.2 vs s
    · cases e
  have ok : ToJS.HostOK C.D := by
    intro k ts r vs ws v ha hf hr he
    have hr := RepL.types (J := J1) (J' := J0) rfl hr
    obtain ⟨⟨us, s⟩, H⟩ := hh k ts r vs v ws ha hf hr he
    obtain ⟨u, hu, hd, w, hw, sw⟩ := H us s
    have e' : ∃ w, Ans k ws w := by
      refine ⟨w, fun ts' r' vs' v' ha' hf' hr' he' => ?_, fun us' s' => ?_⟩
      · obtain ⟨u', hu', _, w', hw', sw'⟩ := (hh k ts' r' vs' v' ws ha' hf' hr' he').2 us s
        rw [hu] at hu'; cases hu'
        rw [sw.unique sw' hd]; exact hw'
      · obtain ⟨u', hu', _, w', hw', sw'⟩ := H us' s'
        rw [@Rep.unique J0 _ _ _ _ _ hw hw']; exact ⟨u', hu', sw'⟩
    exact ⟨e'.choose, dite_eq_left e', Rep.types (J := J0) (J' := J1) rfl (e'.choose_spec.1 ts r vs v ha hf hr he)⟩
  obtain ⟨w, u, a, b, c⟩ := core_to_ts hT ok hJ (written_of hJ free H hosts) hn hf hS (RepL.types (J := J0) (J' := J1) rfl hr) hs hv
  exact ⟨u, ⟨w, Rep.types (J := J1) (J' := J0) rfl a, b⟩, c⟩

/-! ## What the host calls

An exported function that takes or gives lists is written twice more: as the host's twin, which Lean has too
(Leanto/Frontend/HostTwin.lean), and under its own name as a call of the twin. -/

/-- `f` takes `k` arguments and is `return t(…)` of them. -/
def isWrapper (own : List Func) (k : Nat) (f t : String) : Bool :=
  match findN own f with
  | some g => Nat.beq g.params.length k && !Names.has g.params t && (findN own t).isSome &&
      S.sameL g.body [.ret (.call (.id t) (g.params.map .id))] && Func.ok ⟨own, rt, fun _ _ => none⟩ g
  | none => false

theorem zip_lookup : ∀ {ps : List String} {us : List Val}, distinct ps = true → ∀ p ∈ ps.zip us, (ps.zip us).lookup p.1 = some p.2
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: ps, u :: us, hd, p, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hd
    rcases List.mem_cons.1 h with rfl | h
    · simp only [List.zip_cons_cons, List.lookup, beq_self_eq_true]
    · have : p.1 ≠ x := fun e => hd.1 (e ▸ (List.of_mem_zip h).1)
      simp only [List.zip_cons_cons, List.lookup, beq_eq_false_iff_ne.2 this]; exact zip_lookup hd.2 p h
theorem evs_ids {M : Module} {ρ : Env} : ∀ {ps : List String} {us : List Val}, ps.length = us.length → (∀ p ∈ ps.zip us, ρ.lookup p.1 = some p.2) →
    EvalsAll M ρ (ps.map .id) us
  | [], [], _, _ => evs_nil
  | x :: ps, u :: us, hl, h => evs_cons (ev_id (h (x, u) (.head _))) (evs_ids (by simpa using hl) fun p hp => h p (.tail _ hp))

theorem wrapper_calls {own k f t h us u} (hw : isWrapper own k f t = true) (hk : us.length = k) (hc : Calls ⟨own, rt, h⟩ t us u) :
    Calls ⟨own, rt, h⟩ f us u := by
  unfold isWrapper at hw
  simp only [findN_eq, Names.has_eq] at hw
  cases hg : find own f with
  | none => rw [hg] at hw; cases hw
  | some g =>
    rw [hg] at hw
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hw
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw
    have hl : g.params.length = us.length := (Nat.eq_of_beq_eq_true h1).trans hk.symm
    have hd : distinct g.params = true := by
      simp only [Func.ok, Bool.and_eq_true] at h5; exact h5.1.1
    refine calls hg hl h5 ?_
    rw [S.sameL_eq _ _ h4]
    refine runs_ret (ev_own ?_ (evs_ids hl (zip_lookup hd)) hc)
    have : (g.params.zip us).lookup t = none := by
      rw [List.lookup_eq_none_iff]; intro p hp
      exact bne_iff_ne.2 fun (e : t = p.1) => h2 (by rw [e]; exact (List.of_mem_zip (a := p.1) (b := p.2) hp).1)
    simp only [callee, this]; rw [ite_eq_left h3]

/-- `isWrapper` of each: how many arguments, the function, and what it calls. -/
def wrappersOK (own : List Func) (ws : List (Nat × String × String)) : Bool := ws.all fun (k, f, t) => isWrapper own k f t
theorem wrapper_at {own ws k f t} {i : Nat} (h : wrappersOK own ws = true) (hi : ws[i]? = some (k, f, t)) : isWrapper own k f t = true :=
  List.all_eq_true.1 h _ (List.mem_of_getElem? hi)
/-- `text_ok` of the twin `n`, for the function `w` that calls it. -/
theorem wrapped_ok [JHost] {D ts vs own h r v n w} (H : ∀ us, HeldAll D ts vs us → ∃ u, Held D r v u ∧ Calls ⟨own, rt, h⟩ n us u)
    (hw : isWrapper own ts.length w n = true) : ∀ us, HeldAll D ts vs us → ∃ u, Held D r v u ∧ Calls ⟨own, rt, h⟩ w us u := fun us hu =>
  let ⟨u, a, b⟩ := H us hu
  ⟨u, a, wrapper_calls hw (by obtain ⟨_, r, s⟩ := hu; rw [← s.length, ← r.length.2, r.length.1]) b⟩

end Leanto.Backend.TypeScript
