import Leanto.Backend.Dyn.File
/-!
# What a call of a function in a file gives, for Python, Ruby and Java

`text_of`: what the Lean function gives, where the host's functions are what the theorem takes them for (Host.lean).
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree Leanto.Backend.Dyn

mutual
/-- No function, and none inside. -/
def isData : Val → Bool
  | .fn _ => false
  | .data _ fs => isDataF fs
  | .tup vs => isDataL vs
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

variable [Verification.Lang] [Hold]
/-- A list and a pair have in them what they are made of. -/
structure Whole : Prop where
  cons : ∀ {a b : Val}, isData (Hold.cons a b) = true → isData a = true ∧ isData b = true
  pair : ∀ {vs : List Val}, isData (Hold.pair vs) = true → isDataL vs = true
omit [Verification.Lang] in
theorem same_vals {W : Dyn.W} {ts js js' vs vs'} {fs : List String} (hl : fs.length = ts.length) (h : SameL W ts js vs) (h' : SameL W ts js' vs') (e : fs.zip vs = fs.zip vs') : vs = vs' :=
  zip_snd (hl.trans ((SameL.length h).1.trans (SameL.length h).2)) (hl.trans ((SameL.length h').1.trans (SameL.length h').2)) e
omit [Verification.Lang] in
/-- What the language holds says what the proved tree holds. -/
theorem same_unique {W : Dyn.W} (hW : W.okTypes = true) (hD : Whole) {t w w' u} (h : Same W t w u) (h' : Same W t w' u) (hu : isData u = true) : w = w' := by
  refine Same.rec (motive_1 := fun t w u _ => ∀ w', Same W t w' u → isData u = true → w = w') (motive_2 := fun ts ws us _ => ∀ ws', SameL W ts ws' us → isDataL us = true → ws = ws')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h w' h' hu
  · intro _ _ w' h' _; exact ((same_nil_iff h').1.1 rfl).symm
  · intro t d n k f u w v hd hs hc hn h1 ih w' h' hu
    rcases same_opt hW h' hd hs hc with ⟨_, rfl⟩ | ⟨_, h'⟩
    · exact absurd ((same_nil_iff h1).1.1 rfl) hn
    · exact ih _ h' hu
  · intro n w' h' _; obtain ⟨m, rfl, e⟩ := same_nat h'; cases e; rfl
  · intro n w' h' _; obtain ⟨m, rfl, e⟩ := same_int h'; cases e; rfl
  · intro n w' h' _; obtain ⟨m, rfl, e⟩ := same_str h'; cases e; rfl
  · intro n _ w' h' _; obtain ⟨m, _, rfl, e⟩ := same_chr h'; rw [Hold.chr_inj e]
  · intro k n _ w' h' _; obtain ⟨m, _, rfl, e⟩ := same_u h'; rw [Hold.u_inj e]
  · intro b w' h' _; obtain ⟨m, rfl, e⟩ := same_bool hW h'; cases e; rfl
  · intro _ _ _ _ _ hu; cases hu
  · intro t js vs h1 ih w' h' hu
    obtain ⟨js', vs', rfl, e, h'⟩ := same_arr h'
    cases e
    have e := (Alls.length h').trans (Alls.length (u := t) h1).symm
    unfold Alls at h'; rw [e] at h'; rw [ih _ h' hu]
  · intro t d n k u h a j v hd hk hc h1 h2 ih1 ih2 w' h' hu
    rcases same_list hW h' hd hk with ⟨_, e⟩ | ⟨_, _, _, _, _, _, _, hc', rfl, e, h1', h2'⟩
    · exact absurd e (Hold.full.2.2.1 _ _)
    · rw [hc] at hc'; cases hc'
      obtain ⟨rfl, rfl⟩ := Hold.cons_inj e
      obtain ⟨a, b⟩ := hD.cons hu
      rw [ih1 _ h1' a, ih2 _ h2' b]
  · intro t d n k fs js vs hd hb hc h1 ih w' h' hu
    rcases same_boxed hW h' hd hb with ⟨_, e⟩ | ⟨_, _, _, _, _, hc', rfl, e, h1'⟩
    · cases e
    · rw [hc] at hc'; cases hc'
      have e := same_vals (by simp) h1 h1' (Val.data.inj e).2; subst e
      rw [isData, isDataF_zip (by simpa using (SameL.length h1).1.trans (SameL.length h1).2)] at hu
      rw [ih _ h1' hu]
  · intro t d k fs js vs hd hs hc h1 ih w' h' hu
    obtain ⟨_, _, _, _, _, hc', h1', rfl, e⟩ := same_pair hW h' hd hs
    rw [hc] at hc'; cases hc'
    cases Hold.pair_inj e
    rw [ih _ h1' (hD.pair hu)]
  · intro t d s hd hs hm w' h' _
    obtain ⟨_, _, rfl, e⟩ := same_enum hW h' hd hs
    exact congrArg J.str (enum_inj hW hd hs ‹_› ‹_› (Hold.enum_inj e))
  · intro t d k fs js vs hd hs hc h1 ih w' h' hu
    obtain ⟨_, _, _, _, hc', h1', rfl, e⟩ := same_struct hW h' hd hs
    rw [hc] at hc'; cases hc'
    have e := same_vals (by simp) h1 h1' (Val.data.inj e).2; subst e
    rw [isData, isDataF_zip (by simpa using (SameL.length h1).1.trans (SameL.length h1).2)] at hu
    rw [ih _ h1' hu]
  · intro t d k fs js vs hd hs hl h1 ih w' h' hu
    obtain ⟨_, _, _, _, hl', h1', rfl, e, _⟩ := same_union hW h' hd hs
    have F := W.fine hW hd
    have ek := congrArg (·.1) (nodup_inj F.classes (lookup_mem hl) (lookup_mem hl') (Val.data.inj e).1)
    dsimp only at ek; subst ek
    rw [hl] at hl'; cases hl'
    have e := same_vals (by simp) h1 h1' (Val.data.inj e).2; subst e
    rw [isData, isDataF_zip (by simpa using (SameL.length h1).1.trans (SameL.length h1).2)] at hu
    rw [ih _ h1' hu]
  · intro _ h' _; cases h'; rfl
  · intro t ts j js v vs h1 h2 ih1 ih2 _ h' hu
    cases h' with | cons h1' h2' =>
    simp only [isDataL, Bool.and_eq_true] at hu
    rw [ih1 _ h1' hu.1, ih2 _ h2' hu.2]

/-- How the language holds values, where names are as `W` says. -/
def holds (W : Dyn.W) : Holds Val := ⟨Same W, SameL W, isData⟩

variable [Dy]
/-- A call in a file of the core program's functions, with host functions that are as `HostFns` says: `core_to`, where nothing is left
of the proved tree. -/
theorem text_of (lok : ∀ [JHost], LangOK) [J0 : JHost] [O : Oracle] {wr : Wr} {how : How} {bad} {C : ToJS.Cfg} {P : Prog} {cx : Unit' → String → Cx} {files} {W : Dyn.W} {M : Module} {taken : List String} {Ok : Dyn.Env → Prop}
    (hT : C.TypesOK) (hh : HostFns C.D (holds W) M.host) (hJ : (ToJS.toJS C P).isSome = true) (hW : W.okTypes = true) (hD : Whole)
    (hB : ∀ u ∈ files, ∀ f, varsOk u.no (cx u f).vars = true → Base (W.names u.fns) (· ∈ taken) (cx u f)) (hC : ∀ u f, (cx u f).sigs = W.sigs) (hM : W.fns ∈ files.map (·.fns))
    (hS : (M.fns.map Fun.name).Nodup) (hF : ∀ f ∈ M.fns, f.name ∈ taken) (hb : BadOk W M bad Ok) (hO : ∀ σ, Clear (· ∈ taken) σ → Ok σ)
    (L : ∀ [JHost] fs K, CallOk (W.names fs) (· ∈ taken) K M → HostOk (W.names fs) M → Laws wr (W.names fs) (· ∈ taken) K M ∧ HowOk how (W.names fs) (· ∈ taken) K M)
    (H : ∀ p ∈ P, fnWritten C (fnAgrees wr how bad cx M.fns) files p = true)
    {f g ps b ts r vs v} (hf : P.lookup f = some (ps, b)) (hs : C.sig f = some (ts, r)) (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, r)) (hv : Ev P (ps.zip vs) b v) :
    ∀ us, AreHeld C.D (holds W) ts vs us → ∃ u, IsHeld C.D (holds W) r v u ∧ Gives (Dyn.call · M g us) u := by
  intro us ⟨ws, hr, hs'⟩
  obtain ⟨JP, hJ⟩ := Option.isSome_iff_exists.1 hJ
  obtain ⟨host, hosted, ok⟩ := hosts (S := holds W) (fun a b d => same_unique hW hD a b d) hh
  letI J1 : JHost := ⟨J0.ty, host⟩
  have hosted' : ∀ fs, HostOk (W.names fs) M := fun fs k τ ws w vs e s =>
    let ⟨v, a, b⟩ := hosted k τ ws w vs e (SameL.at (W := W.names fs) W.fns s); ⟨v, a, Same.at fs b⟩
  haveI := @lok J1
  obtain ⟨w, u, a, b, d⟩ := core_to (M := M) hT ok hJ (file_of hB hC hJ hS hF hb hO H) (fun fs K h => (L fs K h (hosted' fs)).1) (fun fs K h => (L fs K h (hosted' fs)).2) hM hf hs
    (RepL.types (J := J0) (J' := J1) rfl hr) hg hsig hs' hv
  exact ⟨u, ⟨w, Rep.types (J := J1) (J' := J0) rfl a, b⟩, d⟩

/-! ## What the host calls

An exported function that takes or gives lists is written twice more: as the host's twin, which Lean has too
(Leanto/Frontend/HostTwin.lean), and under its own name as checks and a call of the twin. -/

def areIds : List String → List X → Bool
  | [], [] => true
  | x :: xs, .id y :: es => Names.same y x && areIds xs es
  | _, _ => false
/-- `f` gives `t(…)` of what it was given, of the types `ts`, after checks of it. -/
def isWrapper (bad : X → Ty → S → Bool) (taken : List String) (fns : List Fun) (f t : String) (ts : List Ty) : Bool :=
  match findN fns f, findN fns t with
  | some g, some gt => g.params.length == gt.params.length && decide (g.params.map (·.1)).Nodup && (g.params.map (·.1)).all (fun p => !Names.has taken p) && match g.body.reverse with
    | .ret (.call (.id t') es) :: cs => Names.same t' t && areIds (g.params.map (·.1)) es && cs.reverse.all (isCheck bad (paramsOf g ts))
    | _ => false
  | _, _ => false
/-- Each of the wrappers `l` is one: its name, its twin's, and the types of its arguments. -/
def areWrappers (bad : X → Ty → S → Bool) (taken : List String) (fns : List Fun) : List (String × String × List Ty) → Bool
  | [] => true
  | (f, t, ts) :: l => isWrapper bad taken fns f t ts && areWrappers bad taken fns l
omit [Verification.Lang] [Hold] [Dy] in
theorem areWrappers.head {bad taken fns f t ts l} (h : areWrappers bad taken fns ((f, t, ts) :: l) = true) : isWrapper bad taken fns f t ts = true := (Bool.and_eq_true _ _ ▸ h : _ ∧ _).1
omit [Verification.Lang] [Hold] [Dy] in
theorem areWrappers.tail {bad taken fns x l} (h : areWrappers bad taken fns (x :: l) = true) : areWrappers bad taken fns l = true := by
  obtain ⟨f, t, ts⟩ := x; exact (Bool.and_eq_true _ _ ▸ h : _ ∧ _).2
omit [Verification.Lang] [Hold] [Dy] in
theorem ids_are : ∀ {ps : List String} {es}, areIds ps es = true → es = ps.map X.id
  | [], [], _ => rfl
  | x :: ps, .id y :: es, h => by
    simp only [areIds, Bool.and_eq_true] at h
    rw [same_names h.1, ids_are h.2]; rfl
omit [Verification.Lang] [Dy] in
theorem sameL_held {W : Dyn.W} : ∀ {ts ws vs}, SameL W ts ws vs → ∀ v ∈ vs, held v = some v
  | [], _, _, .nil => nofun
  | _ :: _, _, _, .cons a b => fun v hv => by rcases List.mem_cons.1 hv with rfl | hv'; exact same_held a; exact sameL_held b v hv'
/-- What the twin `t` gives, `f` gives. -/
theorem wrapped_of [J0 : JHost] {D : Types} {W : Dyn.W} {M : Module} {bad} {taken : List String} {Ok : Dyn.Env → Prop} (hb : BadOk W M bad Ok) (hO : ∀ σ, Clear (· ∈ taken) σ → Ok σ)
    (hF : ∀ f ∈ M.fns, f.name ∈ taken) (nf : ∀ {ps : List String} {vs σ}, EvalsL M σ (ps.map X.id) vs → withFn (ps.map X.id) = none) {ts r vs v f t} (hw : isWrapper bad taken M.fns f t ts = true)
    (H : ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Dyn.call · M t us) u) :
    ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Dyn.call · M f us) u := by
  intro us hu
  obtain ⟨u, hv, hc⟩ := H us hu
  obtain ⟨ws, _, hs⟩ := hu
  refine ⟨u, hv, ?_⟩
  unfold isWrapper at hw; simp only [findN_eq] at hw; split at hw
  case h_2 => cases hw
  rename_i g gt hf ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true, Names.has_eq, List.contains_eq_mem, decide_eq_false_iff_not, beq_iff_eq] at hw
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hw
  split at h3
  case h_2 => cases h3
  rename_i t' es cs hbody
  simp only [Bool.and_eq_true] at h3
  obtain ⟨⟨h3, h4⟩, h5⟩ := h3
  have e := same_names h3; subst e
  have e := ids_are h4; subst e
  have hbody : g.body = cs.reverse ++ [.ret (.call (.id t') ((g.params.map (·.1)).map X.id))] := by rw [← List.reverse_reverse g.body, hbody, List.reverse_cons]
  have hs : SameL W ts ws us := hs
  -- the twin takes as many
  have hl : (g.params.map (·.1)).length = us.length := by
    obtain ⟨n, hc⟩ := hc
    have hc := hc (n + 1) (by omega)
    simp only [Dyn.call, ht] at hc
    split at hc
    · cases hc
    · rename_i e; simp only [Decidable.not_not] at e; rw [List.length_map, h0, e]
  have clear : ∀ vs : List Val, Clear (· ∈ taken) ((g.params.map (·.1)).zip vs) := fun vs y hy => look_none fun hm => by
    obtain ⟨⟨_, v⟩, hm', rfl⟩ := List.mem_map.1 hm
    exact h2 _ (List.of_mem_zip hm').1 hy
  have held : ∀ p v, (p, v) ∈ (g.params.map (·.1)).zip us → Dyn.held v = some v := fun p v hm => by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
    obtain ⟨_, h7⟩ := List.getElem?_zip_eq_some.1 hk
    exact sameL_held hs v (List.mem_of_getElem? h7)
  have ev : EvalsL M ((g.params.map (·.1)).zip us) ((g.params.map (·.1)).map X.id) us := ids_give hl fun p v hm => ⟨at_zip h1 hm, held p v hm⟩
  have nt : ((g.params.map (·.1)).zip us).lookup t' = none := clear us _ (by
    have := hF _ (List.mem_of_find?_eq_some ht); rwa [show gt.name = t' by simpa using List.find?_some ht] at this)
  have a : Gives (stmts · M ((g.params.map (·.1)).zip us) g.body) (.ret u) := by
    rw [hbody]
    refine ss_append (passes hb h1 (fun vs => hO _ (clear vs)) h5 hs) (ss_leave (st_ret (ev_call (nf ev) ev ?_)) nofun)
    obtain ⟨n, hc⟩ := hc
    exact ⟨n, fun i hi => by have := hc i hi; dsimp only at this ⊢; rw [callId, nt, ht]; exact this⟩
  obtain ⟨m, hm⟩ := a
  refine ⟨m + 1, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hm := hm i (by omega); dsimp only at hm ⊢
  rw [Dyn.call, hf]; dsimp only
  rw [ite_eq_right (by simpa using hl), hm]
end Leanto.Backend.Dyn.Tree
