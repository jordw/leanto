import Leanto.Backend.Go.GoFile
import Leanto.Backend.Host
/-!
# What a call of a function in a file gives

`text_ok`: what the Lean function gives, where the host's functions are what the theorem takes them for (Host.lean).
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Check.Read Model
attribute [local instance] goLang

mutual
/-- No function, and none inside. -/
def isData : Val → Bool
  | .fn _ => false
  | .data _ fs => isDataF fs
  | .arr vs => isDataL vs
  | .ptr v => isData v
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
/-- What Go holds says what the proved tree holds. -/
theorem Same.unique {W : Tree.W} (hW : W.ok = true) {t w w' u} (h : Same W t w u) (h' : Same W t w' u) (hu : isData u = true) : w = w' := by
  refine Same.rec (motive_1 := fun t w u _ => ∀ w', Same W t w' u → isData u = true → w = w') (motive_2 := fun ts ws us _ => ∀ ws', SameL W ts ws' us → isDataL us = true → ws = ws')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h w' h' hu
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
    generalize hv : Val.chars [] = v at h'
    cases h' <;> cases hv
    rfl
  · intro t d n k j a cs hd hk hc hc' h1 ih w' h' hu
    generalize hv : Val.chars (_ :: _) = v at h'
    cases h' <;> cases hv
    rename (Same W t _ _) => h1'
    rw [ih _ h1' rfl]
  · intro t d hd hk w' h' hu
    generalize hv : Val.nil = v at h'
    cases h' <;> cases hv <;> rfl
  · intro t d n k a h x j v hd hk hc h1 h2 ih1 ih2 w' h' hu
    generalize hv : Model.cons x v = u at h'
    cases h' <;> first | cases hv; done | skip
    all_goals same_type hd
    case refine_12.cons.refl =>
      rename (d.ctors = _) => hc'; rw [hc] at hc'; cases hc'
      rename (Same W a _ _) => h1'; rename (Same W t _ _) => h2'
      simp only [Model.cons, Val.ptr.injEq, Val.data.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hv
      obtain ⟨rfl, rfl⟩ := hv
      simp only [Model.cons, isData, isDataF, Bool.and_eq_true] at hu
      rw [ih1 _ h1' hu.1, ih2 _ h2' hu.2.1]
    all_goals (simp_all; done)
  · intro t d hd hk w' h' hu
    generalize hv : Val.nil = v at h'
    cases h' <;> cases hv <;> rfl
  · intro t d n k f a j v hd hk hc h1 ih w' h' hu
    generalize hv : Val.ptr v = u at h'
    cases h' <;> first | cases hv; done | skip
    all_goals same_type hd
    case refine_14.some.refl =>
      rename (d.ctors = _) => hc'; rw [hc] at hc'; cases hc'
      cases hv
      rename (Same W a _ _) => h1'
      rw [ih _ h1' (by simpa only [isData] using hu)]
    all_goals (simp_all; done)
  · intro t d hd hk w' h' hu
    generalize hv : Val.nil = v at h'
    cases h' <;> cases hv <;> rfl
  · intro t d n k fs js vs hd hk hc h1 ih w' h' hu
    generalize hv : Val.ptr (.data d.base ((fs.map (W.field ·.1)).zip vs)) = v at h'
    cases h' <;> first | cases hv; done | skip
    all_goals same_type hd
    case refine_16.node.refl =>
      rename (d.ctors = _) => hc'; rw [hc] at hc'; cases hc'
      rename (SameL W _ _ _) => h1'
      have e := same_vals (by simp) h1 h1' (Val.data.inj (Val.ptr.inj hv)).2; subst e
      rw [isData, isData, isDataF_zip (by simpa using (SameL.length h1).1.trans (SameL.length h1).2)] at hu
      rw [ih _ h1' hu]
    all_goals (simp_all; done)
  · intro t d k fs js vs hd hp hs hc h1 ih w' h' hu
    generalize hv : Val.data "rt.Pair" (["A", "B"].zip vs) = v at h'
    cases h' <;> first | cases hv; done | skip
    all_goals same_type hd
    case refine_17.pair.refl =>
      rename (d.ctors = _) => hc'; rw [hc] at hc'; cases hc'
      obtain ⟨_, a, b, e⟩ := (W.fine hW hd).pair hp hs; rw [hc] at e; cases e
      rename (SameL W _ _ _) => h1'
      have e := same_vals (fs := ["A", "B"]) (by simp) h1 h1' (Val.data.inj hv).2; subst e
      rw [isData, isDataF_zip (by simpa using (SameL.length h1).1.trans (SameL.length h1).2)] at hu
      rw [ih _ h1' hu]
    all_goals (simp_all [plain]; done)
  · intro t d s hd hp hs hm w' h' hu
    have hm := And.intro hm trivial
    generalize hv : Val.data (W.ctor d s) [] = v at h'
    cases h' <;> first | cases hv; done | skip
    all_goals same_type hd
    case refine_18.enum.refl =>
      rename (_ ∈ _) => hm'
      rw [ctor_inj hW hd hm.1 hm' (Val.data.inj hv).1]
    all_goals (simp_all [plain]; done)
  · intro t d k fs js vs hd hp hs hc h1 ih w' h' hu
    generalize hv : Val.data d.base ((fs.map (W.field ·.1)).zip vs) = v at h'
    cases h' <;> first | cases hv; done | skip
    all_goals same_type hd
    case refine_19.struct.refl =>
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
    case refine_20.union.refl =>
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

/-- How Go holds values, where names are as `W` says. -/
def holds (W : Tree.W) : Holds Val := ⟨Same W, SameL W, isData⟩

/-- A call in a file of the core program's functions, with host functions that are as `HostFns` says: `core_to_go`, where nothing
is left of the proved tree. -/
theorem text_ok [J0 : JHost] [O : Oracle] {C : ToJS.Cfg} {P : Prog} {cx : Unit' → String → Cx} {files} {W : Tree.W} {fns : List Fun} {h : Nat → List Val → Option Val} (hT : C.TypesOK) (hh : HostFns C.D (holds W) h)
    (hJ : (ToJS.toJS C P).isSome = true) (hW : W.ok = true) (hB : ∀ u f, varsOk (cx u f).w.reserved (cx u f).vars = true → Base (W.names u.fns) (cx u f)) (hC : ∀ u f, (cx u f).sigs = W.sigs)
    (hM : W.fns ∈ files.map (·.fns)) (hN : (builtins.all fun b => (findN fns b).isNone) = true) (H : ∀ p ∈ P, fnWritten C (fnAgrees cx fns) files p = true)
    {f g ps b ts r vs v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, r)) (hv : Ev P (ps.zip vs) b v) :
    ∀ us, AreHeld C.D (holds W) ts vs us → ∃ u, IsHeld C.D (holds W) r v u ∧ Gives (Model.call · ⟨fns, h⟩ g us) u := by
  intro us ⟨ws, hr, hs⟩
  obtain ⟨JP, hJ⟩ := Option.isSome_iff_exists.1 hJ
  obtain ⟨host, hosted, ok⟩ := hosts (S := holds W) (fun a b d => Same.unique hW a b d) hh
  letI J1 : JHost := ⟨J0.ty, host⟩
  have hN : ∀ b ∈ builtins, fns.find? (·.name == b) = none := fun b hb => by
    have := List.all_eq_true.1 hN b hb; rwa [findN_eq, Option.isNone_iff_eq_none] at this
  obtain ⟨w, u, a, b, d⟩ := core_to_go (M := ⟨fns, h⟩) hT ok hJ (file_of hB hC hJ hN H) hosted hM hf hS (RepL.types (J := J0) (J' := J1) rfl hr) hg hsig hs hv
  exact ⟨u, ⟨w, Rep.types (J := J1) (J' := J0) rfl a, b⟩, d⟩

/-! ## What the host calls

An exported function that takes or gives lists is written twice more: as the host's twin, which Lean has too
(Leanto/Frontend/HostTwin.lean), and under its own name as a call of the twin. -/

def areIds : List String → List X → Bool
  | [], [] => true
  | x :: xs, .id y :: es => Names.same y x && areIds xs es
  | _, _ => false
/-- `f` gives `t(…)` of what it was given. -/
def isWrapper (fns : List Fun) (f t : String) : Bool :=
  match findN fns f, findN fns t with
  | some g, some gt => g.params.length == gt.params.length && decide (g.params.map (·.1)).Nodup && !Names.has (g.params.map (·.1)) t && match g.body with
    | [.ret (.call (.id t') es)] => Names.same t' t && areIds (g.params.map (·.1)) es
    | _ => false
  | _, _ => false
/-- Each of the wrappers `l` is one: its name, and its twin's. -/
def areWrappers (fns : List Fun) : List (String × String) → Bool
  | [] => true
  | (f, t) :: l => isWrapper fns f t && areWrappers fns l
theorem areWrappers.head {fns f t l} (h : areWrappers fns ((f, t) :: l) = true) : isWrapper fns f t = true := (Bool.and_eq_true _ _ ▸ h : _ ∧ _).1
theorem areWrappers.tail {fns x l} (h : areWrappers fns (x :: l) = true) : areWrappers fns l = true := by
  obtain ⟨f, t⟩ := x; exact (Bool.and_eq_true _ _ ▸ h : _ ∧ _).2

theorem ids_ev {M : Module} {σ : Model.Env} : ∀ {ps : List String} {es vs}, areIds ps es = true → ps.length = vs.length → (∀ p ∈ ps.zip vs, σ.lookup p.1 = some p.2) → (vs.mapM Model.held = some vs) →
    ∃ n, evals n M σ es = some vs
  | [], [], [], _, _, _, _ => ⟨1, rfl⟩
  | x :: ps, .id y :: es, v :: vs, h, hl, hp, hv => by
    simp only [areIds, Bool.and_eq_true] at h
    have e := same_names h.1; subst e
    rw [List.mapM_cons] at hv
    obtain ⟨v', h1, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨vs', h2, hv⟩ := Option.bind_eq_some_iff.1 hv
    cases hv
    obtain ⟨n, hn⟩ := ids_ev (M := M) h.2 (Nat.succ.inj hl) (fun p hq => hp p (.tail _ hq)) h2
    refine ⟨n + 2, ?_⟩
    have a : eval (n + 1) M σ (.id y) = some v := by simp only [eval, hp (y, v) (.head _), h1]
    have b : evals (n + 1) M σ es = some vs := (up n).evs _ _ _ hn
    rw [evals]; simp only [a, b, Option.bind_some, Option.map_some]
theorem ids_plain : ∀ {ps : List String} {es}, areIds ps es = true → es.any isDots = false
  | [], [], _ => rfl
  | _ :: _, .id _ :: es, h => by simp only [areIds, Bool.and_eq_true] at h; simp only [List.any_cons, isDots, ids_plain h.2, Bool.or_self]
/-- What the twin `t` gives, `f` gives. -/
theorem wrapped_ok [J0 : JHost] {D : Types} {W : Tree.W} {fns : List Fun} {h : Nat → List Val → Option Val} {ts r vs v f t} (hw : isWrapper fns f t = true)
    (H : ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Model.call · ⟨fns, h⟩ t us) u) :
    ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Model.call · ⟨fns, h⟩ f us) u := by
  intro us hu
  obtain ⟨u, hv, hc⟩ := H us hu
  obtain ⟨ws, _, hs⟩ := hu
  refine ⟨u, hv, ?_⟩
  unfold isWrapper at hw; simp only [findN_eq] at hw; split at hw
  case h_2 => cases hw
  rename_i g gt hf ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Names.has_eq, List.contains_eq_mem, decide_eq_false_iff_not, beq_iff_eq] at hw
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hw
  split at h3
  case h_2 => cases h3
  rename_i t' es hb
  simp only [Bool.and_eq_true] at h3
  have e := same_names h3.1; subst e
  obtain ⟨_, _, sw⟩ := hv
  have held := SameL.held (show SameL W ts ws us from hs)
  obtain ⟨n, hc⟩ := hc
  -- the twin takes as many
  have hl : (g.params.map (·.1)).length = us.length := by
    have hc := hc (n + 1) (by omega)
    simp only [Model.call, ht] at hc
    split at hc
    · cases hc
    · rename_i e; simp only [Decidable.not_not] at e; rw [List.length_map, h0, e]
  have hz : ((g.params.map (·.1)).zip us).map (·.1) = g.params.map (·.1) := zip_names hl
  obtain ⟨m, hm⟩ := ids_ev (M := ⟨fns, h⟩) (σ := ((g.params.map (·.1)).zip us).reverse) h3.2 hl
    (fun p hp => lookup_of_mem (by rw [List.map_reverse, hz]; exact (List.reverse_perm _).nodup_iff.2 h1) (List.mem_reverse.2 hp)) held
  have nt : ((g.params.map (·.1)).zip us).reverse.lookup t' = none :=
    look_none (by rw [List.map_reverse, List.mem_reverse, hz]; exact h2)
  have hm := (once_gives (n := m) (fun n => (up (M := ⟨fns, h⟩) n).evs _ _) hm)
  obtain ⟨m, hm⟩ := hm
  have a := hm (max m n) (by omega); have b := hc (max m n) (by omega)
  dsimp only at a b
  have hs' : (fns.find? (·.name == t')).isSome = true := by rw [ht]; rfl
  have ev : eval (max m n + 1) ⟨fns, h⟩ ((g.params.map (·.1)).zip us).reverse (.call (.id t') es) = some u := by
    rw [eval_call (ids_plain h3.2), a, Option.bind_some, callId.eq_def]
    simp only [nt, hs', ite_true, held, Option.bind_some, b]
  refine once_gives (n := max m n + 4) (fun n => (up n).cl _ _) ?_
  simp only [Model.call, hf]
  rw [ite_eq_right (by simpa using hl), hb]
  simp only [stmts, stmt, ev, Option.bind_some, Same.held sw, Option.map_some]
end Leanto.Backend.Go.Tree
