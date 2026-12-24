import Leanto.Backend.Go.GoFile
import Leanto.Backend.Go.GoChecksProof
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
    (hJ : (ToJS.toJS C P).isSome = true) (hW : W.ok = true) (hB : ∀ u ∈ files, ∀ f, varsOk u.no (cx u f).vars = true → Base (W.names u.fns) (cx u f)) (hC : ∀ u f, (cx u f).sigs = W.sigs)
    (hM : W.fns ∈ files.map (·.fns)) (hN : (builtins ++ fns.map Fun.name).Nodup) (H : ∀ p ∈ P, fnWritten C (fnAgrees cx fns) files p = true)
    {f g ps b ts r vs v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, r)) (hv : Ev P (ps.zip vs) b v) :
    ∀ us, AreHeld C.D (holds W) ts vs us → ∃ u, IsHeld C.D (holds W) r v u ∧ Gives (Model.call · ⟨fns, h⟩ g us) u := by
  intro us ⟨ws, hr, hs⟩
  obtain ⟨JP, hJ⟩ := Option.isSome_iff_exists.1 hJ
  obtain ⟨host, hosted, ok⟩ := hosts (S := holds W) (fun a b d => Same.unique hW a b d) hh
  letI J1 : JHost := ⟨J0.ty, host⟩
  obtain ⟨w, u, a, b, d⟩ := core_to_go (M := ⟨fns, h⟩) hT ok hJ (file_of hB hC hJ hN H) hosted hM hf hS (RepL.types (J := J0) (J' := J1) rfl hr) hg hsig hs hv
  exact ⟨u, ⟨w, Rep.types (J := J1) (J' := J0) rfl a, b⟩, d⟩

/-! ## What the host calls

An exported function that takes or gives lists is written twice more: as the host's twin, which Lean has too
(Leanto/Frontend/HostTwin.lean), and under its own name as checks of its arguments and a call of the twin. One with other arguments to
check is written once more, as those checks and a call of the function. -/

def areIds : List String → List X → Bool
  | [], [] => true
  | x :: xs, .id y :: es => Names.same y x && areIds xs es
  | _, _ => false
/-- `if !isT(x) { panic(…) }`, for one of `ps`. -/
def isCheck (T : Checkers) (ps : List (String × Ty)) : S → Bool
  | .ifS (.un "!" q) [.run _] [] => ps.any fun (p, t) => match ask T t (.id p) with | some q' => sameX q q' | none => false
  | _ => false
/-- `f` gives `t(…)` of what it was given, of the types `ts`, after checks of it. -/
def isWrapper (T : Checkers) (fns : List Fun) (f t : String) (ts : List Ty) : Bool :=
  match findN fns f, findN fns t with
  | some g, some gt =>
    let ps := g.params.map (·.1)
    g.params.length == gt.params.length && decide ps.Nodup && !Names.has ps t && ps.all (fun p => !Names.has (builtins ++ T.map (·.2)) p) && match g.body.reverse with
      | .ret (.call (.id t') es) :: cs => Names.same t' t && areIds ps es && cs.reverse.all (isCheck T (ps.zip ts))
      | _ => false
  | _, _ => false
/-- Each function of `T` is one of the file's, and asks for its type. -/
def checkersOK (W : Tree.W) (T : Checkers) (fns : List Fun) : Bool := T.all fun p => match findN fns p.2, checkBody W T p.1 with
  | some g, some b => (match g.params with | [(x, _)] => Names.same x "v" | _ => false) && oneSs g.body b && !Names.same p.2 "v" && !Names.same p.2 "i"
  | _, _ => false
def eachWrapper (T : Checkers) (fns : List Fun) : List (String × String × List Ty) → Bool
  | [] => true
  | (f, t, ts) :: l => isWrapper T fns f t ts && eachWrapper T fns l
/-- Each of the wrappers `l` is one: its name, that of what it calls, and the types of its arguments. -/
def areWrappers (W : Tree.W) (T : Checkers) (fns : List Fun) (l : List (String × String × List Ty)) : Bool := checkersOK W T fns && eachWrapper T fns l
theorem areWrappers.head {W T fns f t ts l} (h : areWrappers W T fns ((f, t, ts) :: l) = true) : checkersOK W T fns = true ∧ isWrapper T fns f t ts = true := by
  simp only [areWrappers, eachWrapper, Bool.and_eq_true] at h; exact ⟨h.1, h.2.1⟩
theorem areWrappers.tail {W T fns x l} (h : areWrappers W T fns (x :: l) = true) : areWrappers W T fns l = true := by
  obtain ⟨f, t, ts⟩ := x; simp only [areWrappers, eachWrapper, Bool.and_eq_true] at h ⊢; exact ⟨h.1, h.2.2⟩

theorem checked_of {W : Tree.W} {T : Checkers} {fns : List Fun} {h} (hW : W.ok = true) (hN : (builtins ++ fns.map Fun.name).Nodup) (hT : checkersOK W T fns = true) : Checked W T ⟨fns, h⟩ := by
  refine ⟨hW, absent hN, fun p hp => ?_⟩
  have := List.all_eq_true.1 hT p hp
  split at this
  case h_2 => cases this
  rename_i g b hg hb
  simp only [findN_eq] at hg
  simp only [Bool.and_eq_true, Bool.not_eq_true', Names.same_eq, beq_eq_false_iff_ne] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨g, b, hg, ?_, hb, oneSs_eq h2, h3, h4⟩
  split at h1
  · rename_i e; rw [e, List.map_cons, eq_of_beq h1]; rfl
  · cases h1
theorem checks_pass {W : Tree.W} {T : Checkers} {M : Module} {σ : Model.Env} (H : Checked W T M) (hσ : Apart T σ) {ps : List (String × Ty)} (hp : ∀ p ∈ ps, ∃ w v, σ.lookup p.1 = some v ∧ Same W p.2 w v) {rest r} :
    ∀ {cs : List S}, cs.all (isCheck T ps) = true → Gives (stmts · M σ rest) r → Gives (stmts · M σ (cs ++ rest)) r
  | [], _, h => h
  | c :: cs, hc, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    unfold isCheck at h1
    split at h1
    case h_2 => cases h1
    obtain ⟨⟨p, t⟩, hm, h1⟩ := List.any_eq_true.1 h1
    dsimp only at h1
    split at h1
    case h_2 => cases h1
    rename_i q' hq
    have e := sameX_eq h1; subst e
    obtain ⟨w, v, hl, hs⟩ := hp _ hm
    exact ss_next (run_ifF (fun _ _ _ h => by cases h) (ev_not (b := true) (H.passes hs hq hσ (ev_var hl hs.held)))) (checks_pass H hσ hp h2 h)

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
/-- What `t` gives, `f` gives. -/
theorem wrapped_ok [J0 : JHost] {D : Types} {W : Tree.W} {T : Checkers} {fns : List Fun} {h : Nat → List Val → Option Val} (hW : W.ok = true) (hN : (builtins ++ fns.map Fun.name).Nodup) {ts r vs v f t}
    (hw : checkersOK W T fns = true ∧ isWrapper T fns f t ts = true)
    (H : ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Model.call · ⟨fns, h⟩ t us) u) :
    ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Model.call · ⟨fns, h⟩ f us) u := by
  intro us hu
  obtain ⟨u, hv, hc⟩ := H us hu
  obtain ⟨ws, _, hs⟩ := hu
  refine ⟨u, hv, ?_⟩
  obtain ⟨hT, hw⟩ := hw
  have CK := checked_of (h := h) hW hN hT
  unfold isWrapper at hw; simp only [findN_eq] at hw; split at hw
  case h_2 => cases hw
  rename_i g gt hf ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Names.has_eq, List.contains_eq_mem, decide_eq_false_iff_not, beq_iff_eq, List.all_eq_true (p := fun p => !decide (p ∈ builtins ++ T.map (·.2)))] at hw
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h4⟩, h3⟩ := hw
  split at h3
  case h_2 => cases h3
  rename_i t' es cs hbody
  simp only [Bool.and_eq_true] at h3
  obtain ⟨⟨h3, h5⟩, h6⟩ := h3
  have e := same_names h3; subst e
  have hbody : g.body = cs.reverse ++ [.ret (.call (.id t') es)] := by rw [← List.reverse_reverse g.body, hbody, List.reverse_cons]
  obtain ⟨_, _, sw⟩ := hv
  have hs : SameL W ts ws us := hs
  have held := SameL.held hs
  -- the other takes as many
  have hl : (g.params.map (·.1)).length = us.length := by
    obtain ⟨n, hc⟩ := hc
    have hc := hc (n + 1) (by omega)
    simp only [Model.call, ht] at hc
    split at hc
    · cases hc
    · rename_i e; simp only [Decidable.not_not] at e; rw [List.length_map, h0, e]
  have hz : ((g.params.map (·.1)).zip us).map (·.1) = g.params.map (·.1) := zip_names hl
  have look : ∀ p ∈ (g.params.map (·.1)).zip us, ((g.params.map (·.1)).zip us).reverse.lookup p.1 = some p.2 := fun p hp =>
    lookup_of_mem (by rw [List.map_reverse, hz]; exact (List.reverse_perm _).nodup_iff.2 h1) (List.mem_reverse.2 hp)
  obtain ⟨m, hm⟩ := ids_ev (M := ⟨fns, h⟩) h5 hl look held
  have hm : EvalsL ⟨fns, h⟩ ((g.params.map (·.1)).zip us).reverse es us := once_gives (n := m) (fun n => (up (M := ⟨fns, h⟩) n).evs _ _) hm
  have nt : ∀ {y}, y ∉ g.params.map (·.1) → ((g.params.map (·.1)).zip us).reverse.lookup y = none := fun hy =>
    look_none (by rw [List.map_reverse, List.mem_reverse, hz]; exact hy)
  have ap : Apart T ((g.params.map (·.1)).zip us).reverse :=
    ⟨fun b hb => nt fun hy => by have := h4 b hy; exact this (List.mem_append_left _ hb),
      fun p hp => nt fun hy => by have := h4 _ hy; exact this (List.mem_append_right _ (List.mem_map_of_mem hp))⟩
  have hs' : (fns.find? (·.name == t')).isSome = true := by rw [ht]; rfl
  have ev : Evals ⟨fns, h⟩ ((g.params.map (·.1)).zip us).reverse (.call (.id t') es) u := ev_call hm.dots hm (hc.imp fun n hc k hk => by
    have := hc k hk; dsimp only at this ⊢; simp only [callId, nt h2, hs', ite_true, held, Option.bind_some, this])
  have go : Gives (stmts · ⟨fns, h⟩ ((g.params.map (·.1)).zip us).reverse g.body) (.ret u) := by
    rw [hbody]
    refine checks_pass CK ap (ps := (g.params.map (·.1)).zip ts) (fun p hp => ?_) h6 (gives_one (run_ret ev (Same.held sw)))
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hp
    obtain ⟨hk1, hk2⟩ := List.getElem?_zip_eq_some.1 hk
    obtain ⟨w, x, _, hx, s⟩ := sameL_get hs hk2
    exact ⟨w, x, look (p.1, x) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hk1, hx⟩)), s⟩
  obtain ⟨m, hm⟩ := go
  refine ⟨m + 1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hm := hm k (by omega); dsimp only at hm ⊢
  simp only [Model.call, hf]
  rw [ite_eq_right (by simpa using hl), hm]
end Leanto.Backend.Go.Tree
