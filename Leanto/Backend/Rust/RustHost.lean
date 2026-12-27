import Leanto.Backend.Rust.RustFile
import Leanto.Backend.Host
/-!
# What a call of a function in a file gives

`text_ok`: what the Lean function gives, where the host's functions are what the theorem takes them for (Host.lean).
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Model
attribute [local instance] rustLang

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
/-- How Rust holds values, where names are as `W` says. -/
def holds (W : Tree.W) : Holds Val := ⟨Same W, SameL W, isData⟩

/-- A call in a file of the core program's functions, with host functions that are as `HostFns` says: `core_to_rs`, where nothing
is left of the proved tree. -/
theorem text_ok [J0 : JHost] [O : Oracle] {C : ToJS.Cfg} {P : Prog} {cx : Unit' → Cx} {files} {W : Tree.W} {fns : List Read.Fn} {h : Nat → List Val → Option Val} (hT : C.TypesOK) (hh : HostFns C.D (holds W) h)
    (hJ : (ToJS.toJS C P).isSome = true) (hW : W.ok = true) (hB : ∀ u, Base (W.names u.fns) (cx u)) (hM : W.fns ∈ files.map (·.fns)) (hN : (["Some"] ++ fns.map Read.Fn.name).Nodup)
    (H : ∀ p ∈ P, fnWritten C (fnAgrees cx fns) files p = true)
    {f g ps b ts r vs v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, r)) (hv : Ev P (ps.zip vs) b v) :
    ∀ us, AreHeld C.D (holds W) ts vs us → ∃ u, IsHeld C.D (holds W) r v u ∧ Gives (Model.call · ⟨fns, h⟩ g us) u := by
  intro us ⟨ws, hr, hs⟩
  obtain ⟨JP, hJ⟩ := Option.isSome_iff_exists.1 hJ
  obtain ⟨host, hosted, ok⟩ := hosts (S := holds W) (fun a b _ => Same.unique hW a b) hh
  letI J1 : JHost := ⟨J0.ty, host⟩
  obtain ⟨w, u, a, b, d⟩ := core_to_rs (M := ⟨fns, h⟩) hT ok hJ (file_of hB hJ hN H) hosted hM hf hS (RepL.types (J := J0) (J' := J1) rfl hr) hg hsig hs hv
  exact ⟨u, ⟨w, Rep.types (J := J1) (J' := J0) rfl a, b⟩, d⟩

/-! ## What the host calls

An exported function that takes or gives lists is written twice more: as the host's twin, which Lean has too
(Leanto/Frontend/HostTwin.lean), and under its own name as a call of the twin, where vectors become arrays. -/

open Read (RE)
/-- The variable that is passed on, and whether it has to be an array. -/
def passed : RE → Option (String × Bool)
  | .path [x] => some (x, false)
  | .un "&" e => passed e
  | .method e "to_owned" [] | .method e "clone" [] => passed e
  | .method e "to_vec" [] | .call (.path ["rt", "Array", "from"]) [e] => (passed e).map fun (x, _) => (x, true)
  | _ => none
def isArr : Ty → Bool | .arr _ => true | _ => false
def passedAll : List String → List Ty → List RE → Bool
  | [], [], [] => true
  | x :: xs, t :: ts, e :: es => (match passed e with | some (y, a) => Names.same y x && (!a || isArr t) | none => false) && passedAll xs ts es
  | _, _, _ => false
/-- `f` takes arguments of the types `ts` and gives `t(…)` of them, which is of type `r`. -/
def isWrapper (fns : List Read.Fn) (ts : List Ty) (r : Ty) (f t : String) : Bool :=
  match findN fns f, findN fns t with
  | some g, some _ => !g.loop && decide g.params.Nodup && !g.params.contains t && match g.body with
    | .mk [] (some (.call (.path ["rt", "into_vec"]) [.call (.path [t']) es])) => isArr r && Names.same t' t && passedAll g.params ts es
    | .mk [] (some (.call (.path [t']) es)) => Names.same t' t && passedAll g.params ts es
    | _ => false
  | _, _ => false
/-- Each of the wrappers `l` is one: its name, its twin's, and their types. -/
def areWrappers (fns : List Read.Fn) : List (String × String × List Ty × Ty) → Bool
  | [] => true
  | (f, t, ts, r) :: l => isWrapper fns ts r f t && areWrappers fns l
theorem areWrappers.head {fns f t ts r l} (h : areWrappers fns ((f, t, ts, r) :: l) = true) : isWrapper fns ts r f t = true := (Bool.and_eq_true _ _ ▸ h : _ ∧ _).1
theorem areWrappers.tail {fns x l} (h : areWrappers fns (x :: l) = true) : areWrappers fns l = true := by
  obtain ⟨f, t, ts, r⟩ := x; exact (Bool.and_eq_true _ _ ▸ h : _ ∧ _).2

section
variable [J0 : JHost] {W : Tree.W} {M : Module} {σ : Model.Env}
omit [JHost] in
theorem passed_ev {e : RE} {x a} (h : passed e = some (x, a)) {v} (hv : σ.lookup x = some v) (ha : a = true → ∃ xs, v = .arr xs) : Evals M σ e v := by
  induction e using passed.induct generalizing x a with
  | case1 y => simp only [passed, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]; exact ev_var hv
  | case2 e ih => simp only [passed] at h; exact ev_un (ih h hv ha) (by simp [unop])
  | case3 e ih => simp only [passed] at h; exact ev_method (ih h hv ha) evl_nil (by simp [method])
  | case4 e ih => simp only [passed] at h; exact ev_method (ih h hv ha) evl_nil (by simp [method])
  | case5 e ih =>
    simp only [passed, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨y, b⟩, h, rfl, rfl⟩ := h
    obtain ⟨xs, rfl⟩ := ha rfl
    exact ev_method (ih h hv fun _ => ⟨xs, rfl⟩) evl_nil (by simp [method])
  | case6 e ih =>
    simp only [passed, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨y, b⟩, h, rfl, rfl⟩ := h
    obtain ⟨xs, rfl⟩ := ha rfl
    exact ev_static (evl_one (ih h hv fun _ => ⟨xs, rfl⟩)) (by simp [static])
  | case7 e => unfold passed at h; split at h <;> first | cases h; done | (exfalso; simp_all; done)
omit [JHost] in
theorem same_isArr {t w v} (h : Same W t w v) (ht : isArr t = true) : ∃ xs, v = .arr xs := by
  cases t <;> cases ht
  cases h <;> first | exact ⟨_, rfl⟩ | (rename (Tree.W.data _ _ = some _) => e; cases e)
omit [JHost] in
theorem passed_all : ∀ {ps : List String} {ts es ws vs}, passedAll ps ts es = true → SameL W ts ws vs → (∀ p ∈ ps.zip vs, σ.lookup p.1 = some p.2) → EvalsL M σ es vs
  | [], [], [], _, _, _, h, _ => by cases h; exact evl_nil
  | x :: ps, t :: ts, e :: es, _, _, hp, h, hl => by
    cases h with | cons h1 h2 =>
    simp only [passedAll, Bool.and_eq_true] at hp
    obtain ⟨hp, hs⟩ := hp
    split at hp
    · rename_i y a hy
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hp
      have e := same_names hp.1; subst e
      refine evl_cons (passed_ev hy (hl _ (.head _)) fun ha => ?_) (passed_all hs h2 fun p hp => hl p (.tail _ hp))
      rcases hp.2 with h | h
      · rw [ha] at h; cases h
      · exact same_isArr h1 h
    · cases hp
  | [], _ :: _, _, _, _, h, _, _ | [], [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, h, _, _ => by simp [passedAll] at h
omit [JHost] in
theorem ev_own_call {g xs vs v} (hn : σ.lookup g = none) (hf : (M.fns.find? (·.name == g)).isSome) (hx : EvalsL M σ xs vs) (hc : Gives (Model.call · M g vs) v) :
    Evals M σ (.call (.path [g]) xs) v := by
  refine ev_step (andL hx (k := fun n (vs, σ') => (Model.call n M g vs).map (Ctl.val · σ')) ?_) fun _ => ?_
  · obtain ⟨n, h⟩ := hc; exact ⟨n, fun i hi => by have := h i hi; dsimp only at this ⊢; rw [this]; rfl⟩
  · rw [eval.eq_def]; simp only [hn, hf, ite_true]
omit [JHost] in
theorem zip_look {ps : List String} {vs : List Val} (hl : ps.length = vs.length) (hn : ps.Nodup) : ∀ p ∈ ps.zip vs, (ps.zip vs).reverse.lookup p.1 = some p.2 := by
  intro p hp
  refine lookup_of_mem ?_ (List.mem_reverse.2 hp)
  rw [List.map_reverse, List.map_fst_zip (Nat.le_of_eq hl)]; exact (List.reverse_perm ps).nodup_iff.2 hn
omit [JHost] in
theorem passedAll_length : ∀ {ps : List String} {ts es}, passedAll ps ts es = true → ps.length = ts.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => by simp only [passedAll, Bool.and_eq_true] at h; simp [passedAll_length h.2]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [passedAll] at h
/-- What the twin `t` gives, `f` gives. -/
theorem wrapped_ok {D : Types} {fns : List Read.Fn} {h : Nat → List Val → Option Val} {ts r vs v f t} (hw : isWrapper fns ts r f t = true)
    (H : ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Model.call · ⟨fns, h⟩ t us) u) :
    ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Model.call · ⟨fns, h⟩ f us) u := by
  intro us hu
  obtain ⟨u, hv, hc⟩ := H us hu
  obtain ⟨ws, _, hs⟩ := hu
  refine ⟨u, hv, ?_⟩
  unfold isWrapper at hw; simp only [findN_eq] at hw; split at hw
  case h_2 => cases hw
  rename_i g gt hf ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.contains_eq_mem, decide_eq_false_iff_not] at hw
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hw
  -- the body, where the arguments are
  suffices hb : ∃ x, g.body = one x ∧ g.params.length = us.length ∧ Evals ⟨fns, h⟩ (g.params.zip us).reverse x u by
    obtain ⟨x, e1, e2, n, e3⟩ := hb
    refine Gives.of (fun n => (step n).call ⟨fns, h⟩ f us) ⟨n + 3, ?_⟩
    simp only [Model.call, hf]
    rw [ite_eq_right (by simp [e2]), ite_eq_right (by simp [h1]), e1, ev_block (e3 n (Nat.le_refl _))]
  have nt : ∀ {vs : List Val}, g.params.length = vs.length → (g.params.zip vs).reverse.lookup t = none := fun hl =>
    look_none (by rw [List.map_reverse, List.mem_reverse, List.map_fst_zip (Nat.le_of_eq hl)]; exact h3)
  have call : ∀ {es}, passedAll g.params ts es = true → g.params.length = us.length ∧ Evals ⟨fns, h⟩ (g.params.zip us).reverse (.call (.path [t]) es) u := fun hp => by
    have hl := (passedAll_length hp).trans ((SameL.length hs).1.trans (SameL.length hs).2)
    exact ⟨hl, ev_own_call (nt hl) (by show (fns.find? _).isSome; rw [ht]; rfl) (passed_all hp hs (zip_look hl h2)) hc⟩
  split at h4
  · rename_i t' es hb
    simp only [Bool.and_eq_true] at h4
    have e := same_names h4.1.2; subst e
    obtain ⟨hl, hx⟩ := call h4.2
    obtain ⟨w, _, sw⟩ := hv
    obtain ⟨xs, rfl⟩ := same_isArr sw h4.1.1
    exact ⟨_, hb, hl, ev_static (evl_one hx) (by simp [static, Model.rt])⟩
  · rename_i t' es hb
    simp only [Bool.and_eq_true] at h4
    have e := same_names h4.1; subst e
    obtain ⟨hl, hx⟩ := call h4.2
    exact ⟨_, hb, hl, hx⟩
  · cases h4
end
end Leanto.Backend.Rust.Tree
