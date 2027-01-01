import Leanto.Backend.Dyn.Says
import Leanto.Backend.Ruby.RbChecks
import Leanto.Backend.Ruby.RbRt
/-!
# What a call of a method in a Ruby file gives

`text_ok`: what the Lean function gives. The kernel works out what it asks of the file: that its methods agree with the trees
(Dyn/File.lean), and its classes with the types (`classesOk`).
-/
namespace Leanto.Backend.Ruby.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn Leanto.Backend.Dyn.Tree Leanto.Backend.Ruby.Model
attribute [local instance] rbLang rbDy rbHold

/-! ## The checks -/

/-- What the error of a check says the value was given for. -/
def placeOf : X → String
  | .call _ [e, .obj _ _] => placeOf e
  | .call _ es => match es.getLast? with | some (.str p) => p | _ => ""
  | .cond _ _ e => placeOf e
  | _ => ""
/-- Whether `q` checks that `e` is a `t`. -/
def isChk (W : W) (I : Data → List String) (deep : Bool) (e : X) (t : Ty) (q : X) : Bool := match chk W I (placeOf q) 100 deep e t with | some p => sameX p q | none => false
/-- A check of an argument. -/
def badArg (W : W) (e : X) (t : Ty) : S → Bool | .run q => isChk W Data.inside true e t q | _ => false
theorem isChk_eq {W : Dyn.W} {I deep e t q} (h : isChk W I deep e t q = true) : ∃ p, chk W I p 100 deep e t = some q := by
  unfold isChk at h; split at h
  · rename_i h'; rw [sameX_eq h] at h'; exact ⟨_, h'⟩
  · cases h

/-! ## The classes -/

/-- Those of rt.rb, read from it. -/
def rtClasses : List Cls := Rt.classes
/-- Each field is what the class is given for it, checked or not. -/
def initsOk (W : W) : List (String × X) → List (String × Ty) → Bool
  | [], [] => true
  | (g, e) :: is, (f, t) :: fs => Names.same g (W.field f) && (sameX e (.id (W.field f)) || isChk W Data.made false (.id (W.field f)) t e || isChk W Data.made true (.id (W.field f)) t e) && initsOk W is fs
  | _, _ => false
/-- The class that a file has for these fields of the type `d` keeps what it is given, is of the type's module, and can be copied. -/
def classOk (W : W) (cs : List Cls) (d : Data) (f : String) (fs : List (String × Ty)) : Bool := match findC cs f with
  | none => false
  | some c => let ns := fs.map (W.field ·.1)
    decide (c.params = ns) && initsOk W c.inits fs && c.checks.isEmpty && ns.all (!Names.has builtins ·) &&
      (if d.shape = .union then decide (c.kinds = [d.base]) && !Names.same f d.base else true) && (if d.shape = .struct ∧ fs.isEmpty = false then c.copies else true)
/-- `Rt::Cons` is what the model has of it. -/
def consOk (cs : List Cls) : Bool := match findC cs "Rt::Cons" with
  | some c => decide (c.params = ["head", "tail"]) && idsOf c.inits ["head", "tail"] && c.checks.isEmpty | none => false
def classesOk (W : W) (cs : List Cls) : Bool := (W.types.list.all fun (_, d) => (classesOf W d).all fun (f, fs) => classOk W cs d f fs) && consOk cs
/-- What isn't a variable: what Ruby and rt.rb have, and the files' methods and classes. -/
abbrev taken := Dyn.Tree.taken builtins
/-- What a file says of itself. -/
abbrev Known' := Dyn.Tree.Known' builtins classesOk

variable [JHost] {W : W} {M : Module}
omit [JHost] in
theorem classes_again {cs} (h : classesOk W cs = true) (fs) : classesOk (W.names fs) cs = true := by
  have e : ∀ I p n deep x t, chk (W.names fs) I p n deep x t = chk W I p n deep x t := by
    intro I p n
    induction n generalizing I with
    | zero => intros; rfl
    | succ n ih =>
      intro deep x t
      have : ∀ I, chk (W.names fs) I p n true = chk W I p n true := fun _ => by funext x t; exact ih _ _ _ _
      have node : isNode (W.names fs) = isNode W := rfl
      have fb : ∀ I, fieldChks (W.names fs) I = fieldChks W I := fun _ => rfl
      unfold chk; simp only [ih, this, node, fb]; rfl
  have e' : ∀ is ts, initsOk (W.names fs) is ts = initsOk W is ts := by
    intro is
    induction is with
    | nil => intro ts; cases ts <;> rfl
    | cons i is ih => intro ts; cases ts with
      | nil => rfl
      | cons t ts => unfold initsOk isChk; simp only [ih, e]; rfl
  unfold classesOk classOk at h ⊢; simp only [e']; exact h
omit [JHost] in
/-- Each field gets the value that is given for it. -/
theorem inits_ok (hE : Env0 W (· ∈ taken M.fns M.classes) M) {σ : Dyn.Env} (hc : Free σ) : ∀ {is : List (String × X)} {fs : List (String × Ty)} {js vs}, initsOk W is fs = true → SameL W (fs.map (·.2)) js vs →
    (∀ p v, (p, v) ∈ (fs.map (W.field ·.1)).zip vs → σ.lookup p = some v ∧ held v = some v) → is.map (·.1) = fs.map (W.field ·.1) ∧ EvalsL M σ (is.map (·.2)) vs
  | [], [], _, _, _, .nil, _ => ⟨rfl, evl_nil⟩
  | (g, e) :: is, (f, t) :: fs, _, _, h, .cons (v := v) h1 h2, hv => by
    simp only [initsOk, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨a, b⟩, h⟩ := h
    obtain ⟨i1, i2⟩ := inits_ok hE hc h h2 fun p v hm => hv p v (.tail _ hm)
    obtain ⟨l1, l2⟩ := hv _ _ (.head _)
    have hx := ev_var (M := M) l1 l2
    have : Evals M σ e v := by
      rcases b with (b | b) | b
      · rw [sameX_eq b]; exact hx
      · obtain ⟨p, b⟩ := isChk_eq b; exact chk_ok hE b hc hx h1
      · obtain ⟨p, b⟩ := isChk_eq b; exact chk_ok hE b hc hx h1
    exact ⟨by simp only [List.map_cons, i1, same_names a], evl_cons this (not_dots this) i2⟩
omit [JHost] in
theorem env_ok (h : Known' W M.fns M.classes) : Env' W (· ∈ taken M.fns M.classes) M := by
  have hc := h.classes
  simp only [classesOk, Bool.and_eq_true, List.all_eq_true] at hc
  have ok : ∀ {t d f fs}, W.data t = some d → (f, fs) ∈ classesOf W d → ∃ c, M.cls f = some c ∧ c.params = fs.map (W.field ·.1) ∧ initsOk W c.inits fs = true ∧ c.checks = [] ∧
      (∀ n ∈ fs.map (W.field ·.1), n ∉ builtins) ∧ (d.shape = .union → c.kinds = [d.base] ∧ f ≠ d.base) ∧ (d.shape = .struct → fs ≠ [] → c.copies = true) := fun {t d f fs} hd hm => by
    obtain ⟨l, hl⟩ := data_in hd
    have := hc.1 _ hl (f, fs) hm
    simp only [classOk, findC_eq] at this
    split at this
    · cases this
    · rename_i c hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true', Names.has_eq, List.contains_eq_mem, decide_eq_false_iff_not] at this
      obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := this
      refine ⟨c, hf, a1, a2, a3, a4, fun hu => ?_, fun hs hne => ?_⟩
      · rw [ite_eq_left hu] at a5
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Names.same_eq, beq_eq_false_iff_ne] at a5; exact a5
      · rw [ite_eq_left ⟨hs, by cases fs with | nil => exact absurd rfl hne | cons _ _ => rfl⟩] at a6; exact a6
  have E : Env0 W (· ∈ taken M.fns M.classes) M :=
    ⟨h.builtin, fun {t d k} hd hs hk => by
      obtain ⟨⟨k', fs⟩, hm, rfl⟩ := List.mem_map.1 hk
      obtain ⟨c, e, _, _, _, _, hu, _⟩ := ok hd (f := W.ctor d k') (fs := fs) (by simp only [classesOf, hs]; exact List.mem_map_of_mem (f := fun p : String × List (String × Ty) => (W.ctor d p.1, p.2)) hm)
      exact ⟨(hu hs).2, c, e, (hu hs).1⟩⟩
  refine { E with classes := fun {t f fs js vs} hcl hv => ?_, cons := fun {a b} ha hb => ?_, copies := fun {t d k ts} hd hs hct hne => ?_ }
  · obtain ⟨_, d, hd, _, hm⟩ := class_in hcl
    obtain ⟨c, e, hp, hi, hk, hb, _⟩ := ok hd hm
    have hns := class_names h.types hcl
    have hl : (fs.map (W.field ·.1)).length = vs.length := by have := SameL.length hv; simp only [List.length_map] at this ⊢; omega
    have fr : Free ((fs.map (W.field ·.1)).zip vs) := fun g hg => look_none fun hm => by
      obtain ⟨⟨_, v⟩, hm', rfl⟩ := List.mem_map.1 hm
      exact hb _ (List.of_mem_zip hm').1 hg
    obtain ⟨i1, i2⟩ := inits_ok E fr hi hv fun p v hm => ⟨at_zip hns hm, sameL_held hv v (List.of_mem_zip hm).2⟩
    have := make_ok (M := M) (vs := vs) (us := vs) e (by rw [hp]; exact hl) (by rw [hp]; exact i2) (by rw [hk]; exact ss_nil)
    rw [i1] at this; exact this
  · have h2 := hc.2
    unfold consOk at h2; rw [findC_eq] at h2; split at h2
    · rename_i c hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h2
      obtain ⟨⟨hp, hi⟩, hk⟩ := h2
      have hi := idsOf_eq hi
      have := make_ok (M := M) (vs := [a, b]) (us := [a, b]) hf (by rw [hp]; rfl) (by rw [hp, hi]; exact evl_cons (ev_var rfl ha) nofun (evl_cons (ev_var rfl hb) nofun evl_nil)) (by rw [hk]; exact ss_nil)
      rw [hi] at this; exact this
    · cases h2
  · obtain ⟨c, e, hp, _, _, _, _, hw⟩ := ok hd (f := d.base) (fs := ts) (by simp [classesOf, hs, hct])
    exact ⟨c, e, hw hs hne, hp⟩

/-! ## The theorem -/

omit [JHost] in
theorem whole_rb : Whole where
  cons := fun h => by simpa [isData, isDataF, Hold.cons, Model.cons] using h
  pair := fun h => h
omit [JHost] in
theorem bad_arg (h : Known' W M.fns M.classes) : BadOk W M (badArg W) Free := fun hq hc hx hv => by
  unfold badArg at hq; split at hq
  · obtain ⟨p, hq⟩ := isChk_eq hq; exact st_run (chk_ok (env_ok h).toEnv0 hq hc hx hv)
  · cases hq
theorem how_ok {R K} (hE : Env' W R M) (L : Laws wr W R K M) : HowOk how W R K M where
  switch := switch_ok hE L
  ifs hc h g := ifs_ok h g hE hc
/-- How Ruby holds values, where names are as `W` says. -/
abbrev holds (W : Dyn.W) : Holds Val := Dyn.Tree.holds W
omit [JHost] in
theorem says : Says builtins classesOk badArg wr how where
  lang := rbOK
  whole := whole_rb
  again := classes_again
  checks := bad_arg
  ready h a b := let E := env_ok h; ⟨laws E a b, how_ok E (laws E a b)⟩
omit [JHost] in
theorem text_ok : type_of% (@Says.text_ok _ _ _ _ _ _ _ _ says) := @Says.text_ok _ _ _ _ _ _ _ _ says
omit [JHost] in
theorem wrapped_ok : type_of% (@Says.wrapped_ok _ _ _ _ _ _ _ _ says) := @Says.wrapped_ok _ _ _ _ _ _ _ _ says
end Leanto.Backend.Ruby.Tree
