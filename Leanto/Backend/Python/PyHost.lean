import Leanto.Backend.Dyn.Says
import Leanto.Backend.Python.PyChecks
import Leanto.Backend.Python.PyRt
/-!
# What a call of a function in a Python file gives

`text_ok`: what the Lean function gives. The kernel works out what it asks of the file: that its functions agree with the trees
(Dyn/File.lean), and its classes with the types (`classesOk`).
-/
namespace Leanto.Backend.Python.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn Leanto.Backend.Dyn.Tree Leanto.Backend.Python.Model
attribute [local instance] pyLang pyDy pyHold

/-! ## The checks -/

def isBad (o : Option X) (q : X) : Bool := match o with | some p => sameX p q | none => false
/-- A check of an argument. -/
def badArg (W : W) (e : X) (t : Ty) : S → Bool | .ifS q _ [] => isBad (bad W Data.inside 100 false true e t) q | _ => false
/-- That of a field, which may be of one of the class's type parameters. -/
def badField (W : W) (e : X) (t : Ty) : S → Bool
  | .ifS q _ [] => isBad (bad W Data.made 100 false false e t) q || isBad (bad W Data.made 100 false false (rt "untyped" [e]) t) q || isBad (bad W Data.made 100 false true e t) q || isBad (bad W Data.made 100 false true (rt "untyped" [e]) t) q
  | _ => false
theorem isBad_eq {o : Option X} {q} (h : isBad o q = true) : o = some q := by unfold isBad at h; split at h; rw [sameX_eq h]; cases h

/-! ## The classes -/

/-- Those of rt.py, read from it. -/
def rtClasses : List Cls := rt_classes
/-- The class that a file has for these fields keeps what it is given, and its checks are those of the fields' types. -/
def classOk (W : W) (cs : List Cls) (f : String) (fs : List (String × Ty)) : Bool := match findC cs f with
  | none => false
  | some c => let ns := fs.map (W.field ·.1)
    decide (c.params = ns) && idsOf c.inits ns && c.kinds.isEmpty && c.checks.all (isCheck (badField W) ((ns.map (X.mem (.id "self") ·)).zip (fs.map (·.2))))
def classesOk (W : W) (cs : List Cls) : Bool :=
  (W.types.list.all fun (_, d) => (classesOf W d).all fun (f, fs) => classOk W cs f fs) && cs.all fun c => !Names.has ["int", "bool", "str", "tuple"] c.name
/-- What isn't a variable: what Python and rt.py have, and the files' functions and classes. -/
abbrev taken := Dyn.Tree.taken builtins
/-- What a file says of itself. -/
abbrev Known' := Dyn.Tree.Known' builtins classesOk

variable [JHost] {W : W} {M : Module}
omit [JHost] in
theorem classes_again {cs} (h : classesOk W cs = true) (fs) : classesOk (W.names fs) cs = true := by
  have e : ∀ I n un deep x t, bad (W.names fs) I n un deep x t = bad W I n un deep x t := by
    intro I n
    induction n generalizing I with
    | zero => intros; rfl
    | succ n ih =>
      intro un deep x t
      have : ∀ I un deep, bad (W.names fs) I n un deep = bad W I n un deep := fun _ _ _ => by funext x t; exact ih _ _ _ _ _
      have node : isNode (W.names fs) = isNode W := rfl
      have fb : ∀ I, fieldsBad (W.names fs) I = fieldsBad W I := fun _ => rfl
      unfold bad; simp only [ih, this, node, fb]; rfl
  have e' : badField (W.names fs) = badField W := by funext x t s; unfold badField; simp only [e]
  unfold classesOk classOk at h ⊢; rw [e']; exact h
omit [JHost] in
theorem env_ok (h : Known' W M.fns M.classes) : Env' W (· ∈ taken M.fns M.classes) M := by
  have hn := h.names
  have hc := h.classes
  simp only [classesOk, Bool.and_eq_true, List.all_eq_true] at hc
  have ok : ∀ {t f fs}, Class W t f fs → ∃ c, M.cls f = some c ∧ c.params = fs.map (W.field ·.1) ∧ c.inits = (fs.map (W.field ·.1)).map (fun f => (f, X.id f)) ∧ c.kinds = [] ∧
      c.checks.all (isCheck (badField W) (((fs.map (W.field ·.1)).map (X.mem (.id "self") ·)).zip (fs.map (·.2)))) = true := fun {t f fs} hcl => by
    obtain ⟨l, d, _, hd, hm⟩ := class_in hcl
    have := hc.1 _ hd
    have := this (f, fs) hm
    simp only [classOk, findC_eq] at this
    split at this
    · cases this
    · rename_i c hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
      exact ⟨c, hf, this.1.1.1, idsOf_eq this.1.1.2, this.1.2, this.2⟩
  have base : (∀ f, (M.cls f).isSome = true → ["int", "bool", "str", "tuple"].contains f = false) := fun f hf => by
    obtain ⟨c, hf⟩ := Option.isSome_iff_exists.1 hf
    have h1 := hc.2 c (List.mem_of_find?_eq_some hf)
    have h2 : c.name = f := by simpa using List.find?_some hf
    rw [← h2]; simpa [Names.has_eq] using h1
  have E : Env0 W (· ∈ taken M.fns M.classes) M :=
    ⟨h.builtin, base, fun hcl => by obtain ⟨c, e, _⟩ := ok hcl; rw [e]; rfl, fun {t d k} hd hs hk c hc' => by
      obtain ⟨⟨k', fs⟩, hm, rfl⟩ := List.mem_map.1 hk
      obtain ⟨c', e, _, _, hk, _⟩ := ok (.union hd hs (lookup_of_mem (W.fine h.types hd).ctors hm))
      rw [e] at hc'; cases hc'; exact hk⟩
  refine { E with classes := fun {t f fs js vs} hcl hv => ?_ }
  · obtain ⟨c, e, hp, hi, _, hk⟩ := ok hcl
    have hm : f ∈ M.classes.map Cls.name := by
      have h2 : c.name = f := by simpa using List.find?_some (show M.classes.find? _ = _ from e)
      exact h2 ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some e)
    have hns := class_names h.types hcl
    have hl : (fs.map (W.field ·.1)).length = vs.length := by have := SameL.length hv; simp only [List.length_map] at this ⊢; omega
    refine ⟨List.mem_append_right _ (List.mem_append_right _ hm), List.find?_eq_none.2 fun g hg eg => ?_, by rw [e]; rfl, ?_⟩
    · rw [Dyn.Tree.taken, List.nodup_append, List.nodup_append] at hn
      exact hn.2.1.2.2 _ (List.mem_map_of_mem hg) _ hm (eq_of_beq eg)
    · have i1 : c.inits.map (·.1) = fs.map (W.field ·.1) := by rw [hi, List.map_map]; exact List.map_id _
      have i2 : c.inits.map (·.2) = (fs.map (W.field ·.1)).map X.id := by rw [hi, List.map_map]; rfl
      have held : ∀ p v, (p, v) ∈ (fs.map (W.field ·.1)).zip vs → Dyn.held v = some v := fun p v hm => sameL_held hv v (List.of_mem_zip hm).2
      have := make_ok (M := M) (vs := vs) (us := vs) e (by rw [hp]; exact hl) (by rw [hp, i2]; exact ids_give hl fun p v hm => ⟨at_zip hns hm, held p v hm⟩)
        (checks_pass (bad := badField W) (ps := ((fs.map (W.field ·.1)).map (X.mem (.id "self") ·)).zip (fs.map (·.2))) (fun x t q hm hq => ?_) hk)
      · rw [i1] at this; exact this
      · obtain ⟨p, v, w, rfl, h1, h2⟩ := fields_same hv hm
        have hx : Evals M [("self", .data f ((c.inits.map (·.1)).zip vs))] (.mem (.id "self") p) v := ev_field (ev_var look_cons_eq rfl) (by rw [i1]; exact at_zip hns h1)
        have fr : Free [("self", Val.data f ((c.inits.map (·.1)).zip vs))] := fun g hg => by rw [look_cons_ne (by rintro rfl; revert hg; decide)]; rfl
        unfold badField at hq; split at hq <;> try cases hq
        simp only [Bool.or_eq_true] at hq
        refine check_if ?_
        rcases hq with ((hq | hq) | hq) | hq
        · exact bad_no E (isBad_eq hq) fr hx h2
        · exact bad_no E (isBad_eq hq) fr (E.call fr (by decide) (evl_cons hx (not_dots hx) evl_nil) rfl) h2
        · exact bad_no E (isBad_eq hq) fr hx h2
        · exact bad_no E (isBad_eq hq) fr (E.call fr (by decide) (evl_cons hx (not_dots hx) evl_nil) rfl) h2

/-! ## The theorem -/

omit [JHost] in
theorem whole_py : Whole where
  cons := fun h => by simpa [isData, isDataL, Hold.cons] using h
  pair := fun h => h
omit [JHost] in
theorem bad_arg (h : Known' W M.fns M.classes) : BadOk W M (badArg W) Free := fun hq hc hx hv => by
  unfold badArg at hq; split at hq <;> try cases hq
  exact check_if (bad_no (env_ok h).toEnv0 (isBad_eq hq) hc hx hv)
/-- How Python holds values, where names are as `W` says. -/
abbrev holds (W : Dyn.W) : Holds Val := Dyn.Tree.holds W
omit [JHost] in
theorem says : Says builtins classesOk badArg wr how where
  lang := pyOK
  whole := whole_py
  again := classes_again
  checks := bad_arg
  ready h a b := let E := env_ok h; ⟨laws E a b, how_ok E (laws E a b)⟩
omit [JHost] in
theorem text_ok : type_of% (@Says.text_ok _ _ _ _ _ _ _ _ says) := @Says.text_ok _ _ _ _ _ _ _ _ says
omit [JHost] in
theorem wrapped_ok : type_of% (@Says.wrapped_ok _ _ _ _ _ _ _ _ says) := @Says.wrapped_ok _ _ _ _ _ _ _ _ says
end Leanto.Backend.Python.Tree
