import Leanto.Backend.Dyn.Classes
import Leanto.Backend.Python.PyChecks
import Leanto.Backend.Python.PyRtProof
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
def badArg (W : W) (e : X) (t : Ty) : S → Bool | .ifS q _ [] => isBad (bad W 100 true e t) q | _ => false
/-- That of a field, which may be of one of the class's type parameters. -/
def badField (W : W) (e : X) (t : Ty) : S → Bool | .ifS q _ [] => isBad (bad W 100 false e t) q || isBad (bad W 100 false (rt "untyped" [e]) t) q | _ => false
theorem isBad_eq {o : Option X} {q} (h : isBad o q = true) : o = some q := by unfold isBad at h; split at h; rw [sameX_eq h]; cases h

/-! ## The classes -/

/- source: Leanto/Backend/Python/rt.py
@record
class Some[A]:
    """An optional value that is there, when the value itself can be `None`."""

    val: A


@record
class Node[K, V]:
    """A map that is not empty, a balanced tree."""

    size: int
    key: K
    val: V
    left: Map[K, V]
    right: Map[K, V]
-/
/- source: Leanto/Backend/Python/rt.py
@record
class Set[A]:
    """A set: a map's keys, in order."""

    tree: Map[A, bool]
-/
/-- Those of rt.py. -/
def rtClasses : List Cls := [plainCls "rt.Some" ["val"], plainCls "rt.Node" ["size", "key", "val", "left", "right"], plainCls "rt.Set" ["tree"]]
/-- The class that a file has for these fields keeps what it is given, and its checks are those of the fields' types. -/
def classOk (W : W) (cs : List Cls) (f : String) (fs : List (String × Ty)) : Bool := match findC cs f with
  | none => false
  | some c => let ns := fs.map (W.field ·.1)
    decide (c.params = ns) && idsOf c.inits ns && c.kinds.isEmpty && c.checks.all (isCheck (badField W) ((ns.map (X.mem (.id "self") ·)).zip (fs.map (·.2))))
def classesOk (W : W) (cs : List Cls) : Bool :=
  (W.types.list.all fun (_, d) => (classesOf W d).all fun (f, fs) => classOk W cs f fs) && cs.all fun c => !Names.has ["int", "bool", "str", "tuple"] c.name
/-- What isn't a variable: what Python and rt.py have, and the files' functions and classes. -/
def taken (fns : List Fun) (cs : List Cls) : List String := builtins ++ (fns.map Fun.name ++ cs.map Cls.name)

variable [JHost] {W : W} {M : Module}
theorem clear_free {σ : Dyn.Env} (h : Clear (· ∈ taken M.fns M.classes) σ) : Free σ := fun f hf => h f (List.mem_append_left _ hf)
/-- What the file says of itself: its names differ, its types are known, and its classes are those of the types. -/
structure Known' (W : Dyn.W) (fns : List Fun) (cs : List Cls) : Prop where
  types : W.okTypes = true
  names : (taken fns cs).Nodup
  classes : classesOk W cs = true
theorem Known'.at {fns cs} (h : Known' W fns cs) (fs) : Known' (W.names fs) fns cs := by
  refine ⟨h.types, h.names, ?_⟩
  have e : ∀ n deep x t, bad (W.names fs) n deep x t = bad W n deep x t := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro deep x t
      have : bad (W.names fs) n deep = bad W n deep := by funext x t; exact ih _ _ _
      unfold bad; simp only [ih, this]; rfl
  have e' : badField (W.names fs) = badField W := by funext x t s; unfold badField; simp only [e]
  have := h.classes
  unfold classesOk classOk at this ⊢; rw [e']; exact this
theorem env_ok (h : Known' W M.fns M.classes) : Env' W (· ∈ taken M.fns M.classes) M := by
  have hn := h.names
  have hc := h.classes
  simp only [classesOk, Bool.and_eq_true, List.all_eq_true] at hc
  have n1 : ∀ f ∈ builtins, M.fns.find? (·.name == f) = none := absent (by rw [taken, ← List.append_assoc] at hn; exact (List.nodup_append.1 hn).1)
  have n2 : ∀ f ∈ builtins ++ M.fns.map Fun.name, M.cls f = none := absent (name := Cls.name) (by rw [taken, ← List.append_assoc] at hn; exact hn)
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
    ⟨h.types, fun f hf => ⟨List.mem_append_left _ hf, n1 f hf⟩, fun f hf => n2 f (List.mem_append_left _ hf), base, fun hcl => by obtain ⟨c, e, _⟩ := ok hcl; rw [e]; rfl⟩
  refine { E with classes := fun {t f fs js vs} hcl hv => ?_, kinds := fun {t d k} hd hs hk c hc' => ?_ }
  · obtain ⟨c, e, hp, hi, _, hk⟩ := ok hcl
    have hm : f ∈ M.classes.map Cls.name := by
      have h2 : c.name = f := by simpa using List.find?_some (show M.classes.find? _ = _ from e)
      exact h2 ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some e)
    have hns : (fs.map (W.field ·.1)).Nodup := by
      cases hcl with
      | struct hd _ hc => exact ((W.fine h.types hd).names _ _ (by rw [hc]; exact .head _)).2.1
      | boxed hd _ hc => exact ((W.fine h.types hd).names _ _ (by rw [hc]; exact .tail _ (.head _))).2.1
      | union hd _ hc => exact ((W.fine h.types hd).names _ _ (lookup_mem hc)).2.1
    have hl : (fs.map (W.field ·.1)).length = vs.length := by have := SameL.length hv; simp only [List.length_map] at this ⊢; omega
    refine ⟨List.mem_append_right _ (List.mem_append_right _ hm), List.find?_eq_none.2 fun g hg eg => ?_, by rw [e]; rfl, ?_⟩
    · rw [taken, List.nodup_append, List.nodup_append] at hn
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
        rcases hq with hq | hq
        · exact bad_no E (isBad_eq hq) fr hx h2
        · exact bad_no E (isBad_eq hq) fr (fn_free E fr (by decide) (evl_cons hx (not_dots hx) evl_nil) rfl) h2
  · obtain ⟨⟨k', fs⟩, hm, rfl⟩ := List.mem_map.1 hk
    have hl := lookup_of_mem (W.fine h.types hd).ctors hm
    obtain ⟨c', e, _, _, hk, _⟩ := ok (.union hd hs hl)
    rw [e] at hc'; cases hc'; exact hk

/-! ## The theorem -/

theorem whole_py : Whole where
  cons := fun h => by simpa [isData, isDataL, Hold.cons] using h
  pair := fun h => h
theorem bad_arg (h : Known' W M.fns M.classes) : BadOk W M (badArg W) (fun σ => Free σ) := fun hq hc hx hv => by
  unfold badArg at hq; split at hq <;> try cases hq
  exact check_if (bad_no (env_ok h).toEnv0 (isBad_eq hq) hc hx hv)
/-- How Python holds values, where names are as `W` says. -/
abbrev holds (W : Dyn.W) : Holds Val := Dyn.Tree.holds W
omit [JHost] in
theorem text_ok [J0 : JHost] [O : Oracle] {C : ToJS.Cfg} {P : Prog} {cx : Unit' → String → Cx} {files} {W : Dyn.W} {fns : List Fun} {cs : List Cls} {h : Nat → List Val → Option Val} (hT : C.TypesOK) (hh : HostFns C.D (holds W) h)
    (hJ : (ToJS.toJS C P).isSome = true) (hW : W.okTypes = true) (hN : (taken fns cs).Nodup) (hD : classesOk W cs = true)
    (hB : ∀ u ∈ files, ∀ f, varsOk u.no (cx u f).vars = true → Base (W.names u.fns) (· ∈ taken fns cs) (cx u f)) (hC : ∀ u f, (cx u f).sigs = W.sigs) (hM : W.fns ∈ files.map (·.fns))
    (H : ∀ p ∈ P, fnWritten C (fnAgrees wr how (badArg W) cx fns) files p = true)
    {f g ps b ts r vs v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, r)) (hv : Ev P (ps.zip vs) b v) :
    ∀ us, AreHeld C.D (holds W) ts vs us → ∃ u, IsHeld C.D (holds W) r v u ∧ Gives (Dyn.call · ⟨fns, cs, h⟩ g us) u :=
  have hK : Known' W fns cs := ⟨hW, hN, hD⟩
  text_of (M := ⟨fns, cs, h⟩) (Ok := fun σ => Free σ) (@pyOK) hT hh hJ hW whole_py hB hC hM (by
      have := hN; rw [taken, List.nodup_append, List.nodup_append] at this; exact this.2.1.1)
    (fun f hf => List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hf))) (bad_arg (M := ⟨fns, cs, h⟩) hK) (fun σ h' => clear_free (M := ⟨fns, cs, h⟩) h')
    (fun fs K a b => let E := env_ok (M := ⟨fns, cs, h⟩) (hK.at fs); ⟨laws E a b, how_ok E (laws E a b)⟩) H hf hS hg hsig hv
omit [JHost] in
/-- What the function `t` gives, `f`, which checks what it is given and calls it, gives. -/
theorem wrapped_ok [J0 : JHost] {D : Types} {W : Dyn.W} {fns : List Fun} {cs : List Cls} {h : Nat → List Val → Option Val} (hW : W.okTypes = true) (hN : (taken fns cs).Nodup) (hD : classesOk W cs = true)
    {ts r vs v f t} (hw : isWrapper (badArg W) (taken fns cs) fns f t ts = true)
    (H : ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Dyn.call · ⟨fns, cs, h⟩ t us) u) :
    ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Dyn.call · ⟨fns, cs, h⟩ f us) u :=
  wrapped_of (M := ⟨fns, cs, h⟩) (Ok := fun σ => Free σ) (bad_arg (M := ⟨fns, cs, h⟩) ⟨hW, hN, hD⟩) (fun σ h' => clear_free (M := ⟨fns, cs, h⟩) h')
    (fun f hf => List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hf))) (fun h => withFn_none h) hw H
end Leanto.Backend.Python.Tree
