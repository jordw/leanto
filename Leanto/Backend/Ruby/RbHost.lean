import Leanto.Backend.Dyn.Classes
import Leanto.Backend.Ruby.RbChecks
import Leanto.Backend.Ruby.RbRuntime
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
  | .call _ es => match es.getLast? with | some (.str p) => p | _ => ""
  | .cond _ _ e => placeOf e
  | _ => ""
/-- Whether `q` checks that `e` is a `t`. -/
def isChk (W : W) (deep : Bool) (e : X) (t : Ty) (q : X) : Bool := match chk W (placeOf q) 100 deep e t with | some p => sameX p q | none => false
/-- A check of an argument. -/
def badArg (W : W) (e : X) (t : Ty) : S → Bool | .run q => isChk W true e t q | _ => false
theorem isChk_eq {W : Dyn.W} {deep e t q} (h : isChk W deep e t q = true) : ∃ p, chk W p 100 deep e t = some q := by
  unfold isChk at h; split at h
  · rename_i h'; rw [sameX_eq h] at h'; exact ⟨_, h'⟩
  · cases h

/-! ## The classes -/

/- source: Leanto/Backend/Ruby/rt.rb
      def initialize(head, tail)
        @head = head
        @tail = tail
      end
-/
/- source: Leanto/Backend/Ruby/rt.rb
      def initialize(val)
        @val = val
      end
-/
/- source: Leanto/Backend/Ruby/rt.rb
      def initialize(size, key, val, left, right)
        @size = size
        @key = key
        @val = val
        @left = left
        @right = right
      end
-/
/- source: Leanto/Backend/Ruby/rt.rb
      def initialize(tree)
        @tree = tree
      end

      # A copy with other values for some fields.
      def with(tree: @tree)
        Set.new(tree)
      end
-/
/-- Those of rt.rb. -/
def rtClasses : List Cls := [plainCls "Rt::Cons" ["head", "tail"], plainCls "Rt::Some" ["val"], plainCls "Rt::Node" ["size", "key", "val", "left", "right"],
  { plainCls "Rt::Set" ["tree"] with copies := true }]
/-- Each field is what the class is given for it, checked or not. -/
def initsOk (W : W) : List (String × X) → List (String × Ty) → Bool
  | [], [] => true
  | (g, e) :: is, (f, t) :: fs => Names.same g (W.field f) && (sameX e (.id (W.field f)) || isChk W false (.id (W.field f)) t e) && initsOk W is fs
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
  have e : ∀ p n deep x t, chk (W.names fs) p n deep x t = chk W p n deep x t := by
    intro p n
    induction n with
    | zero => intros; rfl
    | succ n ih => intro deep x t; unfold chk; simp only [ih]; rfl
  have e' : ∀ is ts, initsOk (W.names fs) is ts = initsOk W is ts := by
    intro is
    induction is with
    | nil => intro ts; cases ts <;> rfl
    | cons i is ih => intro ts; cases ts with
      | nil => rfl
      | cons t ts => unfold initsOk isChk; simp only [ih, e]; rfl
  have := h.classes
  unfold classesOk classOk at this ⊢; simp only [e']; exact this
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
      rcases b with b | b
      · rw [sameX_eq b]; exact hx
      · obtain ⟨p, b⟩ := isChk_eq b; exact chk_ok hE b hc hx h1
    exact ⟨by simp only [List.map_cons, i1, same_names a], evl_cons this (not_dots this) i2⟩
theorem env_ok (h : Known' W M.fns M.classes) : Env' W (· ∈ taken M.fns M.classes) M := by
  have hn := h.names
  have hc := h.classes
  simp only [classesOk, Bool.and_eq_true, List.all_eq_true] at hc
  have n1 : ∀ f ∈ builtins, M.fns.find? (·.name == f) = none := absent (by rw [taken, ← List.append_assoc] at hn; exact (List.nodup_append.1 hn).1)
  have n2 : ∀ f ∈ builtins ++ M.fns.map Fun.name, M.cls f = none := absent (name := Cls.name) (by rw [taken, ← List.append_assoc] at hn; exact hn)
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
    ⟨h.types, fun f hf => ⟨List.mem_append_left _ hf, n1 f hf⟩, fun f hf => n2 f (List.mem_append_left _ hf), fun {t d k} hd hs hk => by
      obtain ⟨⟨k', fs⟩, hm, rfl⟩ := List.mem_map.1 hk
      obtain ⟨c, e, _, _, _, _, hu, _⟩ := ok hd (f := W.ctor d k') (fs := fs) (by simp only [classesOf, hs]; exact List.mem_map_of_mem (f := fun p : String × List (String × Ty) => (W.ctor d p.1, p.2)) hm)
      exact ⟨(hu hs).2, c, e, (hu hs).1⟩⟩
  refine { E with classes := fun {t f fs js vs} hcl hv => ?_, cons := fun {a b} ha hb => ?_, copies := fun {t d k ts} hd hs hct hne => ?_ }
  · obtain ⟨_, d, hd, _, hm⟩ := class_in hcl
    obtain ⟨c, e, hp, hi, hk, hb, _⟩ := ok hd hm
    have hns : (fs.map (W.field ·.1)).Nodup := by
      cases hcl with
      | struct hd _ hc => exact ((W.fine h.types hd).names _ _ (by rw [hc]; exact .head _)).2.1
      | boxed hd _ hc => exact ((W.fine h.types hd).names _ _ (by rw [hc]; exact .tail _ (.head _))).2.1
      | union hd _ hc => exact ((W.fine h.types hd).names _ _ (lookup_mem hc)).2.1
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

theorem whole_rb : Whole where
  cons := fun h => by simpa [isData, isDataF, Hold.cons, Model.cons] using h
  pair := fun h => h
theorem bad_arg (h : Known' W M.fns M.classes) : BadOk W M (badArg W) (fun σ => Free σ) := fun hq hc hx hv => by
  unfold badArg at hq; split at hq
  · obtain ⟨p, hq⟩ := isChk_eq hq; exact st_run (chk_ok (env_ok h).toEnv0 hq hc hx hv)
  · cases hq
theorem how_ok {R K} (hE : Env' W R M) (L : Laws wr W R K M) : HowOk how W R K M where
  before := { nil := fun _ => rfl, ok := fun h => by cases h }
  switch := switch_ok hE L
  ifs hc h g := ifs_ok h g hE hc
/-- How Ruby holds values, where names are as `W` says. -/
abbrev holds (W : Dyn.W) : Holds Val := Dyn.Tree.holds W
omit [JHost] in
theorem text_ok [J0 : JHost] [O : Oracle] {C : ToJS.Cfg} {P : Prog} {cx : Unit' → String → Cx} {files} {W : Dyn.W} {fns : List Fun} {cs : List Cls} {h : Nat → List Val → Option Val} (hT : C.TypesOK) (hh : HostFns C.D (holds W) h)
    (hJ : (ToJS.toJS C P).isSome = true) (hW : W.okTypes = true) (hN : (taken fns cs).Nodup) (hD : classesOk W cs = true)
    (hB : ∀ u ∈ files, ∀ f, varsOk u.no (cx u f).vars = true → Base (W.names u.fns) (· ∈ taken fns cs) (cx u f)) (hC : ∀ u f, (cx u f).sigs = W.sigs) (hM : W.fns ∈ files.map (·.fns))
    (H : ∀ p ∈ P, fnWritten C (fnAgrees wr how (badArg W) cx fns) files p = true)
    {f g ps b ts r vs v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, r)) (hv : Ev P (ps.zip vs) b v) :
    ∀ us, AreHeld C.D (holds W) ts vs us → ∃ u, IsHeld C.D (holds W) r v u ∧ Gives (Dyn.call · ⟨fns, cs, h⟩ g us) u :=
  have hK : Known' W fns cs := ⟨hW, hN, hD⟩
  text_of (M := ⟨fns, cs, h⟩) (Ok := fun σ => Free σ) (@rbOK) hT hh hJ hW whole_rb hB hC hM (by
      have := hN; rw [taken, List.nodup_append, List.nodup_append] at this; exact this.2.1.1)
    (fun f hf => List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hf))) (bad_arg (M := ⟨fns, cs, h⟩) hK) (fun σ h' => clear_free (M := ⟨fns, cs, h⟩) h')
    (fun fs K a b => let E := env_ok (M := ⟨fns, cs, h⟩) (hK.at fs); ⟨laws E a b, how_ok E (laws E a b)⟩) H hf hS hg hsig hv
omit [JHost] in
/-- What the method `t` gives, `f`, which checks what it is given and calls it, gives. -/
theorem wrapped_ok [J0 : JHost] {D : Types} {W : Dyn.W} {fns : List Fun} {cs : List Cls} {h : Nat → List Val → Option Val} (hW : W.okTypes = true) (hN : (taken fns cs).Nodup) (hD : classesOk W cs = true)
    {ts r vs v f t} (hw : isWrapper (badArg W) (taken fns cs) fns f t ts = true)
    (H : ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Dyn.call · ⟨fns, cs, h⟩ t us) u) :
    ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Dyn.call · ⟨fns, cs, h⟩ f us) u :=
  wrapped_of (M := ⟨fns, cs, h⟩) (Ok := fun σ => Free σ) (bad_arg (M := ⟨fns, cs, h⟩) ⟨hW, hN, hD⟩) (fun σ h' => clear_free (M := ⟨fns, cs, h⟩) h')
    (fun f hf => List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hf))) (fun h => withFn_none h) hw H
end Leanto.Backend.Ruby.Tree
