import Leanto.Backend.Dyn.Classes
import Leanto.Backend.Java.JavaChecks
import Leanto.Backend.Java.JavaRuntime
/-!
# What a call of a method in a Java file gives

`text_ok`: what the Lean function gives. The kernel works out what it asks of the file: that its methods agree with the trees
(Dyn/File.lean), and its records with the types (`classesOk`).
-/
namespace Leanto.Backend.Java.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn Leanto.Backend.Dyn.Tree Leanto.Backend.Java.Model
attribute [local instance] javaLang javaDy javaHold

/-! ## The checks -/

def isBad (qs : List X) (q : X) : Bool := match orAll qs with | some p => sameX p q | none => false
/-- What is done with an argument, or with a record's field, before it is used: its check, where a field may be of one of the record's
type parameters; what Java does with one that is declared a number or a boolean; and a list of the host's is made an array. -/
def badArg (W : W) (deep : Bool) (e : X) (t : Ty) : S → Bool
  | .ifS q _ [] => isBad (bad W 100 eachs deep false e t) q || isBad (bad W 100 eachs deep true e t) q || isBad (bad W 100 eachs false false e t) q ||
    match boxOf W t with | some b => isBad (bad W 100 eachs deep false (.cast b (.cast "Object" e)) t) q | none => false
  | .run q => (match prim t with | some (p, _) => sameX q (.call (.id p) [e]) | none => false) || (match t with | .arr _ => sameX q (.call (.id "Rt.Array.copyOf") [e]) | _ => false)
  | _ => false
theorem isBad_eq {qs : List X} {q} (h : isBad qs q = true) : orAll qs = some q := by unfold isBad at h; split at h; rename_i h'; rw [sameX_eq h] at h'; exact h'; cases h

/-! ## The records -/

/- source: Leanto/Backend/Java/Rt.java
  public record Pair<A, B>(A first, B second) {}

  /** An optional value that is there, when the value itself can be `null`. */
  public record Some<A>(A val) {}

  /** A map that is not empty, a balanced tree; `null` is the empty map. */
  public record Map<K, V>(BigInteger size, K key, V val, Map<K, V> left, Map<K, V> right) {}

  /** A set: a map's keys, in order. */
  public record Set<A>(Map<A, Boolean> tree) {}
-/
/- source: Leanto/Backend/Java/Rt.java
  /** A list that is not empty; `null` is the empty list. */
  public record List<A>(A head, List<A> tail) implements Iterable<A> {
-/
/-- Those of Rt.java. -/
def rtClasses : List Cls := [plainCls "Rt.List" ["head", "tail"], plainCls "Rt.Pair" ["first", "second"], plainCls "Rt.Some" ["val"], plainCls "Rt.Map" ["size", "key", "val", "left", "right"], plainCls "Rt.Set" ["tree"]]
/-- The record that a file has for these fields of the type `d` keeps what it is given, is of the type's interface, and its checks are those
of the fields' types. -/
def classOk (W : W) (cs : List Cls) (d : Data) (f : String) (fs : List (String × Ty)) : Bool := match findC cs f with
  | none => false
  | some c => let ns := fs.map (W.field ·.1)
    decide (c.params = ns) && idsOf c.inits ns && c.checks.all (isCheck (badArg W false) ((ns.map (X.mem (.id "self") ·)).zip (fs.map (·.2)))) &&
      (if d.shape = .union then decide (c.kinds = [d.base]) && !Names.same f d.base else true)
/-- A record of Rt.java that the model knows is what it has of it. -/
def rtOk (cs : List Cls) (n a b : String) : Bool := match findC cs n with
  | some c => decide (c.params = [a, b]) && idsOf c.inits [a, b] && c.checks.isEmpty | none => false
def classesOk (W : W) (cs : List Cls) : Bool :=
  (W.types.list.all fun (_, d) => (classesOf W d).all fun (f, fs) => classOk W cs d f fs) && (rtOk cs "Rt.List" "head" "tail" && rtOk cs "Rt.Pair" "first" "second")
/-- What isn't a variable: what Java and Rt.java have, and the files' methods and classes. -/
def taken (fns : List Fun) (cs : List Cls) : List String := builtins ++ (fns.map Fun.name ++ cs.map Cls.name)

variable [JHost] {W : W} {M : Module}
theorem arg_ok {R} (hE : Env0 W R M) {deep e t s} {σ : Dyn.Env} {w v} (h : badArg W deep e t s = true) (hc : Free σ) (hx : Evals M σ e v) (hv : Same W t w v) : Gives (stmt · M σ s) (.next σ) := by
  have args : EvalsL M σ [e] [v] := evl_cons hx (not_dots hx) evl_nil
  have no : ∀ {deep box x q}, Evals M σ x v → isBad (bad W 100 eachs deep box x t) q = true → Evals M σ q (.bool false) := fun hx hq =>
    all_no (isBad_eq hq) (bad_no hE (fun _ h => h) hc hx hv)
  unfold badArg at h; split at h
  · refine check_if ?_
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact no hx h
    · exact no hx h
    · exact no hx h
    · split at h
      · rename_i b hb; exact no (ev_cast (ev_cast hx (w := v) (cast_object v)) (box_is hE.types hb hv)) h
      · cases h
  · simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i p b hp; rw [sameX_eq h]
        unfold prim at hp; split at hp <;> cases hp
        · obtain ⟨_, _, _, rfl⟩ := same_u hv; exact st_run (fn_free hE hc (by decide) args rfl)
        · obtain ⟨_, _, _, rfl⟩ := same_chr hv; exact st_run (fn_free hE hc (by decide) args rfl)
        · obtain ⟨_, _, rfl⟩ := same_bool hE.types hv; exact st_run (fn_free hE hc (by decide) args rfl)
      · cases h
    · split at h
      · rw [sameX_eq h]
        obtain ⟨_, _, _, rfl, _⟩ := same_arr hv; exact st_run (fn_free hE hc (by decide) args rfl)
      · cases h
  · cases h
theorem clear_free {σ : Dyn.Env} (h : Clear (· ∈ taken M.fns M.classes) σ) : Free σ := fun f hf => h f (List.mem_append_left _ hf)
/-- What the file says of itself: its names differ, its types are known, and its records are those of the types. -/
structure Known' (W : Dyn.W) (fns : List Fun) (cs : List Cls) : Prop where
  types : W.okTypes = true
  names : (taken fns cs).Nodup
  classes : classesOk W cs = true
theorem Known'.at {fns cs} (h : Known' W fns cs) (fs) : Known' (W.names fs) fns cs := by
  refine ⟨h.types, h.names, ?_⟩
  have e : ∀ n ys deep box x t, bad (W.names fs) n ys deep box x t = bad W n ys deep box x t := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih => intro ys deep box x t; unfold bad; simp only [ih]; rfl
  have e' : badArg (W.names fs) = badArg W := by funext deep x t s; unfold badArg; simp only [e]; rfl
  have := h.classes
  unfold classesOk classOk at this ⊢; rw [e']; exact this
theorem env_ok (h : Known' W M.fns M.classes) : Env' W (· ∈ taken M.fns M.classes) M := by
  have hn := h.names
  have hc := h.classes
  simp only [classesOk, Bool.and_eq_true, List.all_eq_true] at hc
  have n1 : ∀ f ∈ builtins, M.fns.find? (·.name == f) = none := absent (by rw [taken, ← List.append_assoc] at hn; exact (List.nodup_append.1 hn).1)
  have n2 : ∀ f ∈ builtins ++ M.fns.map Fun.name, M.cls f = none := absent (name := Cls.name) (by rw [taken, ← List.append_assoc] at hn; exact hn)
  have ok : ∀ {t d f fs}, W.data t = some d → (f, fs) ∈ classesOf W d → ∃ c, M.cls f = some c ∧ c.params = fs.map (W.field ·.1) ∧ c.inits = (fs.map (W.field ·.1)).map (fun f => (f, X.id f)) ∧
      c.checks.all (isCheck (badArg W false) (((fs.map (W.field ·.1)).map (X.mem (.id "self") ·)).zip (fs.map (·.2)))) = true ∧ (d.shape = .union → c.kinds = [d.base] ∧ f ≠ d.base) := fun {t d f fs} hd hm => by
    obtain ⟨l, hl⟩ := data_in hd
    have := hc.1 _ hl (f, fs) hm
    simp only [classOk, findC_eq] at this
    split at this
    · cases this
    · rename_i c hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := this
      refine ⟨c, hf, a1, idsOf_eq a2, a3, fun hu => ?_⟩
      rw [ite_eq_left hu] at a4
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Names.same_eq, beq_eq_false_iff_ne] at a4; exact a4
  have E : Env0 W (· ∈ taken M.fns M.classes) M :=
    ⟨h.types, fun f hf => ⟨List.mem_append_left _ hf, n1 f hf⟩, fun f hf => n2 f (List.mem_append_left _ hf), fun {t d k} hd hs hk => by
      obtain ⟨⟨k', fs⟩, hm, rfl⟩ := List.mem_map.1 hk
      obtain ⟨c, e, _, _, _, hu⟩ := ok hd (f := W.ctor d k') (fs := fs) (by simp only [classesOf, hs]; exact List.mem_map_of_mem (f := fun p : String × List (String × Ty) => (W.ctor d p.1, p.2)) hm)
      exact ⟨(hu hs).2, c, e, (hu hs).1⟩⟩
  have two : ∀ {n p q a b}, rtOk M.classes n p q = true → p ≠ q → held a = some a → held b = some b → Gives (make · M n [a, b]) (.data n [(p, a), (q, b)]) := fun {n p q a b} h2 ne ha hb => by
    unfold rtOk at h2; rw [findC_eq] at h2; split at h2
    · rename_i c hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h2
      obtain ⟨⟨hp, hi⟩, hk⟩ := h2
      have hi := idsOf_eq hi
      have := make_ok (M := M) (vs := [a, b]) (us := [a, b]) hf (by rw [hp]; rfl) (by rw [hp, hi]; exact evl_cons (ev_var look_cons_eq ha) nofun (evl_cons (ev_var ((look_cons_ne ne.symm).trans look_cons_eq) hb) nofun evl_nil)) (by rw [hk]; exact ss_nil)
      rw [hi] at this; exact this
    · cases h2
  refine { E with classes := fun {t f fs js vs} hcl hv => ?_, cons := fun ha hb => two hc.2.1 (by decide) ha hb, pair := fun ha hb => two hc.2.2 (by decide) ha hb }
  obtain ⟨_, d, hd, _, hm⟩ := class_in hcl
  obtain ⟨c, e, hp, hi, hk, _⟩ := ok hd hm
  have hns : (fs.map (W.field ·.1)).Nodup := by
    cases hcl with
    | struct hd _ hc => exact ((W.fine h.types hd).names _ _ (by rw [hc]; exact .head _)).2.1
    | boxed hd _ hc => exact ((W.fine h.types hd).names _ _ (by rw [hc]; exact .tail _ (.head _))).2.1
    | union hd _ hc => exact ((W.fine h.types hd).names _ _ (lookup_mem hc)).2.1
  have hl : (fs.map (W.field ·.1)).length = vs.length := by have := SameL.length hv; simp only [List.length_map] at this ⊢; omega
  have i1 : c.inits.map (·.1) = fs.map (W.field ·.1) := by rw [hi, List.map_map]; exact List.map_id _
  have i2 : c.inits.map (·.2) = (fs.map (W.field ·.1)).map X.id := by rw [hi, List.map_map]; rfl
  have held : ∀ p v, (p, v) ∈ (fs.map (W.field ·.1)).zip vs → Dyn.held v = some v := fun p v hm => sameL_held hv v (List.of_mem_zip hm).2
  have := make_ok (M := M) (vs := vs) (us := vs) e (by rw [hp]; exact hl) (by rw [hp, i2]; exact ids_give hl fun p v hm => ⟨at_zip hns hm, held p v hm⟩)
    (checks_pass (bad := badArg W false) (ps := ((fs.map (W.field ·.1)).map (X.mem (.id "self") ·)).zip (fs.map (·.2))) (fun x t q hm hq => ?_) hk)
  · rw [i1] at this; exact this
  · obtain ⟨p, v, w, rfl, h1, h2⟩ := fields_same hv hm
    have fr : Free [("self", Val.data f ((c.inits.map (·.1)).zip vs))] := fun g hg => by rw [look_cons_ne (by rintro rfl; revert hg; decide)]; rfl
    exact arg_ok E hq fr (self_field (by rw [i1]; exact at_zip hns h1)) h2

/-! ## The theorem -/

theorem whole_java : Whole where
  cons := fun h => by simpa [isData, isDataF, Hold.cons, Model.cons] using h
  pair := fun {vs} h => by
    unfold Hold.pair javaHold Model.pair at h; dsimp only at h; split at h
    · simpa [isData, isDataF, isDataL] using h
    · exact h
theorem bad_arg (h : Known' W M.fns M.classes) : BadOk W M (badArg W true) (fun σ => Free σ) := fun hq hc hx hv => arg_ok (env_ok h).toEnv0 hq hc hx hv
/-- How Java holds values, where names are as `W` says. -/
abbrev holds (W : Dyn.W) : Holds Val := Dyn.Tree.holds W
omit [JHost] in
theorem text_ok [J0 : JHost] [O : Oracle] {C : ToJS.Cfg} {P : Prog} {cx : Unit' → String → Cx} {files} {W : Dyn.W} {fns : List Fun} {cs : List Cls} {h : Nat → List Val → Option Val} (hT : C.TypesOK) (hh : HostFns C.D (holds W) h)
    (hJ : (ToJS.toJS C P).isSome = true) (hW : W.okTypes = true) (hN : (taken fns cs).Nodup) (hD : classesOk W cs = true)
    (hB : ∀ u ∈ files, ∀ f, varsOk u.no (cx u f).vars = true → Base (W.names u.fns) (· ∈ taken fns cs) (cx u f)) (hC : ∀ u f, (cx u f).sigs = W.sigs) (hM : W.fns ∈ files.map (·.fns))
    (H : ∀ p ∈ P, fnWritten C (fnAgrees wr how (badArg W true) cx fns) files p = true)
    {f g ps b ts r vs v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, r)) (hv : Ev P (ps.zip vs) b v) :
    ∀ us, AreHeld C.D (holds W) ts vs us → ∃ u, IsHeld C.D (holds W) r v u ∧ Gives (Dyn.call · ⟨fns, cs, h⟩ g us) u :=
  have hK : Known' W fns cs := ⟨hW, hN, hD⟩
  text_of (M := ⟨fns, cs, h⟩) (Ok := fun σ => Free σ) (@javaOK) hT hh hJ hW whole_java hB hC hM (by
      have := hN; rw [taken, List.nodup_append, List.nodup_append] at this; exact this.2.1.1)
    (fun f hf => List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hf))) (bad_arg (M := ⟨fns, cs, h⟩) hK) (fun σ h' => clear_free (M := ⟨fns, cs, h⟩) h')
    (fun fs K a b => let E := env_ok (M := ⟨fns, cs, h⟩) (hK.at fs); ⟨laws E a b, how_ok E (laws E a b)⟩) H hf hS hg hsig hv
omit [JHost] in
/-- What the method `t` gives, `f`, which checks what it is given and calls it, gives. -/
theorem wrapped_ok [J0 : JHost] {D : Types} {W : Dyn.W} {fns : List Fun} {cs : List Cls} {h : Nat → List Val → Option Val} (hW : W.okTypes = true) (hN : (taken fns cs).Nodup) (hD : classesOk W cs = true)
    {ts r vs v f t} (hw : isWrapper (badArg W true) (taken fns cs) fns f t ts = true)
    (H : ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Dyn.call · ⟨fns, cs, h⟩ t us) u) :
    ∀ us, AreHeld D (holds W) ts vs us → ∃ u, IsHeld D (holds W) r v u ∧ Gives (Dyn.call · ⟨fns, cs, h⟩ f us) u :=
  wrapped_of (M := ⟨fns, cs, h⟩) (Ok := fun σ => Free σ) (bad_arg (M := ⟨fns, cs, h⟩) ⟨hW, hN, hD⟩) (fun σ h' => clear_free (M := ⟨fns, cs, h⟩) h')
    (fun f hf => List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hf))) (fun h => withFn_none h) hw H
end Leanto.Backend.Java.Tree
