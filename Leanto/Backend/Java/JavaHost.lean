import Leanto.Backend.Dyn.Says
import Leanto.Backend.Java.JavaChecks
import Leanto.Backend.Java.JavaRt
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
/-- The class that Java casts to, of a `Boolean` or of a record. -/
def classed (W : W) (t : Ty) : Option String :=
  if t = boolTy then some "Boolean" else (W.data t).bind fun d => if d.shape = .struct then some d.base else none
/-- `((C) (Object) e)` -/
def casted (c : String) (e : X) : X := .cast c (.cast "Object" e)
/-- The checks of `e`, seen as of its class. -/
def castBad (W : W) (I : Data → List String) (deep : Bool) (e : X) (t : Ty) (q : X) : Option String → Bool
  | some c => isBad (bad W I 100 eachs deep false (casted c e) t) q || isBad (bad W I 100 eachs deep true (casted c e) t) q
  | none => false
/-- The check of the elements of an array, each seen as of its class. -/
def elemsBad (W : W) (I : Data → List String) (e : X) (q : X) (u : Ty) : Option String → Bool
  | some c => match orAll (bad W I 100 eachs.tail true true (casted c (.id "each")) u) with
    | some p => sameX (rt "badArray" [e, .obj "lambda" [("each", p)]]) q
    | none => false
  | none => false
/-- What is done with an argument, or with a record's field, before it is used: its check, where a field may be of one of the record's
type parameters; what Java does with one that is declared a number or a boolean; and a list of the host's is made an array. -/
def badArg (W : W) (I : Data → List String) (deep : Bool) (e : X) (t : Ty) : S → Bool
  | .ifS q _ [] => isBad (bad W I 100 eachs deep false e t) q || isBad (bad W I 100 eachs deep true e t) q || isBad (bad W I 100 eachs false false e t) q ||
    castBad W I deep e t q (boxOf W t) || castBad W I deep e t q (classed W t) ||
    match t with | .arr u => elemsBad W I e q u ((boxOf W u).or (classed W u)) | _ => false
  | .run q => (match prim t with | some (p, _) => sameX q (.call (.id p) [e]) | none => false) || (match t with | .arr _ => sameX q (.call (.id "Rt.Array.copyOf") [e]) | _ => false)
  | _ => false
/-- That of a record's field. -/
def badField (W : W) (e : X) (t : Ty) (s : S) : Bool := badArg W Data.made false e t s || badArg W Data.made true e t s
theorem isBad_eq {qs : List X} {q} (h : isBad qs q = true) : orAll qs = some q := by unfold isBad at h; split at h; rename_i h'; rw [sameX_eq h] at h'; exact h'; cases h

/-! ## The records -/

/-- Those of Rt.java, read from it. -/
def rtClasses : List Cls := Rt.classes
/-- The record that a file has for these fields of the type `d` keeps what it is given, is of the type's interface, and its checks are those
of the fields' types. -/
def classOk (W : W) (cs : List Cls) (d : Data) (f : String) (fs : List (String × Ty)) : Bool := match findC cs f with
  | none => false
  | some c => let ns := fs.map (W.field ·.1)
    decide (c.params = ns) && idsOf c.inits ns && c.checks.all (isCheck (badField W) ((ns.map (X.mem (.id "self") ·)).zip (fs.map (·.2)))) &&
      (if d.shape = .union then decide (c.kinds = [d.base]) && !Names.same f d.base else true)
/-- A record of Rt.java that the model knows is what it has of it. -/
def rtOk (cs : List Cls) (n a b : String) : Bool := match findC cs n with
  | some c => decide (c.params = [a, b]) && idsOf c.inits [a, b] && c.checks.isEmpty | none => false
def classesOk (W : W) (cs : List Cls) : Bool :=
  (W.types.list.all fun (_, d) => (classesOf W d).all fun (f, fs) => classOk W cs d f fs) && (rtOk cs "Rt.List" "head" "tail" && rtOk cs "Rt.Pair" "first" "second")
/-- What isn't a variable: what Java and Rt.java have, and the files' methods and classes. -/
abbrev taken := Dyn.Tree.taken builtins
/-- What a file says of itself. -/
abbrev Known' := Dyn.Tree.Known' builtins classesOk

variable [JHost] {W : W} {M : Module}
omit [JHost] in
theorem classed_is (hW : W.okTypes = true) {t w v c} (h : classed W t = some c) (hv : Same W t w v) : Model.cast c v = some v := by
  unfold classed at h; split at h
  · rename_i e; cases h; obtain ⟨b, _, rfl⟩ := same_bool hW (e ▸ hv); rfl
  · obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> cases h
    rename_i hs
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := same_struct hW hv hd hs
    exact cast_cls

omit [JHost] in
theorem arg_ok {R I} (hE : Env0 W R M) {deep e t s} {σ : Dyn.Env} {w v} (h : badArg W I deep e t s = true) (hc : Free σ) (hx : Evals M σ e v) (hv : Same W t w v) : Gives (stmt · M σ s) (.next σ) := by
  have args : EvalsL M σ [e] [v] := evl_cons hx (not_dots hx) evl_nil
  have no : ∀ {deep box x q}, Evals M σ x v → isBad (bad W I 100 eachs deep box x t) q = true → Evals M σ q (.bool false) := fun hx hq =>
    all_no (isBad_eq hq) (bad_no hE (fun _ h => h) hc hx hv)
  unfold badArg at h; split at h
  · refine check_if ?_
    simp only [Bool.or_eq_true] at h
    have seen : ∀ {deep q c}, (∀ b, c = some b → Model.cast b v = some v) → castBad W I deep e t q c = true → Evals M σ q (.bool false) := by
      intro deep q c hc' h
      unfold castBad at h; split at h
      · rename_i b
        have hx' : Evals M σ (casted b e) v := ev_cast (ev_cast hx (w := v) (cast_object v)) (hc' b rfl)
        rcases Bool.or_eq_true_iff.1 h with h | h <;> exact no hx' h
      · cases h
    rcases h with ((((h | h) | h) | h) | h) | h
    · exact no hx h
    · exact no hx h
    · exact no hx h
    · exact seen (fun b hb => box_is hE.types hb hv) h
    · exact seen (fun b hb => classed_is hE.types hb hv) h
    · split at h
      · rename_i u
        unfold elemsBad at h; split at h
        · rename_i c hcl
          split at h
          case h_2 => cases h
          rename_i p hp
          rw [← sameX_eq h]
          obtain ⟨js, vs, _, rfl, sv⟩ := same_arr hv
          refine ev_with hx (show Dy.parts ("Rt." ++ "badArray") (.tup vs) = some vs from rfl)
            (maps_all (f := fun _ => .bool false) fun a ha => ?_) (show (bools? _).bind _ = _ by rw [no_any, Option.bind_some]; simp only [no_any']; rfl)
          obtain ⟨_, s⟩ := alls_mem sv a ha
          have cast : Model.cast c a = some a := by
            rcases Option.or_eq_some_iff.1 hcl with h | ⟨_, h⟩
            · exact box_is hE.types h s
            · exact classed_is hE.types h s
          have each : Evals M (("each", a) :: σ) (casted c (.id "each")) a :=
            ev_cast (ev_cast (ev_var look_cons_eq (same_held s)) (w := a) (cast_object a)) cast
          exact all_no hp (bad_no hE (fun _ h => List.mem_of_mem_tail h) (free_each (by decide) hc) each s)
        · cases h
      · cases h
  · simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i p b hp; rw [sameX_eq h]
        unfold prim at hp; split at hp <;> cases hp
        · obtain ⟨_, _, _, rfl⟩ := same_u hv; exact st_run (hE.call hc (by decide) args rfl)
        · obtain ⟨_, _, _, rfl⟩ := same_chr hv; exact st_run (hE.call hc (by decide) args rfl)
        · obtain ⟨_, _, rfl⟩ := same_bool hE.types hv; exact st_run (hE.call hc (by decide) args rfl)
      · cases h
    · split at h
      · rw [sameX_eq h]
        obtain ⟨_, _, _, rfl, _⟩ := same_arr hv; exact st_run (hE.call hc (by decide) args rfl)
      · cases h
  · cases h
omit [JHost] in
theorem classes_again {cs} (h : classesOk W cs = true) (fs) : classesOk (W.names fs) cs = true := by
  have e : ∀ I n ys deep box x t, bad (W.names fs) I n ys deep box x t = bad W I n ys deep box x t := by
    intro I n
    induction n generalizing I with
    | zero => intros; rfl
    | succ n ih =>
      intro ys deep box x t
      have : ∀ I ys, bad (W.names fs) I n ys true true = bad W I n ys true true := fun _ _ => by funext x t; exact ih _ _ _ _ _ _
      have node : isNode (W.names fs) = isNode W := rfl
      have fb : ∀ I, fieldsBad (W.names fs) I = fieldsBad W I := fun _ => rfl
      unfold bad; simp only [ih, this, node, fb]; rfl
  have c : castBad (W.names fs) = castBad W := by funext I deep x t q c; unfold castBad; cases c <;> simp only [e]
  have el : elemsBad (W.names fs) = elemsBad W := by funext I x q u c; unfold elemsBad; cases c <;> simp only [e]
  have e' : badArg (W.names fs) = badArg W := by funext I deep x t s; unfold badArg; rw [c, el]; simp only [e]; rfl
  unfold classesOk classOk badField at h ⊢; rw [e']; exact h
omit [JHost] in
theorem env_ok (h : Known' W M.fns M.classes) : Env' W (· ∈ taken M.fns M.classes) M := by
  have hc := h.classes
  simp only [classesOk, Bool.and_eq_true, List.all_eq_true] at hc
  have ok : ∀ {t d f fs}, W.data t = some d → (f, fs) ∈ classesOf W d → ∃ c, M.cls f = some c ∧ c.params = fs.map (W.field ·.1) ∧ c.inits = (fs.map (W.field ·.1)).map (fun f => (f, X.id f)) ∧
      c.checks.all (isCheck (badField W) (((fs.map (W.field ·.1)).map (X.mem (.id "self") ·)).zip (fs.map (·.2)))) = true ∧ (d.shape = .union → c.kinds = [d.base] ∧ f ≠ d.base) := fun {t d f fs} hd hm => by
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
    ⟨h.builtin, fun {t d k} hd hs hk => by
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
  have hns := class_names h.types hcl
  have hl : (fs.map (W.field ·.1)).length = vs.length := by have := SameL.length hv; simp only [List.length_map] at this ⊢; omega
  have i1 : c.inits.map (·.1) = fs.map (W.field ·.1) := by rw [hi, List.map_map]; exact List.map_id _
  have i2 : c.inits.map (·.2) = (fs.map (W.field ·.1)).map X.id := by rw [hi, List.map_map]; rfl
  have held : ∀ p v, (p, v) ∈ (fs.map (W.field ·.1)).zip vs → Dyn.held v = some v := fun p v hm => sameL_held hv v (List.of_mem_zip hm).2
  have := make_ok (M := M) (vs := vs) (us := vs) e (by rw [hp]; exact hl) (by rw [hp, i2]; exact ids_give hl fun p v hm => ⟨at_zip hns hm, held p v hm⟩)
    (checks_pass (bad := badField W) (ps := ((fs.map (W.field ·.1)).map (X.mem (.id "self") ·)).zip (fs.map (·.2))) (fun x t q hm hq => ?_) hk)
  · rw [i1] at this; exact this
  · obtain ⟨p, v, w, rfl, h1, h2⟩ := fields_same hv hm
    have fr : Free [("self", Val.data f ((c.inits.map (·.1)).zip vs))] := fun g hg => by rw [look_cons_ne (by rintro rfl; revert hg; decide)]; rfl
    rcases Bool.or_eq_true_iff.1 hq with hq | hq <;> exact arg_ok E hq fr (self_field (by rw [i1]; exact at_zip hns h1)) h2

/-! ## The theorem -/

omit [JHost] in
theorem whole_java : Whole where
  cons := fun h => by simpa [isData, isDataF, Hold.cons, Model.cons] using h
  pair := fun {vs} h => by
    unfold Hold.pair javaHold Model.pair at h; dsimp only at h; split at h
    · simpa [isData, isDataF, isDataL] using h
    · exact h
omit [JHost] in
theorem bad_arg (h : Known' W M.fns M.classes) : BadOk W M (badArg W Data.inside true) Free := fun hq hc hx hv => arg_ok (env_ok h).toEnv0 hq hc hx hv
/-- How Java holds values, where names are as `W` says. -/
abbrev holds (W : Dyn.W) : Holds Val := Dyn.Tree.holds W
omit [JHost] in
theorem says : Says builtins classesOk (badArg · Data.inside true) wr how where
  lang := javaOK
  whole := whole_java
  again := classes_again
  checks := bad_arg
  ready h a b := let E := env_ok h; ⟨laws E a b, how_ok E (laws E a b)⟩
omit [JHost] in
theorem text_ok : type_of% (@Says.text_ok _ _ _ _ _ _ _ _ says) := @Says.text_ok _ _ _ _ _ _ _ _ says
omit [JHost] in
theorem wrapped_ok : type_of% (@Says.wrapped_ok _ _ _ _ _ _ _ _ says) := @Says.wrapped_ok _ _ _ _ _ _ _ _ says
end Leanto.Backend.Java.Tree
