import Correctness.Eval.MapsOkMap
import Correctness.Eval.MapsOkTree

/-!
# The arm tactics for `MapsOk` (`mo_leaf`, `mo_fast`)

A primitive's arm, reduced to its `do` block (`dsimp only [evalPrimArms]`), is
closed without search: `mo_leaf` when every result is a scalar (each bind's
result ignored); otherwise `mo_fast`, which takes each bind by the one lemma
for its helper (the argument's `MapsOk` from the context), the closure calls
by `hG`, the loops by their lemmas, and the result by `mo_res`: a hypothesis,
the lemma of the one operation that built it, `simp_all`, or `grind` with
membership facts. Each step either applies or fails at once, so an arm costs
what its proof needs: all five generated files take under two minutes. (An
earlier tactic that searched with `solve_by_elim` and `grind` at every step
took 12-16 minutes a file.) `mo_close` is the closer `MapsOkEval` uses.
-/

namespace Correctness.Eval.MapsOk

open Leanto.IR Leanto.IR.Eval Correctness.Eval

/-- Close `Okay` of the value an arm returns: `simp_all`, then `grind` with membership facts. -/
macro "mo_close" : tactic => `(tactic| first
  | (simp_all; done)
  | (simp_all; grind [mem_zip_left, mem_zip_right, mem_of_mem_filter, mapsOk_getD, mem_of_mem_eraseIdx!,
    List.mem_of_mem_eraseIdx, mem_of_mem_toList, mem_of_mem_eraseIdx!', mapsOk_of_lookup,
    List.mem_of_mem_take, List.mem_of_mem_drop, List.getElem_mem, Array.getElem_mem,
    List.mem_of_getElem?, List.mem_of_find?_eq_some, List.mem_of_mem_head?, List.mem_of_getLast?,
    List.mem_of_mem_tail, ok_values, ok_toList, ok_tvalues, ok_ttoList, key_toVal, ok_get, ok_tget, ok_toList', ok_ttoList']; done)
  | (simp_all; solve_by_elim (maxDepth := 4) [ok_empty, ok_insert, ok_insertIfNew, ok_erase, ok_filter, ok_mapKeyIn, ok_insertNorm, ok_rawAlter,
    ok_rawModify, ok_getD, ok_getElem?, key_toVal, mapsOk_getD, MapsOk.prod, unit,
    ok_values, ok_toList, ok_tempty, ok_tinsert, ok_terase, ok_tfilter, ok_tofList, ok_tget?,
    ok_tgetD, ok_tvalues, ok_ttoList, ok_get, ok_tget, ok_toList', ok_ttoList', ok_tofList_unit]; done)
  | (simp_all; intros; subst_vars; simp_all; done)
  | (simp_all; intros; subst_vars; simp_all; grind [mem_zip_left, mem_zip_right, mem_of_mem_filter, mapsOk_getD, mem_of_mem_eraseIdx!,
    List.mem_of_mem_eraseIdx, mem_of_mem_toList, mem_of_mem_eraseIdx!', mapsOk_of_lookup,
    List.mem_of_mem_take, List.mem_of_mem_drop, List.getElem_mem, Array.getElem_mem,
    List.mem_of_getElem?, List.mem_of_find?_eq_some, List.mem_of_mem_head?, List.mem_of_getLast?,
    List.mem_of_mem_tail, ok_values, ok_toList, ok_tvalues, ok_ttoList, key_toVal, ok_get, ok_tget, ok_toList', ok_ttoList']; done)
  | (simp_all; intros; subst_vars; simp_all; solve_by_elim (maxDepth := 4) [ok_empty, ok_insert, ok_insertIfNew, ok_erase, ok_filter, ok_mapKeyIn, ok_insertNorm, ok_rawAlter,
    ok_rawModify, ok_getD, ok_getElem?, key_toVal, mapsOk_getD, MapsOk.prod, unit,
    ok_values, ok_toList, ok_tempty, ok_tinsert, ok_terase, ok_tfilter, ok_tofList, ok_tget?,
    ok_tgetD, ok_tvalues, ok_ttoList, ok_get, ok_tget, ok_toList', ok_ttoList', ok_tofList_unit]; done))

attribute [simp] key_toVal

/-- One step of `mo_leaf`: an arm whose every result is a scalar (`Val.isLeaf`), or a failure: each
bind's result is ignored. Fails, leaving nothing, when that is not enough. -/
macro "mo_leaf_step" : tactic => `(tactic| first
  | exact post_pure (MapsOk.leaf rfl)
  | exact post_failWith _
  | exact post_throw _
  | exact post_refuse _ _
  | refine post_bind_any (fun _ => ?_)
  | split)

/-- `mo_leaf_step` until no goal is left, or fail. -/
macro "mo_leaf" : tactic => `(tactic| ((repeat' mo_leaf_step); done))

/-! ## Results of one shape -/

theorem ok_list_toList_prod {m : Std.HashMap.Raw Key Val} (h : MapsOk (.map m)) :
    MapsOk (.list (m.toList.map fun x => x.1.toVal.prod x.2)) := by
  simp only [list_iff, List.mem_map]
  rintro _ ⟨p, hp, rfl⟩
  exact MapsOk.prod (key_toVal _) (ok_toList h p hp)

theorem ok_list_ttoList_prod {m : Std.TreeMap.Raw Key Val Key.cmp} (h : MapsOk (.tmap m)) :
    MapsOk (.list (m.toList.map fun x => x.1.toVal.prod x.2)) := by
  simp only [list_iff, List.mem_map]
  rintro _ ⟨p, hp, rfl⟩
  exact MapsOk.prod (key_toVal _) (ok_ttoList h p hp)

theorem ok_tofList' {l : List (Key × Val)} (hl : Okay.ok l) :
    MapsOk (.tmap (Std.TreeMap.Raw.ofList l Key.cmp)) :=
  ok_tofList (fun p hp => (hl p hp).2)

theorem ok_list_zip_prod {xs ys : List Val} (hx : ∀ x ∈ xs, MapsOk x) (hy : ∀ y ∈ ys, MapsOk y) :
    MapsOk (.list ((xs.zip ys).map fun x => x.1.prod x.2)) := by
  simp only [list_iff, List.mem_map]
  rintro _ ⟨p, hp, rfl⟩
  exact MapsOk.prod (hx _ (mem_zip_left hp)) (hy _ (mem_zip_right hp))

theorem ok_seq_zipIdx {xs : List Val} (hx : ∀ x ∈ xs, MapsOk x) {b : Bool} {n : Nat} :
    MapsOk (seqVal b ((xs.zipIdx n).map fun x => x.1.prod (.nat x.2))) := by
  simp only [seqVal_iff, List.mem_map]
  rintro _ ⟨p, hp, rfl⟩
  exact MapsOk.prod (hx _ (List.fst_mem_of_mem_zipIdx hp)) (MapsOk.leaf rfl)

theorem ok_yield_insertNorm {s : Std.HashMap.Raw Key Val} {x : Key × Val} (h : Okay.ok s)
    (hx : Okay.ok x) : Okay.ok (ForInStep.yield (insertNorm s x.1 x.2)) :=
  ok_insertNorm h hx.2

/-- Close a goal about an arm's result or a side condition: a hypothesis, a
scalar, the lemma of the one map operation that built it, `simp_all`, or
`grind` with membership facts about the arguments. Fails, leaving nothing,
otherwise. -/
macro "mo_res" : tactic => `(tactic| first
  | exact ‹_›
  | exact MapsOk.leaf rfl
  | exact ok_empty
  | exact ok_tempty
  | exact ok_insert ‹_› ‹_›
  | exact ok_insertIfNew ‹_› ‹_›
  | exact ok_erase ‹_›
  | exact ok_filter ‹_›
  | exact ok_tinsert ‹_› ‹_›
  | exact ok_terase ‹_›
  | exact ok_tfilter ‹_›
  | exact ok_tgetD ‹_› ‹_›
  | exact ok_getD ‹_› ‹_›
  | exact ok_tofList_unit _
  | exact ok_tofList' ‹_›
  | exact ok_tget? ‹_›
  | exact ok_list_toList_prod ‹_›
  | exact ok_list_ttoList_prod ‹_›
  | exact ok_list_zip_prod ‹_› ‹_›
  | exact ok_seq_zipIdx ‹_›
  | exact ok_yield_insertNorm ‹_› ‹_›
  | (simp_all; done)
  | (simp_all <;> grind [mem_zip_left, mem_zip_right, mem_of_mem_filter, mapsOk_getD,
      mem_of_mem_eraseIdx!, List.mem_of_mem_eraseIdx, mem_of_mem_toList, mem_of_mem_eraseIdx!',
      mapsOk_of_lookup, List.mem_of_mem_take, List.mem_of_mem_drop, List.getElem_mem,
      Array.getElem_mem, List.mem_of_getElem?, List.mem_of_find?_eq_some, List.mem_of_mem_head?,
      List.mem_of_getLast?, List.mem_of_mem_tail, ok_values, ok_toList, ok_tvalues, ok_ttoList,
      key_toVal, ok_get, ok_tget, ok_toList', ok_ttoList']; done))

/-- One step of `mo_fast`: each helper that reads an argument by the lemma for
it, with the argument's `MapsOk` taken from the context; closure calls by `h`;
loops by their lemmas; a bind whose result nothing needs, ignored; and the
result, or a side condition, by `mo_res`. -/
macro "mo_fast_step " h:ident : tactic => `(tactic| first
  | exact post_pure (MapsOk.leaf rfl)
  | exact post_failWith _
  | exact post_throw _
  | exact post_refuse _ _
  | exact post_trivial
  | exact post_optOf ‹_›
  | exact post_listOf ‹_›
  | refine post_pure ?_
  | refine post_bind post_trivial (fun _ _ => ?_)
  | refine post_bind (post_listOf ‹_›) (fun _ _ => ?_)
  | refine post_bind (post_arrayOf ‹_›) (fun _ _ => ?_)
  | (refine post_bind (post_seqOf ‹_›) (fun _ hp => ?_);
     simp only [ok_prod, ok_trivial, and_true] at hp)
  | refine post_bind (post_optOf ‹_›) (fun _ _ => ?_)
  | refine post_bind (post_mapOf ‹_›) (fun _ _ => ?_)
  | refine post_bind (post_tmapOf ‹_›) (fun _ _ => ?_)
  | (refine post_bind (post_mapKeyOf ‹_› _) (fun _ hp => ?_);
     simp only [ok_prod, ok_hashMap, ok_trivial, and_true] at hp)
  | refine post_bind ($h _ _ ‹_› ?_) (fun _ _ => ?_)
  | refine post_bind (post_mapM (fun _ _ => ?_) _ ?_) (fun _ _ => ?_)
  | refine post_bind (post_forIn_list (fun _ _ _ _ => ?_) _ _ ?_ ?_) (fun _ _ => ?_)
  | refine post_bind (post_mapIdxGo $h ‹_› _ _ ?_) (fun _ _ => ?_)
  | refine post_bind (post_mergeSortM' _ _ ?_) (fun _ _ => ?_)
  | refine post_foldlM (fun _ _ _ _ => ?_) _ _ ?_ ?_
  | refine post_foldrM (fun _ _ _ _ => ?_) _ _ ?_ ?_
  | refine post_tryCatch ?_ (fun _ => ?_)
  | split
  | refine post_bind_any (fun _ => ?_)
  | mo_res)

/-- `mo_fast_step` as long as it applies. -/
macro "mo_fast " h:ident : tactic => `(tactic| repeat' mo_fast_step $h)

end Correctness.Eval.MapsOk
