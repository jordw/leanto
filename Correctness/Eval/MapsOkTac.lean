import Correctness.Eval.MapsOkMap
import Correctness.Eval.MapsOkTree

/-!
# The arm tactic for `MapsOk` (`mo_go`)

`mo_go hG` closes a `Post` goal for one primitive arm after the arm has been
reduced to its `do` block (`unfold evalPrimArms; dsimp only`): binds, `match`
and `if` splits, the helpers that read a value, the closure calls (`hG`), the
loops, and the value an arm returns (`simp_all`, then `grind` with membership
facts).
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

/-- The arm tactic (see the module comment). `h` is the closure hypothesis. -/
macro "mo_go " h:ident : tactic => `(tactic| repeat' first
  | exact post_trivial
  | (apply post_of_all; intro; simp; done)
  | exact post_throw _
  | exact post_failWith _
  | exact post_refuse _ _
  | (apply post_pure; mo_close; done)
  | (apply post_listOf; simp_all; done)
  | (apply post_arrayOf; simp_all; done)
  | (apply post_seqOf; simp_all; done)
  | (apply post_optOf; simp_all; done)
  | (apply post_mapOf; simp_all; done)
  | (apply post_mapKeyOf; simp_all; done)
  | (apply post_tmapOf; simp_all; done)
  | (apply $h <;> simp_all; done)
  | (refine post_mapIdxGo $h (by simp_all) _ _ (by mo_close))
  | (refine post_mergeSortM' _ _ (by mo_close))
  | (refine post_mapM (fun _ _ => ?_) _ (by mo_close))
  | (refine post_foldlM (fun _ _ _ _ => ?_) _ _ (by mo_close) (by mo_close))
  | (refine post_foldrM (fun _ _ _ _ => ?_) _ _ (by mo_close) (by mo_close))
  | (refine post_forIn_list (fun _ _ _ _ => ?_) _ _ (by mo_close) (by mo_close))
  | (refine post_bind ?_ (fun _ _ => ?_))
  | (intros; split))

end Correctness.Eval.MapsOk
