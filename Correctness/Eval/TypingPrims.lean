import Correctness.Eval.TypingMap
import Correctness.Eval.Combinators

/-!
# Every primitive keeps `HasTy` (part (a), tree maps aside)

`evalPrimArms_hasTy`: a primitive whose signature is a rule of `Sig`
(Leanto/IR/Typing.lean), on operands of the rule's types, returns a value of
its result type, given that the closures it calls do (`ApOk`). An operand is
`ArgTy`: a value of its type, or a numeral at a fixed width's operand (which
`literalsAs` re-kinds). A map operand is well formed (`TopWF`) and every
`HashMap` in the rule is keyed by a covered type (`mapKeysOk`, which the check
asks for). The tree map rules are not covered yet: the theorem takes
`tmapLike op = false`.

The rules are stated without type parameters' instantiation: `Sig.subst`
(below) gives the rule at the instantiated types, which is what (b) uses.
-/

namespace Correctness.Eval.Typing

open Leanto.IR Leanto.IR.Eval Leanto.IR.Typing Correctness.Eval

/-- Whether a primitive is a fixed-width one (whose numeral operands
`literalsAs` re-kinds). -/
def _root_.Leanto.IR.Prim.isFixedWidth : Prim → Bool
  | .uint .. | .sint .. => true
  | _ => false

/-- A numeral operand of a fixed-width primitive, at its width. -/
def IsLit (op : Prim) (t : Ty) (v : Val) : Prop :=
  ∃ n, v = .nat n ∧ ((∃ b o, op = .uint b o ∧ t = .uint b) ∨ (∃ b o, op = .sint b o ∧ t = .sint b))

/-- An operand of type `t`: a value of it, or a numeral the primitive re-kinds. -/
def ArgTy (E : Typing.Env) (op : Prim) (t : Ty) (v : Val) : Prop :=
  HasTy E v t ∨ IsLit op t v

/-- The tree map and tree set primitives (not covered here yet: `Key.cmp` is
not transitive across key kinds, so `Std.TreeMap`'s lemmas do not apply). -/
def tmapLike : Prim → Bool
  | .tmap _ => true
  | _ => false

theorem keyOk_of {ts : List Ty} {k v : Ty} (h : mapKeysOk ts = true) (hm : Ty.map k v ∈ ts) :
    keyTy k = true := by
  have := List.all_eq_true.1 h _ hm
  simpa using this

variable {L : Program → Prop} {E : Typing.Env} {ap : Val → List Val → EvalM Val}

theorem ArgTy.poly {op : Prim} {t : Ty} {v : Val} (h : ArgTy E op t v) (hop : op.isFixedWidth = false) :
    HasTy E v t := by
  rcases h with h | ⟨_, _, ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩⟩
  · exact h
  · cases hop
  · cases hop

theorem fixedSig_not_fixedWidth {op : Prim} {p : List Ty × Ty} (h : fixedSig op = some p) :
    op.isFixedWidth = false := by
  cases op <;> first | rfl | cases h

/-! ## Operand lists of a given length -/

section
variable {R : Ty → Val → Prop}

theorem All2.inv0 {vs : List Val} (h : All2 R [] vs) : vs = [] := All2.nil_inv h

theorem All2.inv1 {t0 : Ty} {vs : List Val} (h : All2 R [t0] vs) : ∃ x0, vs = [x0] ∧ R t0 x0 := by
  obtain ⟨x0, _, rfl, h0, h⟩ := All2.cons_inv h
  obtain rfl := All2.nil_inv h
  exact ⟨x0, rfl, h0⟩

theorem All2.inv2 {t0 t1 : Ty} {vs : List Val} (h : All2 R [t0, t1] vs) :
    ∃ x0 x1, vs = [x0, x1] ∧ R t0 x0 ∧ R t1 x1 := by
  obtain ⟨x0, _, rfl, h0, h⟩ := All2.cons_inv h
  obtain ⟨x1, rfl, h1⟩ := All2.inv1 h
  exact ⟨x0, x1, rfl, h0, h1⟩

theorem All2.inv3 {t0 t1 t2 : Ty} {vs : List Val} (h : All2 R [t0, t1, t2] vs) :
    ∃ x0 x1 x2, vs = [x0, x1, x2] ∧ R t0 x0 ∧ R t1 x1 ∧ R t2 x2 := by
  obtain ⟨x0, _, rfl, h0, h⟩ := All2.cons_inv h
  obtain ⟨x1, x2, rfl, h1, h2⟩ := All2.inv2 h
  exact ⟨x0, x1, x2, rfl, h0, h1, h2⟩

theorem All2.inv4 {t0 t1 t2 t3 : Ty} {vs : List Val} (h : All2 R [t0, t1, t2, t3] vs) :
    ∃ x0 x1 x2 x3, vs = [x0, x1, x2, x3] ∧ R t0 x0 ∧ R t1 x1 ∧ R t2 x2 ∧ R t3 x3 := by
  obtain ⟨x0, _, rfl, h0, h⟩ := All2.cons_inv h
  obtain ⟨x1, x2, x3, rfl, h1, h2, h3⟩ := All2.inv3 h
  exact ⟨x0, x1, x2, x3, rfl, h0, h1, h2, h3⟩

theorem All2.inv5 {t0 t1 t2 t3 t4 : Ty} {vs : List Val} (h : All2 R [t0, t1, t2, t3, t4] vs) :
    ∃ x0 x1 x2 x3 x4, vs = [x0, x1, x2, x3, x4] ∧ R t0 x0 ∧ R t1 x1 ∧ R t2 x2 ∧ R t3 x3 ∧ R t4 x4 := by
  obtain ⟨x0, _, rfl, h0, h⟩ := All2.cons_inv h
  obtain ⟨x1, x2, x3, x4, rfl, h1, h2, h3, h4⟩ := All2.inv4 h
  exact ⟨x0, x1, x2, x3, x4, rfl, h0, h1, h2, h3, h4⟩

end

/-! ## `xs[i]!`: the `Inhabited` dictionary's `default` -/

theorem inhabited_fields (h : E.inhabitedOk = true) (a : Ty) (c : String) :
    ctorFields E (.named ``Inhabited [a]) c = some [("default", a)] := by
  unfold Env.inhabitedOk at h
  unfold ctorFields
  split at h
  · rename_i n p f ht
    split at h
    · rename_i q hq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hn, rfl⟩ := h
      simp only [ht, List.map, List.zip, List.zipWith, hq, hn, Ty.subst, List.lookup, BEq.rfl,
        Option.getD_some, List.length_singleton, beq_self_eq_true, ↓reduceIte]
    · cases h
  · cases h

theorem ar_list_get_bang {k : SeqK} {a : Ty} (inst xs i : Val) (hinh : E.inhabitedOk = true)
    (hd : HasTy E inst (.named ``Inhabited [a])) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_get_bang [inst, xs, i]) (fun v => HasTy E v a) := by
  refine post_bind (post_seqOf_ty h) fun r hr => post_bind_any fun n => ?_
  split
  · rename_i heq; exact post_pure (hr.1 _ (List.mem_of_getElem? heq))
  · split
    · rename_i fs
      split
      · rename_i d hdf
        cases hd with
        | rec_ hc _ hfs =>
          rw [inhabited_fields hinh] at hc
          cases hc
          exact post_pure (hfs ("default", a) (List.mem_singleton_self _) d hdf)
      · exact post_failWith _
    · exact post_failWith _

/-! ## The theorem -/

/-- **Part (a)**, tree maps aside: a primitive whose signature is a rule of `Sig`,
on operands of the rule's types, returns a value of its result type, given
that the closures it calls return values of their result types. -/
theorem evalPrimArms_hasTy {op : Prim} {ts : List Ty} {r : Ty} (hs : Sig op ts r)
    (hm : tmapLike op = false) (hkeys : mapKeysOk (r :: ts) = true) (hinh : E.inhabitedOk = true)
    (hap : ApOk L E ap) (args : List Val) (hargs : All2 (ArgTy E op) ts args) (hw : ∀ x ∈ args, TopWF x) :
    Post L (evalPrimArms ap op args) (fun v => HasTy E v r) := by
  cases hs with
  | fixed h =>
    exact arm_fixed_ty (fun _ hv => hv.poly (fixedSig_not_fixedWidth h)) h ap args hargs
  | uint h => exact arm_uint_ty h ap args
  | sint h => exact arm_sint_ty h ap args
  | panic =>
    obtain ⟨x0, x1, rfl, _, h1⟩ := hargs.inv2
    exact ar_panic _ x0 x1 (h1.poly rfl)
  | panicUnless =>
    obtain ⟨x0, x1, x2, rfl, _, _, h2⟩ := hargs.inv3
    exact ar_panic_unless _ x0 x1 x2 (h2.poly rfl)
  | enumEq =>
    obtain ⟨x0, x1, rfl, _, _⟩ := hargs.inv2
    exact ar_enum_eq x0 x1
  | listDone =>
    obtain ⟨x0, x1, rfl, _, _⟩ := hargs.inv2
    exact ar_list_done x0 x1
  | listAt =>
    obtain ⟨x0, x1, rfl, h0, _⟩ := hargs.inv2
    exact ar_list_at x0 x1 (h0.poly rfl)
  | listNil =>
    obtain ⟨rfl⟩ := hargs.inv0
    exact ar_list_nil _
  | listCons =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_list_cons x0 x1 (h0.poly rfl) (h1.poly rfl)
  | listLength =>
    obtain ⟨x0, rfl, _⟩ := hargs.inv1
    exact ar_list_length x0
  | listIsEmpty =>
    obtain ⟨x0, rfl, _⟩ := hargs.inv1
    exact ar_list_is_empty x0
  | listReverse =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_list_reverse x0 (h0.poly rfl)
  | listAppend =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_list_append x0 x1 (h0.poly rfl) (h1.poly rfl)
  | listHead =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_list_head x0 (h0.poly rfl)
  | listHeadBoxed =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_list_head_boxed x0 (h0.poly rfl)
  | listLast =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_list_last x0 (h0.poly rfl)
  | listLastBoxed =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_list_last_boxed x0 (h0.poly rfl)
  | listHeadD =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_list_head_d x0 x1 (h0.poly rfl) (h1.poly rfl)
  | listGetBang =>
    obtain ⟨x0, x1, x2, rfl, h0, h1, _⟩ := hargs.inv3
    exact ar_list_get_bang x0 x1 x2 hinh (h0.poly rfl) (h1.poly rfl)
  | listTake =>
    obtain ⟨x0, x1, rfl, _, h1⟩ := hargs.inv2
    exact ar_list_take x0 x1 (h1.poly rfl)
  | listDropn =>
    obtain ⟨x0, x1, rfl, _, h1⟩ := hargs.inv2
    exact ar_list_dropn x0 x1 (h1.poly rfl)
  | listReplicate =>
    obtain ⟨x0, x1, rfl, _, h1⟩ := hargs.inv2
    exact ar_list_replicate x0 x1 (h1.poly rfl)
  | listZip =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_list_zip x0 x1 (h0.poly rfl) (h1.poly rfl)
  | listZipIdx =>
    obtain ⟨x0, x1, rfl, h0, _⟩ := hargs.inv2
    exact ar_list_zip_idx x0 x1 (h0.poly rfl)
  | listEraseIdx =>
    obtain ⟨x0, x1, rfl, h0, _⟩ := hargs.inv2
    exact ar_list_erase_idx x0 x1 (h0.poly rfl)
  | listContains =>
    obtain ⟨x0, x1, rfl, _, _⟩ := hargs.inv2
    exact ar_list_contains x0 x1
  | listElem =>
    obtain ⟨x0, x1, rfl, _, _⟩ := hargs.inv2
    exact ar_list_elem x0 x1
  | listSumNat =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_list_sum_nat x0 (h0.poly rfl)
  | listMap =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_list_map x0 x1 hap (h0.poly rfl) (h1.poly rfl)
  | listMapIdx =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_list_map_idx x0 x1 hap (h0.poly rfl) (h1.poly rfl)
  | listFilter =>
    obtain ⟨x0, x1, rfl, _, h1⟩ := hargs.inv2
    exact ar_list_filter x0 x1 (h1.poly rfl)
  | listFilterMap =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_list_filter_map x0 x1 hap (h0.poly rfl) (h1.poly rfl)
  | listFilterMapBoxed =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_list_filter_map_boxed x0 x1 hap (h0.poly rfl) (h1.poly rfl)
  | listFoldl =>
    obtain ⟨x0, x1, x2, rfl, h0, h1, h2⟩ := hargs.inv3
    exact ar_list_foldl x0 x1 x2 hap (h0.poly rfl) (h1.poly rfl) (h2.poly rfl)
  | listFoldr =>
    obtain ⟨x0, x1, x2, rfl, h0, h1, h2⟩ := hargs.inv3
    exact ar_list_foldr x0 x1 x2 hap (h0.poly rfl) (h1.poly rfl) (h2.poly rfl)
  | listAll =>
    obtain ⟨x0, x1, rfl, _, _⟩ := hargs.inv2
    exact ar_list_all x0 x1
  | listAny =>
    obtain ⟨x0, x1, rfl, _, _⟩ := hargs.inv2
    exact ar_list_any x0 x1
  | listFind =>
    obtain ⟨x0, x1, rfl, _, h1⟩ := hargs.inv2
    exact ar_list_find x0 x1 (h1.poly rfl)
  | listFindBoxed =>
    obtain ⟨x0, x1, rfl, _, h1⟩ := hargs.inv2
    exact ar_list_find_boxed x0 x1 (h1.poly rfl)
  | listPartition =>
    obtain ⟨x0, x1, rfl, _, h1⟩ := hargs.inv2
    exact ar_list_partition x0 x1 (h1.poly rfl)
  | listZipWith =>
    obtain ⟨x0, x1, x2, rfl, h0, h1, h2⟩ := hargs.inv3
    exact ar_list_zip_with x0 x1 x2 hap (h0.poly rfl) (h1.poly rfl) (h2.poly rfl)
  | listMergeSort =>
    obtain ⟨x0, x1, rfl, h0, _⟩ := hargs.inv2
    exact ar_list_merge_sort x0 x1 (h0.poly rfl)
  | optionNone =>
    obtain ⟨rfl⟩ := hargs.inv0
    exact ar_option_none _
  | optionSome =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_option_some x0 (h0.poly rfl)
  | optionSomeBoxed =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_option_some_boxed x0 (h0.poly rfl)
  | optionIsSome =>
    obtain ⟨x0, rfl, _⟩ := hargs.inv1
    exact ar_option_is_some x0
  | optionIsNone =>
    obtain ⟨x0, rfl, _⟩ := hargs.inv1
    exact ar_option_is_none x0
  | optionGetD =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_option_get_d x0 x1 (h0.poly rfl) (h1.poly rfl)
  | optionGetDBoxed =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_option_get_d_boxed x0 x1 (h0.poly rfl) (h1.poly rfl)
  | optionMap =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_option_map x0 x1 hap (h0.poly rfl) (h1.poly rfl)
  | optionMapBoxedBoth =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_option_map_boxed_both x0 x1 hap (h0.poly rfl) (h1.poly rfl)
  | optionMapBoxedIn =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_option_map_boxed_in x0 x1 hap (h0.poly rfl) (h1.poly rfl)
  | optionMapBoxedOut =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_option_map_boxed_out x0 x1 hap (h0.poly rfl) (h1.poly rfl)
  | exceptOk =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_except_ok x0 (h0.poly rfl)
  | exceptError =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_except_error x0 (h0.poly rfl)
  | prodMk =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_prod_mk x0 x1 (h0.poly rfl) (h1.poly rfl)
  | prodFst =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_prod_fst x0 (h0.poly rfl)
  | prodSnd =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_prod_snd x0 (h0.poly rfl)
  | arrayEmpty =>
    obtain ⟨rfl⟩ := hargs.inv0
    exact ar_array_empty _
  | arraySize =>
    obtain ⟨x0, rfl, _⟩ := hargs.inv1
    exact ar_array_size x0
  | arrayPush =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_array_push x0 x1 (h0.poly rfl) (h1.poly rfl)
  | arrayGet =>
    obtain ⟨x0, x1, rfl, h0, _⟩ := hargs.inv2
    exact ar_array_get x0 x1 (h0.poly rfl)
  | arrayGetD =>
    obtain ⟨x0, x1, x2, rfl, h0, _, h2⟩ := hargs.inv3
    exact ar_array_get_d x0 x1 x2 (h0.poly rfl) (h2.poly rfl)
  | arraySet =>
    obtain ⟨x0, x1, x2, rfl, h0, _, h2⟩ := hargs.inv3
    exact ar_array_set x0 x1 x2 (h0.poly rfl) (h2.poly rfl)
  | arrayModify =>
    obtain ⟨x0, x1, x2, rfl, h0, _, h2⟩ := hargs.inv3
    exact ar_array_modify x0 x1 x2 hap (h0.poly rfl) (h2.poly rfl)
  | arrayExtract =>
    obtain ⟨x0, x1, x2, rfl, h0, _, _⟩ := hargs.inv3
    exact ar_array_extract x0 x1 x2 (h0.poly rfl)
  | arrayToList =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_array_to_list x0 (h0.poly rfl)
  | listToArray =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_list_to_array x0 (h0.poly rfl)
  | arrayFoldl =>
    obtain ⟨x0, x1, x2, x3, x4, rfl, h0, h1, h2, _, _⟩ := hargs.inv5
    exact ar_array_foldl x0 x1 x2 x3 x4 hap (h0.poly rfl) (h1.poly rfl) (h2.poly rfl)
  | arrayAll =>
    obtain ⟨x0, x1, x2, x3, rfl, _, _, _, _⟩ := hargs.inv4
    exact ar_array_all x0 x1 x2 x3
  | arrayAny =>
    obtain ⟨x0, x1, x2, x3, rfl, _, _, _, _⟩ := hargs.inv4
    exact ar_array_any x0 x1 x2 x3
  | arrayFilter =>
    obtain ⟨x0, x1, x2, x3, rfl, _, h1, _, _⟩ := hargs.inv4
    exact ar_array_filter x0 x1 x2 x3 (h1.poly rfl)
  | arrayEraseIdxBang =>
    obtain ⟨x0, x1, rfl, h0, _⟩ := hargs.inv2
    exact ar_array_erase_idx_bang x0 x1 (h0.poly rfl)
  | mapEmpty =>
    obtain ⟨rfl⟩ := hargs.inv0
    exact ar_map_empty
  | mapSize =>
    obtain ⟨x0, rfl, _⟩ := hargs.inv1
    exact ar_map_size x0
  | mapIsEmpty =>
    obtain ⟨x0, rfl, _⟩ := hargs.inv1
    exact ar_map_is_empty x0
  | mapContains =>
    obtain ⟨x0, x1, rfl, _, _⟩ := hargs.inv2
    exact ar_map_contains x0 x1
  | mapGet =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_map_get (keyOk_of hkeys (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x0 x1 (h0.poly rfl) (hw _ (by simp)) (h1.poly rfl)
  | mapGetD =>
    obtain ⟨x0, x1, x2, rfl, h0, h1, h2⟩ := hargs.inv3
    exact ar_map_get_d (keyOk_of hkeys (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x0 x1 x2 (h0.poly rfl) (hw _ (by simp)) (h1.poly rfl) (h2.poly rfl)
  | mapInsert =>
    obtain ⟨x0, x1, x2, rfl, h0, h1, h2⟩ := hargs.inv3
    exact ar_map_insert (keyOk_of hkeys (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x0 x1 x2 (h0.poly rfl) (hw _ (by simp)) (h1.poly rfl) (h2.poly rfl)
  | mapInsertIfNew =>
    obtain ⟨x0, x1, x2, rfl, h0, h1, h2⟩ := hargs.inv3
    exact ar_map_insert_if_new (keyOk_of hkeys (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x0 x1 x2 (h0.poly rfl) (hw _ (by simp)) (h1.poly rfl) (h2.poly rfl)
  | mapErase =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_map_erase (keyOk_of hkeys (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x0 x1 (h0.poly rfl) (hw _ (by simp)) (h1.poly rfl)
  | mapKeys =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_map_keys x0 (h0.poly rfl) (hw _ (by simp))
  | mapValues =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_map_values x0 (h0.poly rfl) (hw _ (by simp))
  | mapToList =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_map_to_list x0 (h0.poly rfl) (hw _ (by simp))
  | mapGetBoxed =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_map_get_boxed (keyOk_of hkeys (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x0 x1 (h0.poly rfl) (hw _ (by simp)) (h1.poly rfl)
  | mapGetPresent =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_map_get_present (keyOk_of hkeys (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x0 x1 (h0.poly rfl) (hw _ (by simp)) (h1.poly rfl)
  | mapOfList =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_map_of_list (keyOk_of hkeys (List.mem_cons_self ..)) x0 (h0.poly rfl)
  | mapInsertMany =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_map_insert_many (keyOk_of hkeys (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x0 x1 (h0.poly rfl) (hw _ (by simp)) (h1.poly rfl)
  | mapUnion =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_map_union (keyOk_of hkeys (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x0 x1 (h0.poly rfl) (hw _ (by simp)) (h1.poly rfl) (hw _ (by simp))
  | mapInter =>
    obtain ⟨x0, x1, rfl, h0, _⟩ := hargs.inv2
    exact ar_map_inter x0 x1 (h0.poly rfl) (hw _ (by simp))
  | mapDiff =>
    obtain ⟨x0, x1, rfl, h0, _⟩ := hargs.inv2
    exact ar_map_diff x0 x1 (h0.poly rfl) (hw _ (by simp))
  | mapAlter =>
    obtain ⟨x0, x1, x2, rfl, h0, h1, h2⟩ := hargs.inv3
    exact ar_map_alter (keyOk_of hkeys (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x2 x0 x1 hap (h0.poly rfl) (hw _ (by simp)) (h1.poly rfl) (h2.poly rfl)
  | mapAlterBoxed =>
    obtain ⟨x0, x1, x2, rfl, h0, h1, h2⟩ := hargs.inv3
    exact ar_map_alter_boxed (keyOk_of hkeys (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x2 x0 x1 hap (h0.poly rfl) (hw _ (by simp)) (h1.poly rfl) (h2.poly rfl)
  | mapModify =>
    obtain ⟨x0, x1, x2, rfl, h0, h1, h2⟩ := hargs.inv3
    exact ar_map_modify (keyOk_of hkeys (List.mem_cons_of_mem _ (List.mem_cons_self ..))) x2 x0 x1 hap (h0.poly rfl) (hw _ (by simp)) (h1.poly rfl) (h2.poly rfl)
  | mapFilter =>
    obtain ⟨x0, x1, rfl, _, h1⟩ := hargs.inv2
    exact ar_map_filter x0 x1 (h1.poly rfl) (hw _ (by simp))
  | mapAll =>
    obtain ⟨x0, x1, rfl, _, _⟩ := hargs.inv2
    exact ar_map_all x0 x1
  | mapAny =>
    obtain ⟨x0, x1, rfl, _, _⟩ := hargs.inv2
    exact ar_map_any x0 x1
  | setOfList =>
    obtain ⟨x0, rfl, h0⟩ := hargs.inv1
    exact ar_set_of_list (keyOk_of hkeys (List.mem_cons_self ..)) (k := .list) x0 (h0.poly rfl)
  | setInsertMany =>
    obtain ⟨x0, x1, rfl, h0, h1⟩ := hargs.inv2
    exact ar_set_insert_many (keyOk_of hkeys (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (k := .list) x0 x1 (h0.poly rfl) (hw _ (by simp)) (h1.poly rfl)
  | setEq =>
    obtain ⟨x0, x1, rfl, _, _⟩ := hargs.inv2
    exact ar_set_eq x0 x1
  | setFilter =>
    obtain ⟨x0, x1, rfl, _, h1⟩ := hargs.inv2
    exact ar_set_filter x0 x1 (h1.poly rfl) (hw _ (by simp))
  | setAll =>
    obtain ⟨x0, x1, rfl, _, _⟩ := hargs.inv2
    exact ar_set_all x0 x1
  | setAny =>
    obtain ⟨x0, x1, rfl, _, _⟩ := hargs.inv2
    exact ar_set_any x0 x1
  | tmapEmpty => cases hm
  | tmapInsert => cases hm
  | tmapErase => cases hm
  | tmapGet => cases hm
  | tmapGetD => cases hm
  | tmapContains => cases hm
  | tmapSize => cases hm
  | tmapIsEmpty => cases hm
  | tmapToList => cases hm
  | tmapKeys => cases hm
  | tmapValues => cases hm
  | tmapMinKey => cases hm
  | tmapMaxKey => cases hm
  | tmapOfList => cases hm
  | tmapSetOfList => cases hm
  | tmapFoldl => cases hm
  | tmapSetFoldl => cases hm
  | tmapFilter => cases hm
  | tmapSetFilter => cases hm
  | tmapAny => cases hm
  | tmapAll => cases hm
  | tmapSetAny => cases hm
  | tmapSetAll => cases hm


/-! ## Through `evalPrim`'s arity diagnosis -/

theorem post_tryCatch {α : Type} {x : EvalM α} {h : Fault → EvalM α} {Q : α → Prop}
    (hx : Post L x Q) (hh : ∀ e, Post L (h e) Q) : Post L (tryCatch x h) Q := by
  intro p hp s a s' hr
  cases h1 : runM x p s with
  | ok r => rw [runM_try_ok _ _ p s r h1] at hr; rw [hr] at h1; exact hx p hp s a s' h1
  | error e => rw [runM_try_error _ _ p s e h1] at hr; exact hh e p hp s a s' hr

/-- `evalPrim` returns only what `evalPrimArms` returns: its handler, which
names a wrong arity, always fails. -/
theorem post_evalPrim {op : Prim} {args : List Val} {Q : Val → Prop}
    (h : Post L (evalPrimArms ap op args) Q) : Post L (evalPrim ap op args) Q := by
  unfold evalPrim
  refine post_tryCatch h fun e => ?_
  split
  · exact post_throw _
  · refine post_bind_any fun found => ?_
    dsimp only
    split
    · split
      · exact post_throw _
      · exact post_failWith _
    · exact post_throw _

/-- **Part (a)** at `evalPrim`, the function the evaluator calls. -/
theorem evalPrim_hasTy {op : Prim} {ts : List Ty} {r : Ty} (hs : Sig op ts r)
    (hm : tmapLike op = false) (hkeys : mapKeysOk (r :: ts) = true) (hinh : E.inhabitedOk = true)
    (hap : ApOk L E ap) (args : List Val) (hargs : All2 (ArgTy E op) ts args) (hw : ∀ x ∈ args, TopWF x) :
    Post L (evalPrim ap op args) (fun v => HasTy E v r) :=
  post_evalPrim (evalPrimArms_hasTy hs hm hkeys hinh hap args hargs hw)

end Correctness.Eval.Typing
