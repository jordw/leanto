import Correctness.Eval.TypingPost

/-!
# Sequences, options and closures at a type

The readers at a type (`seqOf`, `listOf`, `arrayOf`, `optOf` of a value that
`HasTy`), `seqVal` building a value of its kind, and `Post` through `mapM`,
`foldlM`, `foldrM` and the merge sort, for Correctness/Eval/TypingPrims.lean.
A closure's calls are typed by `ApOk`: what (b) proves of the evaluator's
`apply`.
-/

namespace Correctness.Eval.Typing

open Leanto.IR Leanto.IR.Eval Leanto.IR.Typing Correctness.Eval

/-- Every element is a value of type `t`. -/
def ElemsTy (E : Typing.Env) (l : List Val) (t : Ty) : Prop := ∀ x ∈ l, HasTy E x t

/-- Whether a kind is `Array` (`seqOf`'s flag). -/
def _root_.Leanto.IR.Typing.SeqK.isArr : SeqK → Bool
  | .list => false
  | .array => true

theorem _root_.Leanto.IR.Typing.SeqK.both_isArr (k k' : SeqK) : (k.both k').isArr = (k.isArr && k'.isArr) := by
  cases k <;> cases k' <;> rfl

/-- A closure call returns a value of the closure's result type, on arguments
of its parameters' types. -/
def ApOk (L : Program → Prop) (E : Typing.Env) (ap : Val → List Val → EvalM Val) : Prop :=
  ∀ f ps r xs, HasTy E f (.fn ps r) → All2 (fun t v => HasTy E v t) ps xs →
    Post L (ap f xs) (fun v => HasTy E v r)

variable {E : Typing.Env} {L : Program → Prop}

theorem ElemsTy.nil {t : Ty} : ElemsTy E [] t := fun _ h => nomatch h

theorem ElemsTy.cons {x : Val} {l : List Val} {t : Ty} (hx : HasTy E x t) (hl : ElemsTy E l t) :
    ElemsTy E (x :: l) t := by
  intro y hy
  cases hy with
  | head => exact hx
  | tail _ hy => exact hl y hy

theorem ElemsTy.sub {l l' : List Val} {t : Ty} (h : ElemsTy E l t) (hs : ∀ x ∈ l', x ∈ l) :
    ElemsTy E l' t :=
  fun x hx => h x (hs x hx)

/-! ## Readers at a type -/

theorem post_seqOf_ty {v : Val} {k : SeqK} {a : Ty} (h : HasTy E v (k.ty a)) :
    Post L (seqOf v) (fun r => ElemsTy E r.1 a ∧ r.2 = k.isArr) := by
  cases k <;> cases h
  · exact post_pure ⟨‹_›, rfl⟩
  · exact post_pure ⟨‹_›, rfl⟩

theorem post_listOf_ty {v : Val} {k : SeqK} {a : Ty} (h : HasTy E v (k.ty a)) :
    Post L (listOf v) (fun l => ElemsTy E l a) := by
  cases k <;> cases h
  · exact post_pure ‹_›
  · exact post_pure ‹_›

theorem post_arrayOf_ty {v : Val} {k : SeqK} {a : Ty} (h : HasTy E v (k.ty a)) :
    Post L (arrayOf v) (fun xs => ElemsTy E xs.toList a) := by
  cases k <;> cases h
  · rename_i hx; exact post_pure (by rw [List.toList_toArray]; exact hx)
  · exact post_pure ‹_›

theorem post_optOf_ty {v : Val} {a : Ty} (h : HasTy E v (.option a)) :
    Post L (optOf v) (fun o => ∀ x, o = some x → HasTy E x a) := by
  cases h
  · exact post_pure fun _ h => nomatch h
  · rename_i hx; exact post_pure fun _ h => by cases h; exact hx

theorem hasTy_seqVal {l : List Val} {k : SeqK} {a : Ty} (h : ElemsTy E l a) :
    HasTy E (seqVal k.isArr l) (k.ty a) := by
  cases k
  · exact .list h
  · exact .array (by rw [List.toList_toArray]; exact h)

theorem hasTy_opt {o : Option Val} {a : Ty} (h : ∀ x, o = some x → HasTy E x a) :
    HasTy E (.opt o) (.option a) := by
  cases o
  · exact .none
  · exact .some (h _ rfl)

theorem hasTy_array {xs : Array Val} {a : Ty} (h : ElemsTy E xs.toList a) : HasTy E (.array xs) (.array a) :=
  .array h

theorem hasTy_array_ofList {l : List Val} {a : Ty} (h : ElemsTy E l a) :
    HasTy E (.array l.toArray) (.array a) :=
  .array (by rw [List.toList_toArray]; exact h)

/-! ## Through `mapM`, `foldlM`, `foldrM` -/

theorem post_mapM {α β : Type} {g : α → EvalM β} {Q : β → Prop} :
    ∀ (l : List α), (∀ x ∈ l, Post L (g x) Q) → Post L (l.mapM g) (fun ys => ∀ y ∈ ys, Q y)
  | [], _ => by
    rw [List.mapM_nil]
    exact post_pure fun _ h => nomatch h
  | x :: l, h => by
    rw [List.mapM_cons]
    refine post_bind (h x (List.mem_cons_self ..)) fun y hy => ?_
    refine post_bind (post_mapM l fun z hz => h z (List.mem_cons_of_mem _ hz)) fun ys hys => ?_
    refine post_pure fun w hw => ?_
    cases hw with
    | head => exact hy
    | tail _ hw => exact hys w hw

theorem post_foldlM {α β : Type} {f : β → α → EvalM β} {P : β → Prop} :
    ∀ (l : List α) (init : β), P init → (∀ b x, P b → x ∈ l → Post L (f b x) P) →
      Post L (l.foldlM f init) P
  | [], _, h0, _ => post_pure h0
  | x :: l, init, h0, hf => by
    rw [List.foldlM_cons]
    exact post_bind (hf init x h0 (List.mem_cons_self ..)) fun b hb =>
      post_foldlM l b hb fun b' y hb' hy => hf b' y hb' (List.mem_cons_of_mem _ hy)

theorem post_foldrM {α β : Type} {f : α → β → EvalM β} {P : β → Prop} :
    ∀ (l : List α) (init : β), P init → (∀ x b, P b → x ∈ l → Post L (f x b) P) →
      Post L (l.foldrM f init) P
  | [], _, h0, _ => by rw [List.foldrM_nil]; exact post_pure h0
  | x :: l, init, h0, hf => by
    rw [List.foldrM_cons]
    exact post_bind (post_foldrM l init h0 fun y b hb hy => hf y b hb (List.mem_cons_of_mem _ hy))
      fun b hb => hf x b hb (List.mem_cons_self ..)

/-! ## The merge sort keeps the elements -/

theorem post_mergeM (ap : Val → List Val → EvalM Val) (le : Val) {a : Ty} :
    ∀ (xs ys : List Val), ElemsTy E xs a → ElemsTy E ys a →
      Post L (mergeM ap le xs ys) (fun zs => ElemsTy E zs a)
  | [], ys, _, hy => by unfold mergeM; exact post_pure hy
  | x :: xs, [], hx, _ => by unfold mergeM; exact post_pure hx
  | x :: xs, y :: ys, hx, hy => by
    rw [mergeM]
    refine post_bind_any fun _ => post_bind_any fun c => ?_
    split
    · exact post_bind (post_mergeM ap le xs (y :: ys) (hx.sub fun _ h => List.mem_cons_of_mem _ h) hy)
        fun zs hz => post_pure (.cons (hx x (List.mem_cons_self ..)) hz)
    · exact post_bind (post_mergeM ap le (x :: xs) ys hx (hy.sub fun _ h => List.mem_cons_of_mem _ h))
        fun zs hz => post_pure (.cons (hy y (List.mem_cons_self ..)) hz)
termination_by xs ys => xs.length + ys.length

theorem post_mergeSortM (ap : Val → List Val → EvalM Val) (le : Val) {a : Ty} (xs : List Val)
    (hx : ElemsTy E xs a) : Post L (mergeSortM ap le xs) (fun zs => ElemsTy E zs a) := by
  rw [mergeSortM]
  split
  · exact post_pure hx
  · rename_i h
    refine post_bind (post_mergeSortM ap le _ (hx.sub fun _ => List.mem_of_mem_take)) fun l hl => ?_
    refine post_bind (post_mergeSortM ap le _ (hx.sub fun _ => List.mem_of_mem_drop)) fun r hr => ?_
    exact post_mergeM ap le l r hl hr
termination_by xs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

end Correctness.Eval.Typing
