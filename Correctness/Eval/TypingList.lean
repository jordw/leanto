import Correctness.Eval.TypingSeq
import Correctness.Eval.TypingFixed

/-!
# Lists, options, pairs and arrays keep `HasTy`

One lemma per rule of `Sig` (Leanto/IR/Typing.lean) for these families: the
arm of `evalPrimArms` on operands of the rule's types returns a value of its
result type, given that the closures it calls do (`ApOk`). Each proof follows
its arm's `do` block with the readers at a type (Correctness/Eval/TypingSeq.lean).
-/

namespace Correctness.Eval.Typing

open Leanto.IR Leanto.IR.Eval Leanto.IR.Typing Correctness.Eval

variable {L : Program → Prop} {E : Typing.Env} {ap : Val → List Val → EvalM Val}

/-! ## Membership facts -/

theorem mem_zip_filter_fst {l : List Val} {keep : List Bool} {p : Val × Bool → Bool} {y : Val}
    (h : y ∈ ((l.zip keep).filter p).map (·.1)) : y ∈ l := by
  obtain ⟨⟨y', b⟩, hm, rfl⟩ := List.mem_map.1 h
  exact (List.of_mem_zip (List.mem_filter.1 hm).1).1

theorem find_zip_fst {l : List Val} {keep : List Bool} {p : Val × Bool → Bool} {y : Val}
    (h : ((l.zip keep).find? p).map (·.1) = some y) : y ∈ l := by
  cases hf : (l.zip keep).find? p with
  | none => rw [hf] at h; cases h
  | some q =>
    rw [hf] at h
    cases h
    exact (List.of_mem_zip (List.mem_of_find?_eq_some hf)).1

theorem sub_mem {l : List Val} {s n : Nat} {z : Val} (hz : z ∈ (l.drop s).take n) : z ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take hz)

theorem hasTy_fn1 {f : Val} {a b : Ty} {x : Val} (hap : ApOk L E ap) (hf : HasTy E f (.fn [a] b))
    (hx : HasTy E x a) : Post L (ap f [x]) (fun v => HasTy E v b) :=
  hap f [a] b [x] hf (.cons hx .nil)

theorem hasTy_fn2 {f : Val} {a b c : Ty} {x y : Val} (hap : ApOk L E ap) (hf : HasTy E f (.fn [a, b] c))
    (hx : HasTy E x a) (hy : HasTy E y b) : Post L (ap f [x, y]) (fun v => HasTy E v c) :=
  hap f [a, b] c [x, y] hf (.cons hx (.cons hy .nil))

/-! ## Panics, constructors' tags, cursors -/

theorem ar_panic (a : Ty) (m d : Val) (hd : HasTy E d a) :
    Post L (evalPrimArms ap .panic [m, d]) (fun v => HasTy E v a) :=
  post_pure hd

theorem ar_panic_unless (a : Ty) (c m e : Val) (he : HasTy E e a) :
    Post L (evalPrimArms ap .panic_unless [c, m, e]) (fun v => HasTy E v a) :=
  post_bind_any fun _ => post_pure he

theorem ar_enum_eq (x y : Val) : Post L (evalPrimArms ap .enum_eq [x, y]) (fun v => HasTy E v .bool) := by
  unfold evalPrimArms; dsimp only
  split
  · exact post_pure (.bool _)
  · exact post_failWith _

theorem ar_list_done (xs i : Val) : Post L (evalPrimArms ap .list_done [xs, i]) (fun v => HasTy E v .bool) := by
  post_go

theorem ar_list_at {k : SeqK} {a : Ty} (xs i : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_at [xs, i]) (fun v => HasTy E v a) := by
  refine post_bind (post_listOf_ty h) fun l hl => post_bind_any fun n => ?_
  split
  · rename_i heq; exact post_pure (hl _ (List.mem_of_getElem? heq))
  · exact post_failWith _

/-! ## Lists -/

theorem ar_list_nil (a : Ty) : Post L (evalPrimArms ap .list_nil []) (fun v => HasTy E v (.list a)) :=
  post_pure (.list ElemsTy.nil)

theorem ar_list_cons {k : SeqK} {a : Ty} (x t : Val) (hx : HasTy E x a) (ht : HasTy E t (k.ty a)) :
    Post L (evalPrimArms ap .list_cons [x, t]) (fun v => HasTy E v (k.ty a)) := by
  refine post_bind (post_seqOf_ty ht) fun ⟨ys, arr⟩ ⟨hy, harr⟩ => ?_
  obtain rfl : arr = k.isArr := harr
  exact post_pure (hasTy_seqVal (.cons hx hy))

theorem ar_list_length (xs : Val) : Post L (evalPrimArms ap .list_length [xs]) (fun v => HasTy E v .nat) := by
  post_go

theorem ar_list_is_empty (xs : Val) : Post L (evalPrimArms ap .list_is_empty [xs]) (fun v => HasTy E v .bool) := by
  post_go

theorem ar_list_reverse {k : SeqK} {a : Ty} (xs : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_reverse [xs]) (fun v => HasTy E v (k.ty a)) := by
  refine post_bind (post_seqOf_ty h) fun ⟨ys, arr⟩ ⟨hy, harr⟩ => ?_
  obtain rfl : arr = k.isArr := harr
  exact post_pure (hasTy_seqVal (hy.sub fun _ => List.mem_reverse.1))

theorem ar_list_append {k k' : SeqK} {a : Ty} (xs ys : Val) (hx : HasTy E xs (k.ty a))
    (hy : HasTy E ys (k'.ty a)) :
    Post L (evalPrimArms ap .list_append [xs, ys]) (fun v => HasTy E v ((k.both k').ty a)) := by
  refine post_bind (post_seqOf_ty hx) fun ⟨as, arr1⟩ ⟨ha, h1⟩ => ?_
  refine post_bind (post_seqOf_ty hy) fun ⟨bs, arr2⟩ ⟨hb, h2⟩ => ?_
  obtain rfl : arr1 = k.isArr := h1
  obtain rfl : arr2 = k'.isArr := h2
  refine post_pure ?_
  rw [← SeqK.both_isArr]
  exact hasTy_seqVal fun z hz => (List.mem_append.1 hz).elim (ha z) (hb z)

theorem ar_head_like {op : Prim} {k : SeqK} {a : Ty} (xs : Val) (h : HasTy E xs (k.ty a))
    (hop : evalPrimArms ap op [xs] = do return .opt (← seqOf xs).1.head?) :
    Post L (evalPrimArms ap op [xs]) (fun v => HasTy E v (.option a)) := by
  rw [hop]
  exact post_bind (post_seqOf_ty h) fun r hr =>
    post_pure (hasTy_opt fun _ hx => hr.1 _ (List.mem_of_mem_head? hx))

theorem ar_list_head {k : SeqK} {a : Ty} (xs : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_head [xs]) (fun v => HasTy E v (.option a)) := ar_head_like xs h rfl

theorem ar_list_head_boxed {k : SeqK} {a : Ty} (xs : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_head_boxed [xs]) (fun v => HasTy E v (.option a)) := ar_head_like xs h rfl

theorem ar_last_like {op : Prim} {k : SeqK} {a : Ty} (xs : Val) (h : HasTy E xs (k.ty a))
    (hop : evalPrimArms ap op [xs] = do return .opt (← seqOf xs).1.getLast?) :
    Post L (evalPrimArms ap op [xs]) (fun v => HasTy E v (.option a)) := by
  rw [hop]
  exact post_bind (post_seqOf_ty h) fun r hr =>
    post_pure (hasTy_opt fun _ hx => hr.1 _ (List.mem_of_getLast? hx))

theorem ar_list_last {k : SeqK} {a : Ty} (xs : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_last [xs]) (fun v => HasTy E v (.option a)) := ar_last_like xs h rfl

theorem ar_list_last_boxed {k : SeqK} {a : Ty} (xs : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_last_boxed [xs]) (fun v => HasTy E v (.option a)) := ar_last_like xs h rfl

theorem ar_list_head_d {k : SeqK} {a : Ty} (xs d : Val) (h : HasTy E xs (k.ty a)) (hd : HasTy E d a) :
    Post L (evalPrimArms ap .list_head_d [xs, d]) (fun v => HasTy E v a) := by
  refine post_bind (post_seqOf_ty h) fun ⟨ys, _⟩ ⟨hy, _⟩ => post_pure ?_
  cases ys with
  | nil => exact hd
  | cons y _ => exact hy y (List.mem_cons_self ..)

theorem ar_list_take {k : SeqK} {a : Ty} (n xs : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_take [n, xs]) (fun v => HasTy E v (k.ty a)) := by
  refine post_bind (post_seqOf_ty h) fun ⟨ys, arr⟩ ⟨hy, harr⟩ => ?_
  obtain rfl : arr = k.isArr := harr
  exact post_bind_any fun _ => post_pure (hasTy_seqVal (hy.sub fun _ => List.mem_of_mem_take))

theorem ar_list_dropn {k : SeqK} {a : Ty} (n xs : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_dropn [n, xs]) (fun v => HasTy E v (k.ty a)) := by
  refine post_bind (post_seqOf_ty h) fun ⟨ys, arr⟩ ⟨hy, harr⟩ => ?_
  obtain rfl : arr = k.isArr := harr
  exact post_bind_any fun _ => post_pure (hasTy_seqVal (hy.sub fun _ => List.mem_of_mem_drop))

theorem ar_list_replicate {a : Ty} (n x : Val) (hx : HasTy E x a) :
    Post L (evalPrimArms ap .list_replicate [n, x]) (fun v => HasTy E v (.list a)) :=
  post_bind_any fun _ => post_pure (.list fun _ hz => by rw [List.eq_of_mem_replicate hz]; exact hx)

theorem ar_list_zip {k k' : SeqK} {a b : Ty} (xs ys : Val) (hx : HasTy E xs (k.ty a))
    (hy : HasTy E ys (k'.ty b)) :
    Post L (evalPrimArms ap .list_zip [xs, ys]) (fun v => HasTy E v (.list (.prod a b))) := by
  refine post_bind (post_seqOf_ty hx) fun r1 h1 => post_bind (post_seqOf_ty hy) fun r2 h2 => post_pure ?_
  refine hasTy_list_map' ?_
  intro p hp
  exact .prod (h1.1 _ (List.of_mem_zip hp).1) (h2.1 _ (List.of_mem_zip hp).2)
where
  hasTy_list_map' {l : List (Val × Val)} {t : Ty}
      (h : ∀ p ∈ l, HasTy E (.prod p.1 p.2) t) :
      HasTy E (.list (l.map fun (a, b) => .prod a b)) (.list t) :=
    .list fun x hx => by
      obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := List.mem_map.1 hx
      exact h _ hp

theorem ar_list_zip_idx {k : SeqK} {a : Ty} (xs s : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_zip_idx [xs, s]) (fun v => HasTy E v (k.ty (.prod a .nat))) := by
  refine post_bind (post_seqOf_ty h) fun ⟨ys, arr⟩ ⟨hy, harr⟩ => ?_
  obtain rfl : arr = k.isArr := harr
  refine post_bind_any fun n => post_pure (hasTy_seqVal ?_)
  intro x hx
  obtain ⟨⟨y, i⟩, hm, rfl⟩ := List.mem_map.1 hx
  have ⟨_, hi, hyi⟩ := List.mem_zipIdx hm
  refine .prod ?_ (.nat _)
  rw [hyi]
  exact hy _ (List.getElem_mem _)

theorem ar_list_erase_idx {k : SeqK} {a : Ty} (xs i : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_erase_idx [xs, i]) (fun v => HasTy E v (k.ty a)) := by
  refine post_bind (post_seqOf_ty h) fun ⟨ys, arr⟩ ⟨hy, harr⟩ => ?_
  obtain rfl : arr = k.isArr := harr
  exact post_bind_any fun _ => post_pure (hasTy_seqVal (hy.sub fun _ => List.mem_of_mem_eraseIdx))

theorem ar_list_contains (xs x : Val) : Post L (evalPrimArms ap .list_contains [xs, x]) (fun v => HasTy E v .bool) := by
  refine post_bind_any fun _ => ?_
  dsimp only
  post_go

theorem ar_list_elem (x xs : Val) : Post L (evalPrimArms ap .list_elem [x, xs]) (fun v => HasTy E v .bool) := by
  refine post_bind_any fun _ => ?_
  dsimp only
  post_go

theorem ar_list_sum_nat {k : SeqK} (xs : Val) (h : HasTy E xs (k.ty .nat)) :
    Post L (evalPrimArms ap .list_sum [xs]) (fun v => HasTy E v .nat) := by
  refine post_bind (post_seqOf_ty h) fun r hr => ?_
  dsimp only
  split
  · exact post_pure (.nat _)
  · exact post_bind_any fun _ => post_pure (.nat _)
  · rename_i heq; have := hr.1 _ (by rw [heq]; exact List.mem_cons_self ..); nomatch this
  · exact post_refuse _ _

theorem ar_list_map {k : SeqK} {a b : Ty} (f xs : Val) (hap : ApOk L E ap) (hf : HasTy E f (.fn [a] b))
    (h : HasTy E xs (k.ty a)) : Post L (evalPrimArms ap .list_map [f, xs]) (fun v => HasTy E v (k.ty b)) := by
  refine post_bind (post_seqOf_ty h) fun ⟨ys, arr⟩ ⟨hy, harr⟩ => ?_
  obtain rfl : arr = k.isArr := harr
  exact post_bind (post_mapM ys fun x hx => hasTy_fn1 hap hf (hy x hx)) fun zs hz => post_pure (hasTy_seqVal hz)

theorem post_mapIdxGo {f : Val} {a b : Ty} (hap : ApOk L E ap) (hf : HasTy E f (.fn [.nat, a] b)) :
    ∀ (i : Nat) (xs : List Val), ElemsTy E xs a →
      Post L (evalPrimArms.go ap f i xs) (fun zs => ElemsTy E zs b)
  | _, [], _ => post_pure ElemsTy.nil
  | i, x :: rest, hx =>
    post_bind (hasTy_fn2 hap hf (.nat i) (hx x (List.mem_cons_self ..))) fun _ hz =>
      post_bind (post_mapIdxGo hap hf (i + 1) rest (hx.sub fun _ => List.mem_cons_of_mem _)) fun _ hzs =>
        post_pure (.cons hz hzs)

theorem ar_list_map_idx {k : SeqK} {a b : Ty} (f xs : Val) (hap : ApOk L E ap)
    (hf : HasTy E f (.fn [.nat, a] b)) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_map_idx [f, xs]) (fun v => HasTy E v (k.ty b)) := by
  refine post_bind (post_seqOf_ty h) fun ⟨ys, arr⟩ ⟨hy, harr⟩ => ?_
  obtain rfl : arr = k.isArr := harr
  exact post_bind (post_mapIdxGo hap hf 0 ys hy) fun zs hz => post_pure (hasTy_seqVal hz)

theorem ar_list_filter {k : SeqK} {a : Ty} (f xs : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_filter [f, xs]) (fun v => HasTy E v (k.ty a)) := by
  refine post_bind (post_seqOf_ty h) fun ⟨ys, arr⟩ ⟨hy, harr⟩ => ?_
  obtain rfl : arr = k.isArr := harr
  exact post_bind_any fun _ => post_pure (hasTy_seqVal (hy.sub fun _ => mem_zip_filter_fst))

theorem ar_filter_map_like {op : Prim} {k : SeqK} {a b : Ty} (f xs : Val) (hap : ApOk L E ap)
    (hf : HasTy E f (.fn [a] (.option b))) (h : HasTy E xs (k.ty a))
    (hop : evalPrimArms ap op [f, xs] = do
      let (ys, arr) ← seqOf xs
      let rs ← ys.mapM fun x => do optOf (← ap f [x])
      return seqVal arr (rs.filterMap id)) :
    Post L (evalPrimArms ap op [f, xs]) (fun v => HasTy E v (k.ty b)) := by
  rw [hop]
  refine post_bind (post_seqOf_ty h) fun ⟨ys, arr⟩ ⟨hy, harr⟩ => ?_
  obtain rfl : arr = k.isArr := harr
  refine post_bind (post_mapM ys fun x hx =>
    post_bind (hasTy_fn1 hap hf (hy x hx)) fun o ho => post_optOf_ty ho) fun rs hrs => ?_
  refine post_pure (hasTy_seqVal fun z hz => ?_)
  obtain ⟨o, ho, hoz⟩ := List.mem_filterMap.1 hz
  exact hrs o ho z hoz

theorem ar_list_filter_map {k : SeqK} {a b : Ty} (f xs : Val) (hap : ApOk L E ap)
    (hf : HasTy E f (.fn [a] (.option b))) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_filter_map [f, xs]) (fun v => HasTy E v (k.ty b)) :=
  ar_filter_map_like f xs hap hf h rfl

theorem ar_list_filter_map_boxed {k : SeqK} {a b : Ty} (f xs : Val) (hap : ApOk L E ap)
    (hf : HasTy E f (.fn [a] (.option b))) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_filter_map_boxed [f, xs]) (fun v => HasTy E v (k.ty b)) :=
  ar_filter_map_like f xs hap hf h rfl

theorem ar_list_foldl {k : SeqK} {a b : Ty} (f init xs : Val) (hap : ApOk L E ap)
    (hf : HasTy E f (.fn [b, a] b)) (hi : HasTy E init b) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_foldl [f, init, xs]) (fun v => HasTy E v b) :=
  post_bind (post_seqOf_ty h) fun r hr =>
    post_foldlM r.1 init hi fun _ x hb hx => hasTy_fn2 hap hf hb (hr.1 x hx)

theorem ar_list_foldr {k : SeqK} {a b : Ty} (f init xs : Val) (hap : ApOk L E ap)
    (hf : HasTy E f (.fn [a, b] b)) (hi : HasTy E init b) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_foldr [f, init, xs]) (fun v => HasTy E v b) :=
  post_bind (post_seqOf_ty h) fun r hr =>
    post_foldrM r.1 init hi fun x _ hb hx => hasTy_fn2 hap hf (hr.1 x hx) hb

theorem ar_list_all (xs p : Val) : Post L (evalPrimArms ap .list_all [xs, p]) (fun v => HasTy E v .bool) := by
  post_go

theorem ar_list_any (xs p : Val) : Post L (evalPrimArms ap .list_any [xs, p]) (fun v => HasTy E v .bool) := by
  post_go

theorem ar_find_like {op : Prim} {k : SeqK} {a : Ty} (p xs : Val) (h : HasTy E xs (k.ty a))
    (hop : evalPrimArms ap op [p, xs] = do
      let ys := (← seqOf xs).1
      let keep ← decideAll ap p ys
      return .opt ((ys.zip keep).find? (·.2) |>.map (·.1))) :
    Post L (evalPrimArms ap op [p, xs]) (fun v => HasTy E v (.option a)) := by
  rw [hop]
  exact post_bind (post_seqOf_ty h) fun r hr => post_bind_any fun _ =>
    post_pure (hasTy_opt fun _ hx => hr.1 _ (find_zip_fst hx))

theorem ar_list_find {k : SeqK} {a : Ty} (p xs : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_find [p, xs]) (fun v => HasTy E v (.option a)) := ar_find_like p xs h rfl

theorem ar_list_find_boxed {k : SeqK} {a : Ty} (p xs : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_find_boxed [p, xs]) (fun v => HasTy E v (.option a)) :=
  ar_find_like p xs h rfl

theorem ar_list_partition {k : SeqK} {a : Ty} (p xs : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_partition [p, xs]) (fun v => HasTy E v (.prod (k.ty a) (k.ty a))) := by
  refine post_bind (post_seqOf_ty h) fun ⟨ys, arr⟩ ⟨hy, harr⟩ => ?_
  obtain rfl : arr = k.isArr := harr
  exact post_bind_any fun _ => post_pure (.prod (hasTy_seqVal (hy.sub fun _ => mem_zip_filter_fst))
    (hasTy_seqVal (hy.sub fun _ => mem_zip_filter_fst)))

theorem ar_list_zip_with {k k' : SeqK} {a b c : Ty} (f xs ys : Val) (hap : ApOk L E ap)
    (hf : HasTy E f (.fn [a, b] c)) (hx : HasTy E xs (k.ty a)) (hy : HasTy E ys (k'.ty b)) :
    Post L (evalPrimArms ap .list_zip_with [f, xs, ys]) (fun v => HasTy E v (k.ty c)) := by
  refine post_bind (post_seqOf_ty hx) fun ⟨as, arr⟩ ⟨ha, harr⟩ => ?_
  obtain rfl : arr = k.isArr := harr
  refine post_bind (post_seqOf_ty hy) fun r hr => ?_
  refine post_bind (post_mapM _ fun q hq => ?_) fun zs hz => post_pure (hasTy_seqVal hz)
  obtain ⟨q1, q2⟩ := q
  exact hasTy_fn2 hap hf (ha _ (List.of_mem_zip hq).1) (hr.1 _ (List.of_mem_zip hq).2)

theorem ar_list_merge_sort {k : SeqK} {a : Ty} (xs le : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .list_merge_sort [xs, le]) (fun v => HasTy E v (k.ty a)) := by
  refine post_bind (post_seqOf_ty h) fun ⟨ys, arr⟩ ⟨hy, harr⟩ => ?_
  obtain rfl : arr = k.isArr := harr
  exact post_bind (post_mergeSortM ap le ys hy) fun zs hz => post_pure (hasTy_seqVal hz)

/-! ## Option, Except, Prod -/

theorem ar_option_none (a : Ty) : Post L (evalPrimArms ap .option_none []) (fun v => HasTy E v (.option a)) :=
  post_pure .none

theorem ar_option_some {a : Ty} (x : Val) (hx : HasTy E x a) :
    Post L (evalPrimArms ap .option_some [x]) (fun v => HasTy E v (.option a)) := post_pure (.some hx)

theorem ar_option_some_boxed {a : Ty} (x : Val) (hx : HasTy E x a) :
    Post L (evalPrimArms ap .option_some_boxed [x]) (fun v => HasTy E v (.option a)) := post_pure (.some hx)

theorem ar_option_is_some (o : Val) : Post L (evalPrimArms ap .option_is_some [o]) (fun v => HasTy E v .bool) := by
  post_go

theorem ar_option_is_none (o : Val) : Post L (evalPrimArms ap .option_is_none [o]) (fun v => HasTy E v .bool) := by
  post_go

theorem ar_getD_like {op : Prim} {a : Ty} (o d : Val) (ho : HasTy E o (.option a)) (hd : HasTy E d a)
    (hop : evalPrimArms ap op [o, d] = do return ((← optOf o).getD d)) :
    Post L (evalPrimArms ap op [o, d]) (fun v => HasTy E v a) := by
  rw [hop]
  refine post_bind (post_optOf_ty ho) fun x hx => post_pure ?_
  cases x with
  | none => exact hd
  | some y => exact hx y rfl

theorem ar_option_get_d {a : Ty} (o d : Val) (ho : HasTy E o (.option a)) (hd : HasTy E d a) :
    Post L (evalPrimArms ap .option_get_d [o, d]) (fun v => HasTy E v a) := ar_getD_like o d ho hd rfl

theorem ar_option_get_d_boxed {a : Ty} (o d : Val) (ho : HasTy E o (.option a)) (hd : HasTy E d a) :
    Post L (evalPrimArms ap .option_get_d_boxed [o, d]) (fun v => HasTy E v a) := ar_getD_like o d ho hd rfl

theorem ar_omap_like {op : Prim} {a b : Ty} (f o : Val) (hap : ApOk L E ap) (hf : HasTy E f (.fn [a] b))
    (ho : HasTy E o (.option a))
    (hop : evalPrimArms ap op [f, o] = do
      match (← optOf o) with
      | some x => return .opt (some (← ap f [x]))
      | none => return .opt none) :
    Post L (evalPrimArms ap op [f, o]) (fun v => HasTy E v (.option b)) := by
  rw [hop]
  refine post_bind (post_optOf_ty ho) fun x hx => ?_
  cases x with
  | none => exact post_pure .none
  | some y => exact post_bind (hasTy_fn1 hap hf (hx y rfl)) fun z hz => post_pure (.some hz)

theorem ar_option_map {a b : Ty} (f o : Val) (hap : ApOk L E ap) (hf : HasTy E f (.fn [a] b))
    (ho : HasTy E o (.option a)) :
    Post L (evalPrimArms ap .option_map [f, o]) (fun v => HasTy E v (.option b)) := ar_omap_like f o hap hf ho rfl

theorem ar_option_map_boxed_both {a b : Ty} (f o : Val) (hap : ApOk L E ap) (hf : HasTy E f (.fn [a] b))
    (ho : HasTy E o (.option a)) :
    Post L (evalPrimArms ap .option_map_boxed_both [f, o]) (fun v => HasTy E v (.option b)) :=
  ar_omap_like f o hap hf ho rfl

theorem ar_option_map_boxed_in {a b : Ty} (f o : Val) (hap : ApOk L E ap) (hf : HasTy E f (.fn [a] b))
    (ho : HasTy E o (.option a)) :
    Post L (evalPrimArms ap .option_map_boxed_in [f, o]) (fun v => HasTy E v (.option b)) :=
  ar_omap_like f o hap hf ho rfl

theorem ar_option_map_boxed_out {a b : Ty} (f o : Val) (hap : ApOk L E ap) (hf : HasTy E f (.fn [a] b))
    (ho : HasTy E o (.option a)) :
    Post L (evalPrimArms ap .option_map_boxed_out [f, o]) (fun v => HasTy E v (.option b)) :=
  ar_omap_like f o hap hf ho rfl

theorem ar_except_ok {e a : Ty} (x : Val) (hx : HasTy E x a) :
    Post L (evalPrimArms ap .except_ok [x]) (fun v => HasTy E v (.except e a)) := post_pure (.ok hx)

theorem ar_except_error {e a : Ty} (x : Val) (hx : HasTy E x e) :
    Post L (evalPrimArms ap .except_error [x]) (fun v => HasTy E v (.except e a)) := post_pure (.error hx)

theorem ar_prod_mk {a b : Ty} (x y : Val) (hx : HasTy E x a) (hy : HasTy E y b) :
    Post L (evalPrimArms ap .prod_mk [x, y]) (fun v => HasTy E v (.prod a b)) := post_pure (.prod hx hy)

theorem ar_prod_fst {a b : Ty} (p : Val) (h : HasTy E p (.prod a b)) :
    Post L (evalPrimArms ap .prod_fst [p]) (fun v => HasTy E v a) := by
  cases h with
  | prod hx _ => exact post_pure hx

theorem ar_prod_snd {a b : Ty} (p : Val) (h : HasTy E p (.prod a b)) :
    Post L (evalPrimArms ap .prod_snd [p]) (fun v => HasTy E v b) := by
  cases h with
  | prod _ hy => exact post_pure hy

/-! ## Arrays -/

theorem ar_array_empty (a : Ty) : Post L (evalPrimArms ap .array_empty []) (fun v => HasTy E v (.array a)) :=
  post_pure (.array ElemsTy.nil)

theorem ar_array_size (xs : Val) : Post L (evalPrimArms ap .array_size [xs]) (fun v => HasTy E v .nat) := by
  post_go

theorem ar_array_push {a : Ty} (xs x : Val) (h : HasTy E xs (.array a)) (hx : HasTy E x a) :
    Post L (evalPrimArms ap .array_push [xs, x]) (fun v => HasTy E v (.array a)) :=
  post_bind (post_arrayOf_ty (k := .array) h) fun ys hy => post_pure (.array (by
    rw [Array.toList_push]
    exact fun z hz => (List.mem_append.1 hz).elim (hy z) fun hz => by
      rw [List.mem_singleton.1 hz]; exact hx))

theorem ar_array_get {k : SeqK} {a : Ty} (xs i : Val) (h : HasTy E xs (k.ty a)) :
    Post L (evalPrimArms ap .array_get [xs, i]) (fun v => HasTy E v a) := by
  refine post_bind (post_arrayOf_ty h) fun ys hy => post_bind_any fun n => ?_
  split
  · rename_i heq; exact post_pure (hy _ (Array.mem_def.1 (Array.mem_of_getElem? heq)))
  · exact post_failWith _

theorem ar_array_get_d {k : SeqK} {a : Ty} (xs i d : Val) (h : HasTy E xs (k.ty a)) (hd : HasTy E d a) :
    Post L (evalPrimArms ap .array_get_d [xs, i, d]) (fun v => HasTy E v a) := by
  refine post_bind (post_arrayOf_ty h) fun ys hy => post_bind_any fun n => post_pure ?_
  cases hg : ys[n]? with
  | none => exact hd
  | some y => exact hy _ (Array.mem_def.1 (Array.mem_of_getElem? hg))

theorem ar_array_set {a : Ty} (xs i x : Val) (h : HasTy E xs (.array a)) (hx : HasTy E x a) :
    Post L (evalPrimArms ap .array_set [xs, i, x]) (fun v => HasTy E v (.array a)) := by
  refine post_bind (post_arrayOf_ty (k := .array) h) fun ys hy => post_bind_any fun n => post_pure (.array ?_)
  split
  · intro z hz
    rw [Array.set!, Array.toList_setIfInBounds] at hz
    exact (List.mem_or_eq_of_mem_set hz).elim (hy z) fun h => h ▸ hx
  · exact hy

theorem ar_array_modify {a : Ty} (xs i f : Val) (hap : ApOk L E ap) (h : HasTy E xs (.array a))
    (hf : HasTy E f (.fn [a] a)) :
    Post L (evalPrimArms ap .array_modify [xs, i, f]) (fun v => HasTy E v (.array a)) := by
  refine post_bind (post_arrayOf_ty (k := .array) h) fun ys hy => post_bind_any fun n => ?_
  split
  · rename_i hn
    refine post_bind (hasTy_fn1 hap hf (hy _ (Array.getElem_mem_toList hn))) fun z hz => post_pure (.array ?_)
    intro w hw
    rw [Array.set!, Array.toList_setIfInBounds] at hw
    exact (List.mem_or_eq_of_mem_set hw).elim (hy w) fun h => h ▸ hz
  · exact post_pure (.array hy)

theorem ar_array_extract {a : Ty} (xs s e : Val) (h : HasTy E xs (.array a)) :
    Post L (evalPrimArms ap .array_extract [xs, s, e]) (fun v => HasTy E v (.array a)) :=
  post_bind (post_arrayOf_ty (k := .array) h) fun ys hy => post_bind_any fun _ => post_bind_any fun _ =>
    post_pure (.array fun z hz => by
      rw [Array.toList_extract, List.extract_eq_take_drop] at hz
      exact hy z (sub_mem hz))

theorem ar_array_to_list {a : Ty} (xs : Val) (h : HasTy E xs (.array a)) :
    Post L (evalPrimArms ap .array_to_list [xs]) (fun v => HasTy E v (.list a)) := by
  cases h with
  | array hx => exact post_pure (.list hx)

theorem ar_list_to_array {a : Ty} (xs : Val) (h : HasTy E xs (.list a)) :
    Post L (evalPrimArms ap .array_to_list [xs]) (fun v => HasTy E v (.array a)) := by
  cases h with
  | list hx => exact post_pure (hasTy_array_ofList hx)

theorem ar_array_foldl {a b : Ty} (f init xs s e : Val) (hap : ApOk L E ap)
    (hf : HasTy E f (.fn [b, a] b)) (hi : HasTy E init b) (h : HasTy E xs (.array a)) :
    Post L (evalPrimArms ap .array_foldl [f, init, xs, s, e]) (fun v => HasTy E v b) :=
  post_bind (post_arrayOf_ty (k := .array) h) fun _ hy => post_bind_any fun _ => post_bind_any fun _ =>
    post_bind_any fun _ =>
      post_foldlM _ init hi fun _ x hb hx => hasTy_fn2 hap hf hb (hy x (sub_mem hx))

theorem ar_array_all (xs p s e : Val) : Post L (evalPrimArms ap .array_all [xs, p, s, e]) (fun v => HasTy E v .bool) := by
  post_go

theorem ar_array_any (xs p s e : Val) : Post L (evalPrimArms ap .array_any [xs, p, s, e]) (fun v => HasTy E v .bool) := by
  post_go

theorem ar_array_filter {a : Ty} (p xs s e : Val) (h : HasTy E xs (.array a)) :
    Post L (evalPrimArms ap .array_filter [p, xs, s, e]) (fun v => HasTy E v (.array a)) :=
  post_bind (post_arrayOf_ty (k := .array) h) fun _ hy => post_bind_any fun _ => post_bind_any fun _ =>
    post_bind_any fun _ => post_bind_any fun _ =>
      post_pure (hasTy_array_ofList fun z hz => hy z (sub_mem (mem_zip_filter_fst hz)))

theorem ar_array_erase_idx_bang {a : Ty} (xs i : Val) (h : HasTy E xs (.array a)) :
    Post L (evalPrimArms ap .array_erase_idx_bang [xs, i]) (fun v => HasTy E v (.array a)) := by
  refine post_bind (post_arrayOf_ty (k := .array) h) fun ys hy => post_bind_any fun n => ?_
  split
  · rename_i hn
    refine post_pure (.array fun z hz => ?_)
    simp only [Array.eraseIdx!, hn, ↓reduceDIte, Array.toList_eraseIdx] at hz
    exact hy z (List.mem_of_mem_eraseIdx hz)
  · exact post_pure (.array ElemsTy.nil)

end Correctness.Eval.Typing
