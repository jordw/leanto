import Correctness.Eval.TypingSeq
import Correctness.Eval.TypingMapKey
import Correctness.Eval.TypingList
import Correctness.Eval.RawMap

/-!
# Maps and sets keep `HasTy`

One lemma per `Sig` rule of `Std.HashMap` and `Std.HashSet` (a map to
`Unit`): on a well-formed map operand (`TopWF`: what `MapsOk` says of a map
value) of type `.map k v` with `keyTy k`, and other operands of the rule's
types, the arm returns a value of its result type. At a key type the
evaluator's key normalisation does nothing (`mapKeyIn_typed`), so each arm is
the `Std.HashMap.Raw` operation itself, and its result is typed by that
operation's `getElem?` lemma.
-/

namespace Correctness.Eval.Typing

open Leanto.IR Leanto.IR.Eval Leanto.IR.Typing Correctness.Eval

/-- A map value is well formed (what `MapsOk` says of the map itself). -/
def TopWF : Val → Prop
  | .map m => m.WF
  | _ => True

variable {L : Program → Prop} {E : Typing.Env} {ap : Val → List Val → EvalM Val}

/-! ## A map's type through `getElem?` -/

theorem map_get_typed {m : Std.HashMap.Raw Key Val} {kt vt : Ty} (hwf : m.WF)
    (h : HasTy E (.map m) (.map kt vt)) {k : Key} {v : Val} (hg : m[k]? = some v) :
    HasTy E k.toVal kt ∧ HasTy E v vt := by
  have hp : (k, v) ∈ m.toList := (Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hwf).2 hg
  cases h with
  | map hk hv => exact ⟨hk _ hp, hv _ hp⟩

theorem hasTy_map_of_get {m : Std.HashMap.Raw Key Val} {kt vt : Ty} (hwf : m.WF)
    (h : ∀ (k : Key) (v : Val), m[k]? = some v → HasTy E k.toVal kt ∧ HasTy E v vt) :
    HasTy E (.map m) (.map kt vt) :=
  .map (fun p hp => (h p.1 p.2 ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hwf).1 hp)).1)
    (fun p hp => (h p.1 p.2 ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hwf).1 hp)).2)

theorem map_keys_typed {m : Std.HashMap.Raw Key Val} {kt vt : Ty} (h : HasTy E (.map m) (.map kt vt)) :
    ∀ p ∈ m.toList, HasTy E p.1.toVal kt := by
  cases h with
  | map hk _ => exact hk

theorem hasTy_map_empty (kt vt : Ty) : HasTy E (.map ∅) (.map kt vt) :=
  .map (by simp [Std.HashMap.Raw.toList_empty]) (by simp [Std.HashMap.Raw.toList_empty])

/-! ## The readers -/

theorem post_mapOf_ty {x : Val} {kt vt : Ty} (h : HasTy E x (.map kt vt)) (hw : TopWF x) :
    Post L (mapOf x) (fun m => m.WF ∧ HasTy E (.map m) (.map kt vt)) := by
  cases h with
  | map hk hv => exact post_pure ⟨hw, .map hk hv⟩

theorem runM_read_bind {α : Type} (g : Program → EvalM α) (p : Program) (s : EvalState) :
    runM (read >>= g) p s = runM (g p) p s := rfl

theorem post_keyOf_ty {x : Val} {t : Ty} (ht : keyTy t = true) (h : HasTy E x t) :
    Post L (keyOf x) (fun key => key.toVal = x ∧ HasTy E key.toVal t) := by
  intro p _ s key s' hr
  obtain ⟨k, hk, hkv, hkt⟩ := key_of_hasTy (E := E) p.layouts ht h
  unfold keyOf at hr
  rw [runM_read_bind] at hr
  simp only [hk] at hr
  cases hr
  exact ⟨hkv, hkt⟩

/-- `mapKeyOf` on a typed map and a key of its key type: the map and the key, unchanged. -/
theorem post_mapKeyOf_ty {m : Std.HashMap.Raw Key Val} {x : Val} {kt vt : Ty} (ht : keyTy kt = true)
    (hwf : m.WF) (hm : HasTy E (.map m) (.map kt vt)) (hx : HasTy E x kt) :
    Post L (mapKeyOf m x) (fun r => r.1 = m ∧ HasTy E r.2.toVal kt) := by
  unfold mapKeyOf
  refine post_bind (post_keyOf_ty ht hx) fun key ⟨_, hkt⟩ => post_pure ?_
  rw [mapKeyIn_typed hwf ht (map_keys_typed hm) hkt]
  exact ⟨rfl, hkt⟩

/-- The two readers of a keyed arm together. -/
theorem post_mapAndKey {xm xk : Val} {kt vt : Ty} (ht : keyTy kt = true) (hm : HasTy E xm (.map kt vt))
    (hw : TopWF xm) (hk : HasTy E xk kt) :
    Post L (do mapKeyOf (← mapOf xm) xk)
      (fun r => r.1.WF ∧ HasTy E (.map r.1) (.map kt vt) ∧ HasTy E r.2.toVal kt) :=
  post_bind (post_mapOf_ty hm hw) fun m ⟨hwf, hm'⟩ =>
    post_mono (post_mapKeyOf_ty ht hwf hm' hk) fun r ⟨h1, h2⟩ => by subst h1; exact ⟨hwf, hm', h2⟩

/-! ## The operations, on typed maps -/

theorem hasTy_map_insert {m : Std.HashMap.Raw Key Val} {k : Key} {v : Val} {kt vt : Ty} (hwf : m.WF)
    (hm : HasTy E (.map m) (.map kt vt)) (hk : HasTy E k.toVal kt) (hv : HasTy E v vt) :
    HasTy E (.map (m.insert k v)) (.map kt vt) := by
  refine hasTy_map_of_get hwf.insert fun a w hg => ?_
  rw [Std.HashMap.Raw.getElem?_insert hwf] at hg
  split at hg
  · rename_i hka
    cases hg
    exact ⟨eq_of_beq hka ▸ hk, hv⟩
  · exact map_get_typed hwf hm hg

theorem hasTy_map_insertIfNew {m : Std.HashMap.Raw Key Val} {k : Key} {v : Val} {kt vt : Ty} (hwf : m.WF)
    (hm : HasTy E (.map m) (.map kt vt)) (hk : HasTy E k.toVal kt) (hv : HasTy E v vt) :
    HasTy E (.map (m.insertIfNew k v)) (.map kt vt) := by
  refine hasTy_map_of_get hwf.insertIfNew fun a w hg => ?_
  rw [Std.HashMap.Raw.getElem?_insertIfNew hwf] at hg
  split at hg
  · rename_i hka
    cases hg
    exact ⟨eq_of_beq hka.1 ▸ hk, hv⟩
  · exact map_get_typed hwf hm hg

theorem hasTy_map_erase {m : Std.HashMap.Raw Key Val} {k : Key} {kt vt : Ty} (hwf : m.WF)
    (hm : HasTy E (.map m) (.map kt vt)) : HasTy E (.map (m.erase k)) (.map kt vt) := by
  refine hasTy_map_of_get hwf.erase fun a w hg => ?_
  rw [Std.HashMap.Raw.getElem?_erase hwf] at hg
  split at hg
  · cases hg
  · exact map_get_typed hwf hm hg

theorem hasTy_map_filter {m : Std.HashMap.Raw Key Val} {f : Key → Val → Bool} {kt vt : Ty} (hwf : m.WF)
    (hm : HasTy E (.map m) (.map kt vt)) : HasTy E (.map (m.filter f)) (.map kt vt) := by
  refine hasTy_map_of_get hwf.filter fun a w hg => ?_
  rw [Std.HashMap.Raw.getElem?_filter hwf] at hg
  obtain ⟨hs, _⟩ := Option.pfilter_eq_some_iff.1 hg
  exact map_get_typed hwf hm hs

/-- The bundled map a well-formed raw one is. -/
def bundle (m : Std.HashMap.Raw Key Val) (hwf : m.WF) : Std.HashMap Key Val := ⟨⟨m.inner, hwf.out⟩⟩

theorem bundle_get (m : Std.HashMap.Raw Key Val) (hwf : m.WF) (a : Key) : (bundle m hwf)[a]? = m[a]? := by
  simp only [GetElem?.getElem?, Std.HashMap.get?, Std.HashMap.Raw.get?, Std.DHashMap.Const.get?,
    Std.DHashMap.Raw.Const.get?, bundle]
  rw [dite_eq_left hwf.out.size_buckets_pos]

theorem hasTy_map_bundled {M : Std.HashMap Key Val} {kt vt : Ty}
    (h : ∀ (k : Key) (v : Val), M[k]? = some v → HasTy E k.toVal kt ∧ HasTy E v vt) :
    HasTy E (.map (RawMap.raw M)) (.map kt vt) :=
  .map (fun p hp => (h p.1 p.2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hp)).1)
    (fun p hp => (h p.1 p.2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hp)).2)

theorem hasTy_rawAlter {m : Std.HashMap.Raw Key Val} {k : Key} {f : Option Val → Option Val} {kt vt : Ty}
    (hwf : m.WF) (hm : HasTy E (.map m) (.map kt vt)) (hk : HasTy E k.toVal kt)
    (hf : ∀ w, f m[k]? = some w → HasTy E w vt) :
    HasTy E (.map (rawAlter m k f)) (.map kt vt) := by
  have e : rawAlter m k f = RawMap.raw ((bundle m hwf).alter k f) := RawMap.rawAlter_eq (bundle m hwf) k f
  rw [e]
  refine hasTy_map_bundled fun a w hg => ?_
  rw [Std.HashMap.getElem?_alter, bundle_get, bundle_get] at hg
  split at hg
  · rename_i hka
    exact ⟨eq_of_beq hka ▸ hk, hf w hg⟩
  · exact map_get_typed hwf hm hg

theorem hasTy_rawModify {m : Std.HashMap.Raw Key Val} {k : Key} {f : Val → Val} {kt vt : Ty}
    (hwf : m.WF) (hm : HasTy E (.map m) (.map kt vt)) (hk : HasTy E k.toVal kt)
    (hf : ∀ w, m[k]? = some w → HasTy E (f w) vt) :
    HasTy E (.map (rawModify m k f)) (.map kt vt) := by
  have e : rawModify m k f = RawMap.raw ((bundle m hwf).modify k f) := RawMap.rawModify_eq (bundle m hwf) k f
  rw [e]
  refine hasTy_map_bundled fun a w hg => ?_
  rw [Std.HashMap.getElem?_modify, bundle_get, bundle_get] at hg
  split at hg
  · rename_i hka
    cases hw : m[k]? with
    | none => rw [hw] at hg; cases hg
    | some u =>
      rw [hw] at hg
      cases hg
      exact ⟨eq_of_beq hka ▸ hk, hf u hw⟩
  · exact map_get_typed hwf hm hg

/-! ## `values` is `toList`'s second components -/

theorem assoc_sim {α β δ δ' : Type} (R : δ → δ')
    (f : δ' → α → β → δ') (g : δ → α → β → δ) (h : ∀ d a b, f (R d) a b = R (g d a b))
    (l : Std.DHashMap.Internal.AssocList α (fun _ => β)) (d : δ) :
    (Std.DHashMap.Internal.AssocList.foldrM (m := Id) (fun a b d => pure (f d a b)) (R d) l) =
      R (Std.DHashMap.Internal.AssocList.foldrM (m := Id) (fun a b d => pure (g d a b)) d l) := by
  induction l generalizing d with
  | nil => rfl
  | cons a b t ih =>
    simp only [Std.DHashMap.Internal.AssocList.foldrM] at ih ⊢
    exact (congrArg (f · a b) (ih d)).trans (h _ a b)

/-- Two `foldRev`s whose steps commute with `R`. -/
theorem foldRev_sim {α β δ δ' : Type} (R : δ → δ')
    (f : δ' → α → β → δ') (g : δ → α → β → δ) (h : ∀ d a b, f (R d) a b = R (g d a b))
    (m : Std.DHashMap.Raw α (fun _ => β)) (d : δ) :
    Std.DHashMap.Raw.Internal.foldRev f (R d) m = R (Std.DHashMap.Raw.Internal.foldRev g d m) := by
  simp only [Std.DHashMap.Raw.Internal.foldRev, Std.DHashMap.Raw.Internal.foldRevM, Id.run]
  rw [← Array.foldrM_toList, ← Array.foldrM_toList]
  generalize d = d0
  induction m.buckets.toList generalizing d0 with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.foldrM_cons] at ih ⊢
    exact (congrArg (fun y => Std.DHashMap.Internal.AssocList.foldrM (m := Id)
      (fun a b d => pure (f d a b)) y l) (ih d0)).trans (assoc_sim R f g h l _)

theorem values_eq (m : Std.HashMap.Raw Key Val) : m.values = m.toList.map Prod.snd :=
  foldRev_sim (List.map Prod.snd) (fun acc _ v => v :: acc) (fun acc k v => (k, v) :: acc)
    (fun _ _ _ => rfl) m.inner []

/-! ## The arms -/

/-- The two readers of a keyed arm, then its continuation. -/
theorem post_keyed {β : Type} {xm xk : Val} {kt vt : Ty} {Q : β → Prop}
    {g : Std.HashMap.Raw Key Val × Key → EvalM β} (ht : keyTy kt = true) (hm : HasTy E xm (.map kt vt))
    (hw : TopWF xm) (hk : HasTy E xk kt)
    (hg : ∀ m k, m.WF → HasTy E (.map m) (.map kt vt) → HasTy E k.toVal kt → Post L (g (m, k)) Q) :
    Post L (mapOf xm >>= fun x => mapKeyOf x xk >>= g) Q :=
  post_bind (post_mapOf_ty hm hw) fun m ⟨hwf, hm'⟩ =>
    post_bind (post_mapKeyOf_ty ht hwf hm' hk) fun ⟨m', k'⟩ ⟨h1, h2⟩ => by
      simp only at h1; subst h1; exact hg _ k' hwf hm' h2

section arms
variable {kt vt : Ty} (ht : keyTy kt = true)

theorem ar_map_empty : Post L (evalPrimArms ap .map_empty []) (fun v => HasTy E v (.map kt vt)) :=
  post_pure (hasTy_map_empty kt vt)

theorem ar_map_size (x : Val) : Post L (evalPrimArms ap .map_size [x]) (fun v => HasTy E v .nat) := by
  post_go

theorem ar_map_is_empty (x : Val) : Post L (evalPrimArms ap .map_is_empty [x]) (fun v => HasTy E v .bool) := by
  post_go

theorem ar_map_contains (x k : Val) : Post L (evalPrimArms ap .map_contains [x, k]) (fun v => HasTy E v .bool) := by
  post_go

include ht

omit ht in
theorem get_opt_typed {m : Std.HashMap.Raw Key Val} {k : Key} (hwf : m.WF)
    (hm : HasTy E (.map m) (.map kt vt)) : HasTy E (.opt (m.get? k)) (.option vt) := by
  rw [Std.HashMap.Raw.get?_eq_getElem?]
  cases hg : m[k]? with
  | none => exact .none
  | some w => exact .some (map_get_typed hwf hm hg).2

theorem ar_map_get (x k : Val) (hm : HasTy E x (.map kt vt)) (hw : TopWF x) (hk : HasTy E k kt) :
    Post L (evalPrimArms ap .map_get [x, k]) (fun v => HasTy E v (.option vt)) :=
  post_keyed ht hm hw hk fun _ _ hwf hm' _ => post_pure (get_opt_typed hwf hm')

theorem ar_map_get_boxed (x k : Val) (hm : HasTy E x (.map kt vt)) (hw : TopWF x) (hk : HasTy E k kt) :
    Post L (evalPrimArms ap .map_get_boxed [x, k]) (fun v => HasTy E v (.option vt)) :=
  post_keyed ht hm hw hk fun _ _ hwf hm' _ => post_pure (get_opt_typed hwf hm')

theorem ar_map_get_present (x k : Val) (hm : HasTy E x (.map kt vt)) (hw : TopWF x) (hk : HasTy E k kt) :
    Post L (evalPrimArms ap .map_get_present [x, k]) (fun v => HasTy E v vt) := by
  refine post_keyed ht hm hw hk fun m k hwf hm' _ => ?_
  split
  rename_i hp
  cases hp
  split
  · rename_i w hg
    rw [Std.HashMap.Raw.get?_eq_getElem?] at hg
    exact post_pure (map_get_typed hwf hm' hg).2
  · exact post_failWith _

theorem ar_map_get_d (x k d : Val) (hm : HasTy E x (.map kt vt)) (hw : TopWF x) (hk : HasTy E k kt)
    (hd : HasTy E d vt) : Post L (evalPrimArms ap .map_get_d [x, k, d]) (fun v => HasTy E v vt) := by
  refine post_keyed ht hm hw hk fun m k hwf hm' _ => ?_
  split
  rename_i hp
  cases hp
  refine post_pure ?_
  rw [Std.HashMap.Raw.getD_eq_getD_getElem? hwf]
  cases hg : m[k]? with
  | none => exact hd
  | some w => exact (map_get_typed hwf hm' hg).2

theorem ar_map_insert (x k w : Val) (hm : HasTy E x (.map kt vt)) (hw : TopWF x) (hk : HasTy E k kt)
    (hv : HasTy E w vt) : Post L (evalPrimArms ap .map_insert [x, k, w]) (fun v => HasTy E v (.map kt vt)) :=
  post_keyed ht hm hw hk fun _ _ hwf hm' hk' => post_pure (hasTy_map_insert hwf hm' hk' hv)

theorem ar_map_insert_if_new (x k w : Val) (hm : HasTy E x (.map kt vt)) (hw : TopWF x)
    (hk : HasTy E k kt) (hv : HasTy E w vt) :
    Post L (evalPrimArms ap .map_insert_if_new [x, k, w]) (fun v => HasTy E v (.map kt vt)) :=
  post_keyed ht hm hw hk fun _ _ hwf hm' hk' => post_pure (hasTy_map_insertIfNew hwf hm' hk' hv)

theorem ar_map_erase (x k : Val) (hm : HasTy E x (.map kt vt)) (hw : TopWF x) (hk : HasTy E k kt) :
    Post L (evalPrimArms ap .map_erase [x, k]) (fun v => HasTy E v (.map kt vt)) :=
  post_keyed ht hm hw hk fun _ _ hwf hm' _ => post_pure (hasTy_map_erase hwf hm')

theorem ar_map_alter (f x k : Val) (hap : ApOk L E ap) (hm : HasTy E x (.map kt vt)) (hw : TopWF x)
    (hk : HasTy E k kt) (hf : HasTy E f (.fn [.option vt] (.option vt))) :
    Post L (evalPrimArms ap .map_alter [x, k, f]) (fun v => HasTy E v (.map kt vt)) := by
  refine post_keyed ht hm hw hk fun m k hwf hm' hk' => ?_
  refine post_bind (hasTy_fn1 hap hf (get_opt_typed hwf hm')) fun o ho =>
    post_bind (post_optOf_ty ho) fun r hr => post_pure ?_
  exact hasTy_rawAlter hwf hm' hk' fun w hw => hr w hw

theorem ar_map_alter_boxed (f x k : Val) (hap : ApOk L E ap) (hm : HasTy E x (.map kt vt)) (hw : TopWF x)
    (hk : HasTy E k kt) (hf : HasTy E f (.fn [.option vt] (.option vt))) :
    Post L (evalPrimArms ap .map_alter_boxed [x, k, f]) (fun v => HasTy E v (.map kt vt)) := by
  refine post_keyed ht hm hw hk fun m k hwf hm' hk' => ?_
  refine post_bind (hasTy_fn1 hap hf (get_opt_typed hwf hm')) fun o ho =>
    post_bind (post_optOf_ty ho) fun r hr => post_pure ?_
  exact hasTy_rawAlter hwf hm' hk' fun w hw => hr w hw

theorem ar_map_modify (f x k : Val) (hap : ApOk L E ap) (hm : HasTy E x (.map kt vt)) (hw : TopWF x)
    (hk : HasTy E k kt) (hf : HasTy E f (.fn [vt] vt)) :
    Post L (evalPrimArms ap .map_modify [x, k, f]) (fun v => HasTy E v (.map kt vt)) := by
  refine post_keyed ht hm hw hk fun m k hwf hm' hk' => ?_
  split
  rename_i hp
  cases hp
  split
  · rename_i u hg
    rw [Std.HashMap.Raw.get?_eq_getElem?] at hg
    refine post_bind (hasTy_fn1 hap hf (map_get_typed hwf hm' hg).2) fun r hr => post_pure ?_
    exact hasTy_rawModify hwf hm' hk' fun _ _ => hr
  · exact post_pure hm'

omit ht in
theorem ar_map_keys (x : Val) (hm : HasTy E x (.map kt vt)) (hw : TopWF x) :
    Post L (evalPrimArms ap .map_keys [x]) (fun v => HasTy E v (.list kt)) :=
  post_bind (post_mapOf_ty hm hw) fun m ⟨hwf, hm'⟩ => post_pure (.list fun y hy => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    exact keys_typed hwf (map_keys_typed hm') hk)

omit ht in
theorem ar_map_values (x : Val) (hm : HasTy E x (.map kt vt)) (hw : TopWF x) :
    Post L (evalPrimArms ap .map_values [x]) (fun v => HasTy E v (.list vt)) :=
  post_bind (post_mapOf_ty hm hw) fun m ⟨_, hm'⟩ => post_pure (.list fun y hy => by
    rw [values_eq] at hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    cases hm' with
    | map _ hv => exact hv p hp)

omit ht in
theorem ar_map_to_list (x : Val) (hm : HasTy E x (.map kt vt)) (hw : TopWF x) :
    Post L (evalPrimArms ap .map_to_list [x]) (fun v => HasTy E v (.list (.prod kt vt))) :=
  post_bind (post_mapOf_ty hm hw) fun m ⟨_, hm'⟩ => post_pure (.list fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    cases hm' with
    | map hk hv => exact .prod (hk p hp) (hv p hp))

omit ht in
theorem ar_map_inter (x y : Val) (hm : HasTy E x (.map kt vt)) (hw : TopWF x) :
    Post L (evalPrimArms ap .map_inter [x, y]) (fun v => HasTy E v (.map kt vt)) :=
  post_bind_any fun _ => post_bind (post_mapOf_ty hm hw) fun _ ⟨hwf, hm'⟩ =>
    post_pure (hasTy_map_filter hwf hm')

omit ht in
theorem ar_map_diff (x y : Val) (hm : HasTy E x (.map kt vt)) (hw : TopWF x) :
    Post L (evalPrimArms ap .map_diff [x, y]) (fun v => HasTy E v (.map kt vt)) :=
  post_bind_any fun _ => post_bind (post_mapOf_ty hm hw) fun _ ⟨hwf, hm'⟩ =>
    post_pure (hasTy_map_filter hwf hm')

omit ht in
theorem ar_map_filter (f x : Val) (hm : HasTy E x (.map kt vt)) (hw : TopWF x) :
    Post L (evalPrimArms ap .map_filter [f, x]) (fun v => HasTy E v (.map kt vt)) :=
  post_bind (post_mapOf_ty hm hw) fun _ ⟨hwf, hm'⟩ => post_bind_any fun _ =>
    post_pure (hasTy_map_filter hwf hm')

omit ht in
theorem ar_set_filter (f x : Val) (hm : HasTy E x (.map kt .unit)) (hw : TopWF x) :
    Post L (evalPrimArms ap .set_filter [f, x]) (fun v => HasTy E v (.map kt .unit)) :=
  post_bind (post_mapOf_ty hm hw) fun _ ⟨hwf, hm'⟩ => post_bind_any fun _ =>
    post_pure (hasTy_map_filter hwf hm')

end arms

theorem ar_map_all (x p : Val) : Post L (evalPrimArms ap .map_all [x, p]) (fun v => HasTy E v .bool) := by
  post_go

theorem ar_map_any (x p : Val) : Post L (evalPrimArms ap .map_any [x, p]) (fun v => HasTy E v .bool) := by
  post_go

theorem ar_set_all (x p : Val) : Post L (evalPrimArms ap .set_all [x, p]) (fun v => HasTy E v .bool) := by
  post_go

theorem ar_set_any (x p : Val) : Post L (evalPrimArms ap .set_any [x, p]) (fun v => HasTy E v .bool) := by
  post_go

theorem ar_set_eq (x y : Val) : Post L (evalPrimArms ap .set_eq [x, y]) (fun v => HasTy E v .bool) := by
  refine post_bind_any fun _ => post_bind_any fun _ => ?_
  dsimp only
  split
  · exact post_pure (.bool _)
  · exact post_pure (.bool _)

/-! ## The arms with a loop -/

theorem post_forIn {α β : Type} {I : β → Prop} {f : α → β → EvalM (ForInStep β)} :
    ∀ (xs : List α), (∀ x ∈ xs, ∀ b, I b → Post L (f x b) (fun r => I r.value)) →
      ∀ init, I init → Post L (forIn xs init f) I
  | [], _, init, h0 => by rw [List.forIn_nil]; exact post_pure h0
  | x :: xs, hf, init, h0 => by
    rw [List.forIn_cons]
    refine post_bind (hf x (List.mem_cons_self ..) init h0) fun r hr => ?_
    cases r with
    | done b => exact post_pure hr
    | yield b => exact post_forIn xs (fun y hy => hf y (List.mem_cons_of_mem _ hy)) b hr

/-- A loop's map so far: well formed and typed. -/
def MapInv (E : Typing.Env) (kt vt : Ty) (acc : Std.HashMap.Raw Key Val) : Prop :=
  acc.WF ∧ HasTy E (.map acc) (.map kt vt)

theorem insertNorm_inv {kt vt : Ty} (ht : keyTy kt = true) {acc : Std.HashMap.Raw Key Val} {k : Key}
    {v : Val} (h : MapInv E kt vt acc) (hk : HasTy E k.toVal kt) (hv : HasTy E v vt) :
    MapInv E kt vt (insertNorm acc k v) := by
  unfold insertNorm
  rw [mapKeyIn_typed h.1 ht (map_keys_typed h.2) hk]
  exact ⟨h.1.insert, hasTy_map_insert h.1 h.2 hk hv⟩

theorem post_never {α : Type} {Q : α → Prop} {g : PUnit → EvalM α} (msg : String) :
    Post L ((failWith msg : EvalM PUnit) >>= g) Q :=
  post_bind (P := fun _ => False) (post_failWith _) fun _ h => h.elim

/-- The pair loop of `ofList` and `insertMany`. -/
theorem post_pairLoop {kt vt : Ty} (ht : keyTy kt = true) (xs : List Val)
    (hxs : ElemsTy E xs (.prod kt vt)) (init : Std.HashMap.Raw Key Val) (h0 : MapInv E kt vt init)
    (what : String) :
    Post L (forIn xs init fun x acc =>
      match x with
      | .prod k v => do
        let kk ← keyOf k
        pure (ForInStep.yield (insertNorm acc kk v))
      | v => do
        failWith (toString what ++ toString v.describe)
        pure (ForInStep.yield acc)) (MapInv E kt vt) := by
  refine post_forIn xs (fun x hx acc hacc => ?_) init h0
  have hx' := hxs x hx
  split
  · cases hx' with
    | prod hk hv => exact post_bind (post_keyOf_ty ht hk) fun _ ⟨_, hkt⟩ => post_pure (insertNorm_inv ht hacc hkt hv)
  · exact post_never _

theorem ar_map_of_list {kt vt : Ty} (ht : keyTy kt = true) (x : Val) (h : HasTy E x (.list (.prod kt vt))) :
    Post L (evalPrimArms ap .map_of_list [x]) (fun v => HasTy E v (.map kt vt)) :=
  post_bind (post_listOf_ty (k := .list) h) fun xs hxs =>
    post_bind (post_pairLoop ht xs hxs ∅ ⟨Std.HashMap.Raw.WF.empty, hasTy_map_empty kt vt⟩ "HashMap.ofList of ")
      fun _ hacc => post_pure hacc.2

theorem ar_map_insert_many {kt vt : Ty} (ht : keyTy kt = true) (m x : Val) (hm : HasTy E m (.map kt vt))
    (hw : TopWF m) (h : HasTy E x (.list (.prod kt vt))) :
    Post L (evalPrimArms ap .map_insert_many [m, x]) (fun v => HasTy E v (.map kt vt)) :=
  post_bind (post_mapOf_ty hm hw) fun m0 h0 => post_bind (post_listOf_ty (k := .list) h) fun xs hxs =>
    post_bind (post_pairLoop ht xs hxs m0 h0 "HashMap.insertMany of ") fun _ hacc => post_pure hacc.2

theorem ar_map_union {kt vt : Ty} (ht : keyTy kt = true) (m n : Val) (hm : HasTy E m (.map kt vt))
    (hw : TopWF m) (hn : HasTy E n (.map kt vt)) (hwn : TopWF n) :
    Post L (evalPrimArms ap .map_union [m, n]) (fun v => HasTy E v (.map kt vt)) := by
  refine post_bind (post_mapOf_ty hm hw) fun m0 h0 => post_bind (post_mapOf_ty hn hwn) fun n0 ⟨_, hn0⟩ => ?_
  refine post_bind (post_forIn (I := MapInv E kt vt) _ (fun p hp acc hacc => ?_) m0 h0) fun _ hacc =>
    post_pure hacc.2
  cases hn0 with
  | map hk hv => exact post_pure (insertNorm_inv ht hacc (hk p hp) (hv p hp))

/-- The key loop of `HashSet.ofList` and `insertMany`. -/
theorem post_setLoop {kt : Ty} (ht : keyTy kt = true) (xs : List Val) (hxs : ElemsTy E xs kt)
    (init : Std.HashMap.Raw Key Val) (h0 : MapInv E kt .unit init) :
    Post L (forIn xs init fun x acc => do
        let kk ← keyOf x
        pure (ForInStep.yield (insertNorm acc kk Val.unit))) (MapInv E kt .unit) :=
  post_forIn xs (fun x hx _ hacc => post_bind (post_keyOf_ty ht (hxs x hx)) fun _ ⟨_, hkt⟩ =>
    post_pure (insertNorm_inv ht hacc hkt .unit)) init h0

theorem ar_set_of_list {kt : Ty} (ht : keyTy kt = true) {k : SeqK} (x : Val) (h : HasTy E x (k.ty kt)) :
    Post L (evalPrimArms ap .set_of_list [x]) (fun v => HasTy E v (.map kt .unit)) :=
  post_bind (post_listOf_ty h) fun xs hxs =>
    post_bind (post_setLoop ht xs hxs ∅ ⟨Std.HashMap.Raw.WF.empty, hasTy_map_empty kt .unit⟩)
      fun _ hacc => post_pure hacc.2

theorem ar_set_insert_many {kt : Ty} (ht : keyTy kt = true) {k : SeqK} (s x : Val)
    (hs : HasTy E s (.map kt .unit)) (hw : TopWF s) (h : HasTy E x (k.ty kt)) :
    Post L (evalPrimArms ap .set_insert_many [s, x]) (fun v => HasTy E v (.map kt .unit)) :=
  post_bind (post_mapOf_ty hs hw) fun m0 h0 => post_bind (post_listOf_ty h) fun xs hxs =>
    post_bind (post_setLoop ht xs hxs m0 h0) fun _ hacc => post_pure hacc.2

end Correctness.Eval.Typing
