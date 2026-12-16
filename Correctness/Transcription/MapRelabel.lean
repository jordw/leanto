import Std.Data.HashMap
import Lean
import Leanto.Denote

/-!
# A hash map relabelled: its keys and values mapped, its layout kept

The IR evaluator holds a `Std.HashMap` as its `Raw` (`Val.map`), keyed by
`Key`, with `Val` values; the transcription's map is a `Std.HashMap K V`. Link
1's value correspondence (`Leanto.Denote.enc`) maps one to the other entry by
entry, keeping every bucket where it is: `relabel φ ψ` maps each key by `φ` and
each value by `ψ`. Every operation of the map then commutes with `relabel`,
as long as `φ` keeps what the operations look at: the hash of a key and `==`
between keys (`KeyMap`). Each lemma below is one operation; they are proved
once here, for any `φ`, and the denotation instantiates them per key type
(Correctness/Transcription/Maps.lean).
-/

/-- A private constant of Std's hash map, by its module and its name: `expand`'s
loop (`Raw₀.expand.go`, a `where` of `expand`) and its equations are private
to Std.Data.DHashMap.Internal.Defs, and a private name is not an identifier. -/
syntax "std_private%" ident ident : term

open Lean Meta Elab Term in
elab_rules : term
  | `(std_private% $m:ident $n:ident) => do
    mkConstWithFreshMVarLevels ((Name.mkNum (`_private ++ m.getId) 0) ++ n.getId)

namespace Correctness.Transcription.MapRelabel

open Std.DHashMap.Internal

universe u v

variable {α α' : Type} {β β' : Type}

/-- `φ` keeps the hash of a key and `==` between keys. -/
structure KeyMap [BEq α] [Hashable α] [BEq α'] [Hashable α'] (φ : α → α') : Prop where
  hash_eq : ∀ a, hash (φ a) = hash a
  beq_eq : ∀ a b, (φ a == φ b) = (a == b)

open Leanto.Denote (relAL relabel)

section
variable [BEq α] [Hashable α] [BEq α'] [Hashable α'] {φ : α → α'} {ψ : β → β'}

theorem relAL_contains (hφ : KeyMap φ) (a : α) :
    ∀ l : AssocList α (fun _ => β), (relAL φ ψ l).contains (φ a) = l.contains a
  | .nil => rfl
  | .cons k _ l => by
    simp only [relAL, AssocList.contains, hφ.beq_eq, relAL_contains hφ a l]

theorem relAL_get? (hφ : KeyMap φ) (a : α) :
    ∀ l : AssocList α (fun _ => β), (relAL φ ψ l).get? (φ a) = (l.get? a).map ψ
  | .nil => rfl
  | .cons k _ l => by
    simp only [relAL, AssocList.get?, hφ.beq_eq]
    cases k == a
    · simp only [Bool.cond_false]; exact relAL_get? hφ a l
    · rfl

theorem relAL_getD (hφ : KeyMap φ) (a : α) (d : β) :
    ∀ l : AssocList α (fun _ => β), (relAL φ ψ l).getD (φ a) (ψ d) = ψ (l.getD a d)
  | .nil => rfl
  | .cons k _ l => by
    simp only [relAL, AssocList.getD, hφ.beq_eq]
    cases k == a
    · simp only [Bool.cond_false]; exact relAL_getD hφ a d l
    · rfl

theorem relAL_replace (hφ : KeyMap φ) (a : α) (b : β) :
    ∀ l : AssocList α (fun _ => β), (relAL φ ψ l).replace (φ a) (ψ b) = relAL φ ψ (l.replace a b)
  | .nil => rfl
  | .cons k _ l => by
    simp only [relAL, AssocList.replace, hφ.beq_eq]
    cases k == a
    · simp only [Bool.cond_false, relAL_replace hφ a b l]; rfl
    · rfl

theorem relAL_erase (hφ : KeyMap φ) (a : α) :
    ∀ l : AssocList α (fun _ => β), (relAL φ ψ l).erase (φ a) = relAL φ ψ (l.erase a)
  | .nil => rfl
  | .cons k _ l => by
    simp only [relAL, AssocList.erase, hφ.beq_eq]
    cases k == a
    · simp only [Bool.cond_false, relAL_erase hφ a l]; rfl
    · rfl

end

theorem relAL_toList (φ : α → α') (ψ : β → β') :
    ∀ l : AssocList α (fun _ => β), (relAL φ ψ l).toList = l.toList.map (fun e => ⟨φ e.1, ψ e.2⟩)
  | .nil => rfl
  | .cons _ _ l => by simp [relAL, AssocList.toList, relAL_toList φ ψ l]

/-- A fold over a relabelled bucket is a fold over the bucket, with the
relabelling done by the folded function. -/
theorem relAL_foldl {δ : Type} (φ : α → α') (ψ : β → β') (f : δ → α' → β' → δ) (g : δ → α → β → δ)
    (h : ∀ d a b, f d (φ a) (ψ b) = g d a b) :
    ∀ (l : AssocList α (fun _ => β)) (d : δ), (relAL φ ψ l).foldl f d = l.foldl g d
  | .nil, _ => rfl
  | .cons a b l, d => by
    have := relAL_foldl φ ψ f g h l (g d a b)
    simp only [AssocList.foldl, AssocList.foldlM, Id.run, bind, pure] at this ⊢
    rw [← h d a b] at this ⊢
    exact this

/-- A fold over a relabelled bucket, from a related start, ends related. -/
theorem relAL_foldl_sim {δ δ' : Type} (φ : α → α') (ψ : β → β') (R : δ → δ')
    (f : δ' → α' → β' → δ') (g : δ → α → β → δ) (h : ∀ d a b, f (R d) (φ a) (ψ b) = R (g d a b)) :
    ∀ (l : AssocList α (fun _ => β)) (d : δ), (relAL φ ψ l).foldl f (R d) = R (l.foldl g d)
  | .nil, _ => rfl
  | .cons a b l, d => by
    have := relAL_foldl_sim φ ψ R f g h l (g d a b)
    simp only [AssocList.foldl, AssocList.foldlM, relAL, Id.run, bind, pure] at this ⊢
    rw [h d a b]
    exact this

/-- A right fold over a relabelled bucket, from a related start, ends related. -/
theorem relAL_foldr_sim {δ δ' : Type} (φ : α → α') (ψ : β → β') (R : δ → δ')
    (f : α' → β' → δ' → δ') (g : α → β → δ → δ) (h : ∀ a b d, f (φ a) (ψ b) (R d) = R (g a b d)) :
    ∀ (l : AssocList α (fun _ => β)) (d : δ), (relAL φ ψ l).foldr f (R d) = R (l.foldr g d)
  | .nil, _ => rfl
  | .cons a b l, d => by
    have := relAL_foldr_sim φ ψ R f g h l d
    simp only [AssocList.foldr, AssocList.foldrM, relAL, Id.run, bind, pure] at this ⊢
    rw [this, h]

theorem relAL_length (φ : α → α') (ψ : β → β') (l : AssocList α (fun _ => β)) :
    (relAL φ ψ l).length = l.length :=
  relAL_foldl φ ψ _ _ (fun _ _ _ => rfl) l 0

/-! ## The bucket array -/

theorem relabel_size_buckets (φ : α → α') (ψ : β → β') (m : Std.DHashMap.Raw α (fun _ => β)) :
    (relabel φ ψ m).buckets.size = m.buckets.size := by
  simp [relabel]

/-- A `Raw₀` relabelled. -/
def rel0 (φ : α → α') (ψ : β → β') (m : Raw₀ α (fun _ => β)) : Raw₀ α' (fun _ => β') :=
  ⟨relabel φ ψ m.1, by rw [relabel_size_buckets]; exact m.2⟩

/-- The bucket of a hash depends on the number of buckets and the hash only. -/
theorem mkIdx_congr {sz sz' : Nat} {h : 0 < sz} {h' : 0 < sz'} {x x' : UInt64} (hs : sz = sz') (hx : x = x') :
    mkIdx sz h x = ⟨(mkIdx sz' h' x').1, hs ▸ (mkIdx sz' h' x').2⟩ := by
  subst hs; subst hx; rfl

theorem mkIdx_val {sz sz' : Nat} {h : 0 < sz} {h' : 0 < sz'} {x x' : UInt64} (hs : sz = sz') (hx : x = x') :
    (mkIdx sz h x).1 = (mkIdx sz' h' x').1 := by
  subst hs; subst hx; rfl

theorem getElem_idx {γ : Type} (xs : Array γ) {i j : Nat} (hij : i = j) (hi : i < xs.size) (hj : j < xs.size) :
    xs[i]'hi = xs[j]'hj := by subst hij; rfl

/-- The bucket of `φ a` in the relabelled array is the bucket of `a`, relabelled. -/
theorem bucket_rel {f : AssocList α (fun _ => β) → AssocList α' (fun _ => β')} [Hashable α] [Hashable α']
    {φ : α → α'} (hh : ∀ a, hash (φ a) = hash a) (bs : Array (AssocList α (fun _ => β))) (a : α)
    (h1 : 0 < (bs.map f).size) (h2 : 0 < bs.size) :
    (bs.map f)[(mkIdx (bs.map f).size h1 (hash (φ a))).1]'(mkIdx _ h1 _).2 =
      f (bs[(mkIdx bs.size h2 (hash a)).1]'(mkIdx _ h2 _).2) := by
  show (bs.map f)[(mkIdx (bs.map f).size h1 (hash (φ a))).1.toNat]'(mkIdx _ h1 _).2 =
    f (bs[(mkIdx bs.size h2 (hash a)).1.toNat]'(mkIdx _ h2 _).2)
  rw [Array.getElem_map]
  congr 1
  exact getElem_idx bs (by rw [mkIdx_val (Array.size_map ..) (hh a)]) _ _

theorem map_uset {γ δ : Type} (f : γ → δ) (xs : Array γ) (i : USize) (v : γ) (h : i.toNat < xs.size) :
    (xs.uset i v h).map f = (xs.map f).uset i (f v) (by simpa using h) := by
  simp [Array.uset, Array.map_set]

/-- `foldRev` (which `keys`, `toList` and `values` are) over a relabelled map. -/
theorem foldRev_rel {δ δ' : Type} (φ : α → α') (ψ : β → β') (R : δ → δ')
    (f : δ' → α' → β' → δ') (g : δ → α → β → δ) (h : ∀ d a b, f (R d) (φ a) (ψ b) = R (g d a b))
    (m : Std.DHashMap.Raw α (fun _ => β)) (d : δ) :
    Std.DHashMap.Raw.Internal.foldRev f (R d) (relabel φ ψ m) = R (Std.DHashMap.Raw.Internal.foldRev g d m) := by
  simp only [Std.DHashMap.Raw.Internal.foldRev, Std.DHashMap.Raw.Internal.foldRevM, relabel, Id.run]
  rw [Array.foldrM_map, Array.size_map, ← Array.foldrM_toList, ← Array.foldrM_toList]
  induction m.buckets.toList with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.foldrM_cons] at ih ⊢
    rw [ih]
    have := relAL_foldr_sim φ ψ R (fun a b d => f d a b) (fun a b d => g d a b) (fun a b d => h d a b) l
    simp only [AssocList.foldr, Id.run] at this
    exact this _
  all_goals simp

/-! ## The map's operations -/

section
variable [BEq α] [Hashable α] [BEq α'] [Hashable α'] {φ : α → α'} {ψ : β → β'}

/-- The bucket arrays of `expand`, relabelled. -/
def relD (φ : α → α') (ψ : β → β') (d : { d : Array (AssocList α (fun _ => β)) // 0 < d.size }) :
    { d : Array (AssocList α' (fun _ => β')) // 0 < d.size } :=
  ⟨d.1.map (relAL φ ψ), by simpa using d.2⟩

omit [BEq α] [BEq α'] in
theorem reinsertAux_rel (hh : ∀ a, hash (φ a) = hash a)
    (d : { d : Array (AssocList α (fun _ => β)) // 0 < d.size }) (a : α) (b : β) :
    Raw₀.reinsertAux hash (relD φ ψ d) (φ a) (ψ b) = relD φ ψ (Raw₀.reinsertAux hash d a b) := by
  obtain ⟨d, hd⟩ := d
  have hI : (mkIdx (d.map (relAL φ ψ)).size (by simpa using hd) (hash (φ a))).1 = (mkIdx d.size hd (hash a)).1 :=
    mkIdx_val (Array.size_map ..) (hh a)
  have hb := bucket_rel hh d a (by simpa using hd) hd (f := relAL φ ψ)
  apply Subtype.ext
  simp only [Raw₀.reinsertAux, relD, map_uset, relAL]
  simp only [Array.uset, hI]
  congr 2
  exact Array.getElem_map ..

omit [BEq α] [BEq α'] in
theorem expand_go_rel (hh : ∀ a, hash (φ a) = hash a) :
    ∀ (i : Nat) (src : Array (AssocList α (fun _ => β))) (t : { d : Array (AssocList α (fun _ => β)) // 0 < d.size }),
    (std_private% Std.Data.DHashMap.Internal.Defs Std.DHashMap.Internal.Raw₀.expand.go)
        i (src.map (relAL φ ψ)) (relD φ ψ t) =
      relD φ ψ ((std_private% Std.Data.DHashMap.Internal.Defs Std.DHashMap.Internal.Raw₀.expand.go) i src t) := by
  refine (std_private% Std.Data.DHashMap.Internal.Defs Std.DHashMap.Internal.Raw₀.expand.go.induct) _ ?_ ?_
  · intro i src t h es src' t' ih
    simp only [es, src', t'] at ih
    rw [std_private% Std.Data.DHashMap.Internal.Defs Std.DHashMap.Internal.Raw₀.expand.go.eq_def,
      std_private% Std.Data.DHashMap.Internal.Defs Std.DHashMap.Internal.Raw₀.expand.go.eq_def]
    have h' : i < (src.map (relAL φ ψ)).size := by simpa using h
    simp only [h, h', dite_true]
    have hs : (src.map (relAL φ ψ)).set i .nil h' = (src.set i .nil h).map (relAL φ ψ) := by
      simp [Array.map_set, relAL]
    have hf := relAL_foldl_sim φ ψ (relD φ ψ) (Raw₀.reinsertAux hash) (Raw₀.reinsertAux hash)
      (fun d a b => reinsertAux_rel hh d a b) src[i] t
    simp only [AssocList.foldl] at hf ⊢
    rw [hs, Array.getElem_map, hf]
    exact ih
  · intro i src t h
    rw [std_private% Std.Data.DHashMap.Internal.Defs Std.DHashMap.Internal.Raw₀.expand.go.eq_def,
      std_private% Std.Data.DHashMap.Internal.Defs Std.DHashMap.Internal.Raw₀.expand.go.eq_def]
    have h' : ¬ i < (src.map (relAL φ ψ)).size := by simpa using h
    simp only [h, h', dite_false]

omit [BEq α] [BEq α'] in
theorem expand_rel (hh : ∀ a, hash (φ a) = hash a) (d : { d : Array (AssocList α (fun _ => β)) // 0 < d.size }) :
    Raw₀.expand (relD φ ψ d) = relD φ ψ (Raw₀.expand d) := by
  obtain ⟨d, hd⟩ := d
  have hr : (⟨(d.map (relAL φ ψ)).propagateMark (Array.replicate ((d.map (relAL φ ψ)).size * 2) AssocList.nil),
      by simpa using Nat.mul_pos hd Nat.two_pos⟩ : { d : Array (AssocList α' (fun _ => β')) // 0 < d.size }) =
      relD φ ψ ⟨d.propagateMark (Array.replicate (d.size * 2) AssocList.nil), by simpa using Nat.mul_pos hd Nat.two_pos⟩ := by
    apply Subtype.ext
    simp [relD, relAL]
  simp only [Raw₀.expand, relD] at hr ⊢
  rw [hr]
  exact expand_go_rel (ψ := ψ) hh 0 d ⟨d.propagateMark (Array.replicate (d.size * 2) AssocList.nil), _⟩

/-- `expandIfNecessary` on a relabelled `Raw₀`. -/
theorem expandIfNecessary_rel (hh : ∀ a, hash (φ a) = hash a) (sz : Nat) (bs : Array (AssocList α (fun _ => β)))
    (bs' : Array (AssocList α' (fun _ => β'))) (he : bs' = bs.map (relAL φ ψ))
    (h1 : 0 < bs'.size) (h2 : 0 < bs.size) :
    (Raw₀.expandIfNecessary ⟨⟨sz, bs'⟩, h1⟩).1 =
      relabel φ ψ (Raw₀.expandIfNecessary ⟨⟨sz, bs⟩, h2⟩).1 := by
  subst he
  simp only [Raw₀.expandIfNecessary, Array.size_map]
  split
  · rfl
  · have := expand_rel (ψ := ψ) hh ⟨bs, h2⟩
    simp only [relD] at this
    rw [this]
    rfl

theorem contains_rel (hφ : KeyMap φ) (sz : Nat) (bs : Array (AssocList α (fun _ => β)))
    (h1 : 0 < (bs.map (relAL φ ψ)).size) (h2 : 0 < bs.size) (a : α) :
    Raw₀.contains ⟨⟨sz, bs.map (relAL φ ψ)⟩, h1⟩ (φ a) = Raw₀.contains ⟨⟨sz, bs⟩, h2⟩ a := by
  show ((bs.map (relAL φ ψ))[(mkIdx (bs.map (relAL φ ψ)).size h1 (hash (φ a))).1]'(mkIdx _ h1 _).2).contains (φ a) =
    (bs[(mkIdx bs.size h2 (hash a)).1]'(mkIdx _ h2 _).2).contains a
  rw [bucket_rel hφ.hash_eq bs a h1 h2, relAL_contains hφ]

theorem get?_rel (hφ : KeyMap φ) (sz : Nat) (bs : Array (AssocList α (fun _ => β)))
    (h1 : 0 < (bs.map (relAL φ ψ)).size) (h2 : 0 < bs.size) (a : α) :
    Raw₀.Const.get? ⟨⟨sz, bs.map (relAL φ ψ)⟩, h1⟩ (φ a) = (Raw₀.Const.get? ⟨⟨sz, bs⟩, h2⟩ a).map ψ := by
  show ((bs.map (relAL φ ψ))[(mkIdx (bs.map (relAL φ ψ)).size h1 (hash (φ a))).1]'(mkIdx _ h1 _).2).get? (φ a) =
    ((bs[(mkIdx bs.size h2 (hash a)).1]'(mkIdx _ h2 _).2).get? a).map ψ
  rw [bucket_rel hφ.hash_eq bs a h1 h2, relAL_get? hφ]

theorem getD_rel (hφ : KeyMap φ) (sz : Nat) (bs : Array (AssocList α (fun _ => β)))
    (h1 : 0 < (bs.map (relAL φ ψ)).size) (h2 : 0 < bs.size) (a : α) (d : β) :
    Raw₀.Const.getD ⟨⟨sz, bs.map (relAL φ ψ)⟩, h1⟩ (φ a) (ψ d) = ψ (Raw₀.Const.getD ⟨⟨sz, bs⟩, h2⟩ a d) := by
  show ((bs.map (relAL φ ψ))[(mkIdx (bs.map (relAL φ ψ)).size h1 (hash (φ a))).1]'(mkIdx _ h1 _).2).getD (φ a) (ψ d) =
    ψ ((bs[(mkIdx bs.size h2 (hash a)).1]'(mkIdx _ h2 _).2).getD a d)
  rw [bucket_rel hφ.hash_eq bs a h1 h2, relAL_getD hφ]

theorem insert_rel (hφ : KeyMap φ) (sz : Nat) (bs : Array (AssocList α (fun _ => β)))
    (h1 : 0 < (bs.map (relAL φ ψ)).size) (h2 : 0 < bs.size) (a : α) (b : β) :
    (Raw₀.insert ⟨⟨sz, bs.map (relAL φ ψ)⟩, h1⟩ (φ a) (ψ b)).1 = relabel φ ψ (Raw₀.insert ⟨⟨sz, bs⟩, h2⟩ a b).1 := by
  have hI : (mkIdx (bs.map (relAL φ ψ)).size h1 (hash (φ a))).1 = (mkIdx bs.size h2 (hash a)).1 :=
    mkIdx_val (Array.size_map ..) (hφ.hash_eq a)
  have hb := bucket_rel hφ.hash_eq bs a h1 h2 (f := relAL φ ψ)
  have hc : AssocList.contains (φ a) ((bs.map (relAL φ ψ))[(mkIdx (bs.map (relAL φ ψ)).size h1 (hash (φ a))).1]'(mkIdx _ h1 _).2) =
      AssocList.contains a (bs[(mkIdx bs.size h2 (hash a)).1]'(mkIdx _ h2 _).2) := by
    rw [hb, relAL_contains hφ]
  simp only [Raw₀.insert]
  cases hk : AssocList.contains a (bs[(mkIdx bs.size h2 (hash a)).1]'(mkIdx _ h2 _).2)
  · simp only [hc, hk, Bool.false_eq_true, ↓reduceIte]
    apply expandIfNecessary_rel hφ.hash_eq
    simp only [hb, map_uset, relAL]
    simp only [Array.uset, hI]
  · simp only [hc, hk, ↓reduceIte]
    simp only [relabel, hb, relAL_replace hφ, map_uset]
    simp only [relAL, Array.uset, hI]

theorem erase_rel (hφ : KeyMap φ) (sz : Nat) (bs : Array (AssocList α (fun _ => β)))
    (h1 : 0 < (bs.map (relAL φ ψ)).size) (h2 : 0 < bs.size) (a : α) :
    (Raw₀.erase ⟨⟨sz, bs.map (relAL φ ψ)⟩, h1⟩ (φ a)).1 = relabel φ ψ (Raw₀.erase ⟨⟨sz, bs⟩, h2⟩ a).1 := by
  have hI : (mkIdx (bs.map (relAL φ ψ)).size h1 (hash (φ a))).1 = (mkIdx bs.size h2 (hash a)).1 :=
    mkIdx_val (Array.size_map ..) (hφ.hash_eq a)
  have hb := bucket_rel hφ.hash_eq bs a h1 h2 (f := relAL φ ψ)
  have hc : AssocList.contains (φ a) ((bs.map (relAL φ ψ))[(mkIdx (bs.map (relAL φ ψ)).size h1 (hash (φ a))).1]'(mkIdx _ h1 _).2) =
      AssocList.contains a (bs[(mkIdx bs.size h2 (hash a)).1]'(mkIdx _ h2 _).2) := by
    rw [hb, relAL_contains hφ]
  simp only [Raw₀.erase]
  cases hk : AssocList.contains a (bs[(mkIdx bs.size h2 (hash a)).1]'(mkIdx _ h2 _).2)
  · simp only [hc, hk, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [hc, hk, ↓reduceIte]
    simp only [relabel, hb, relAL_erase hφ, map_uset]
    simp only [relAL, Array.uset, hI]


end

end Correctness.Transcription.MapRelabel
