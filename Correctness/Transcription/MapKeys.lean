import Leanto.Denote
import Correctness.Transcription.MapRelabel

/-!
# A map of a covered key type, as the evaluator holds it

`enc` of a `Std.HashMap K V` (`Leanto.Denote.encMap`) is the map relabelled,
each key by `KTy.toKey` and each value by its encoding (MapRelabel.lean). For
the map operations to commute with it, `toKey` must keep what they look at:
a key's hash (`toKey_hash`) and `==` (`toKey_beq`): `keyMap`. The evaluator
also reads every key into the kind of the keys already stored (`mapKeyIn`,
for numeric literals); on an encoded map and key that changes nothing
(`mapKeyIn_enc`), since every stored key and the incoming one are `toKey`s of
one key type (`convert_toKey`).
-/

namespace Correctness.Transcription.MapKeys

open Leanto.Denote Leanto.IR.Eval Leanto.IR
open Correctness.Transcription.MapRelabel

/-- A key's hash is the evaluator's hash of its `toKey`. -/
theorem toKey_hash : ∀ (k : KTy) (x : k.T), Key.hash (k.toKey x) = @hash k.T k.hashI x
  | .nat, _ => rfl
  | .int, _ => rfl
  | .string, _ => rfl
  | .bool, _ => rfl
  | .char, _ => rfl
  | .fixed .u8, x => by simp [KTy.toKey, Key.hash]
  | .fixed .u16, x => by simp [KTy.toKey, Key.hash]
  | .fixed .u32, x => by simp [KTy.toKey, Key.hash]
  | .fixed .u64, x => by simp [KTy.toKey, Key.hash]
  | .fixed .i8, x => by simp [KTy.toKey, Key.hash]
  | .fixed .i16, x => by simp [KTy.toKey, Key.hash]
  | .fixed .i32, x => by simp [KTy.toKey, Key.hash]
  | .fixed .i64, x => by simp [KTy.toKey, Key.hash]
  | .prod a b, x => by
    simp only [KTy.toKey, Key.hash, toKey_hash a, toKey_hash b]
    rfl

/-- `==` on keys is the evaluator's `==` on their `toKey`s. -/
theorem toKey_beq : ∀ (k : KTy) (x y : k.T), Key.beq (k.toKey x) (k.toKey y) = @BEq.beq k.T k.beqI x y
  | .nat, _, _ => rfl
  | .int, _, _ => rfl
  | .string, _, _ => rfl
  | .bool, _, _ => rfl
  | .char, _, _ => rfl
  | .fixed .u8, x, y => by
    show (UInt8.toNat x == UInt8.toNat y) = (@BEq.beq UInt8 _ x y)
    exact Bool.eq_iff_iff.mpr (by simp [UInt8.toNat_inj])
  | .fixed .u16, x, y => by
    show (UInt16.toNat x == UInt16.toNat y) = (@BEq.beq UInt16 _ x y)
    exact Bool.eq_iff_iff.mpr (by simp [UInt16.toNat_inj])
  | .fixed .u32, x, y => by
    show (UInt32.toNat x == UInt32.toNat y) = (@BEq.beq UInt32 _ x y)
    exact Bool.eq_iff_iff.mpr (by simp [UInt32.toNat_inj])
  | .fixed .u64, x, y => by
    show (UInt64.toNat x == UInt64.toNat y) = (@BEq.beq UInt64 _ x y)
    exact Bool.eq_iff_iff.mpr (by simp [UInt64.toNat_inj])
  | .fixed .i8, x, y => by
    show (Int8.toInt x == Int8.toInt y) = (@BEq.beq Int8 _ x y)
    exact Bool.eq_iff_iff.mpr (by simp [Int8.toInt_inj])
  | .fixed .i16, x, y => by
    show (Int16.toInt x == Int16.toInt y) = (@BEq.beq Int16 _ x y)
    exact Bool.eq_iff_iff.mpr (by simp [Int16.toInt_inj])
  | .fixed .i32, x, y => by
    show (Int32.toInt x == Int32.toInt y) = (@BEq.beq Int32 _ x y)
    exact Bool.eq_iff_iff.mpr (by simp [Int32.toInt_inj])
  | .fixed .i64, x, y => by
    show (Int64.toInt x == Int64.toInt y) = (@BEq.beq Int64 _ x y)
    exact Bool.eq_iff_iff.mpr (by simp [Int64.toInt_inj])
  | .prod a b, x, y => by
    simp only [KTy.toKey, Key.beq, toKey_beq a, toKey_beq b]
    rfl

/-- A key read in the kind of another key of its type is itself. -/
theorem convert_toKey : ∀ (k : KTy) (a b : k.T), convertKeyLike (k.toKey a) (k.toKey b) = k.toKey b
  | .nat, a, b => by simp [KTy.toKey, convertKeyLike, keyInt?]
  | .int, a, b => by simp [KTy.toKey, convertKeyLike, keyInt?]
  | .string, a, b => by simp [KTy.toKey, convertKeyLike]
  | .bool, a, b => by simp [KTy.toKey, convertKeyLike]
  | .char, a, b => by simp [KTy.toKey, convertKeyLike]
  | .fixed .u8, a, b => by
    have := UInt8.toNat_lt b
    simp [KTy.toKey, convertKeyLike, keyInt?]; omega
  | .fixed .u16, a, b => by
    have := UInt16.toNat_lt b
    simp [KTy.toKey, convertKeyLike, keyInt?]; omega
  | .fixed .u32, a, b => by
    have := UInt32.toNat_lt b
    simp [KTy.toKey, convertKeyLike, keyInt?]; omega
  | .fixed .u64, a, b => by
    have := UInt64.toNat_lt b
    simp [KTy.toKey, convertKeyLike, keyInt?]; omega
  | .fixed .i8, a, b => by simp [KTy.toKey, convertKeyLike, keyInt?, wrapSigned, sops, mkSOps]
  | .fixed .i16, a, b => by simp [KTy.toKey, convertKeyLike, keyInt?, wrapSigned, sops, mkSOps]
  | .fixed .i32, a, b => by simp [KTy.toKey, convertKeyLike, keyInt?, wrapSigned, sops, mkSOps]
  | .fixed .i64, a, b => by simp [KTy.toKey, convertKeyLike, keyInt?, wrapSigned, sops, mkSOps]
  | .prod p q, a, b => by
    simp only [KTy.toKey]
    rw [convertKeyLike, convert_toKey p, convert_toKey q]

/-- The entries of a relabelled map, in their order. -/
theorem toList_relabel {α α' β β' : Type} (φ : α → α') (ψ : β → β') (m : Std.DHashMap.Raw α (fun _ => β)) :
    (Std.HashMap.Raw.toList (⟨relabel φ ψ m⟩ : Std.HashMap.Raw α' β')) =
      (Std.HashMap.Raw.toList (⟨m⟩ : Std.HashMap.Raw α β)).map (fun p => (φ p.1, ψ p.2)) := by
  simp only [Std.HashMap.Raw.toList, Std.DHashMap.Raw.Const.toList]
  exact foldRev_rel φ ψ (List.map (fun p : α × β => (φ p.1, ψ p.2))) _ _ (fun _ _ _ => rfl) m []

/-- The keys of a relabelled map, in their order. -/
theorem keys_relabel {α α' β β' : Type} (φ : α → α') (ψ : β → β') (m : Std.DHashMap.Raw α (fun _ => β)) :
    (Std.HashMap.Raw.keys (⟨relabel φ ψ m⟩ : Std.HashMap.Raw α' β')) =
      (Std.HashMap.Raw.keys (⟨m⟩ : Std.HashMap.Raw α β)).map φ := by
  simp only [Std.HashMap.Raw.keys, Std.DHashMap.Raw.keys]
  exact foldRev_rel φ ψ (List.map φ) _ _ (fun _ _ _ => rfl) m []

/-- An encoded map and key are in one kind: `mapKeyIn` changes neither. -/
theorem mapKeyIn_enc (k : KTy) {β : Type} (ψ : β → Val) (m : Std.DHashMap.Raw k.T (fun _ => β)) (x : k.T) :
    mapKeyIn ⟨relabel k.toKey ψ m⟩ (k.toKey x) = (⟨relabel k.toKey ψ m⟩, k.toKey x) := by
  have hall : ∀ a : k.T, (Std.HashMap.Raw.toList (⟨relabel k.toKey ψ m⟩ : Std.HashMap.Raw Key Val)).any
      (fun (s, _) => !(convertKeyLike (k.toKey a) s == s)) = false := by
    intro a
    rw [toList_relabel]
    simp [convert_toKey]
  unfold mapKeyIn
  split
  · rename_i tmpl ht
    have hm := List.mem_of_find?_eq_some ht
    rw [keys_relabel, List.mem_map] at hm
    obtain ⟨a, -, rfl⟩ := hm
    simp only [hall, convert_toKey]
    rfl
  · split
    · simp only [hall, convert_toKey]; rfl
    · rfl

/-- `toKey` keeps what a hash map looks at. -/
theorem keyMap (k : KTy) : KeyMap (α := k.T) (α' := Key) k.toKey where
  hash_eq := toKey_hash k
  beq_eq := toKey_beq k

/-- An encoded key argument is read as its key. -/
theorem toKeyL_enc (M : TyMap) (lay : Layouts) : ∀ (k : KTy) (y : (k.toSTy).T M),
    Val.toKeyL lay (enc M k.toSTy y) = some (k.toKey (k.ofS M y))
  | .nat, _ | .int, _ | .string, _ | .bool, _ | .char, _ => by
    simp only [KTy.toSTy, enc]; unfold Val.toKeyL; rfl
  | .fixed .u8, _ | .fixed .u16, _ | .fixed .u32, _ | .fixed .u64, _
  | .fixed .i8, _ | .fixed .i16, _ | .fixed .i32, _ | .fixed .i64, _ => by
    simp only [KTy.toSTy, enc, FW.val]; unfold Val.toKeyL; rfl
  | .prod a b, y => by
    simp only [KTy.toSTy, enc]
    rw [Val.toKeyL]
    simp [toKeyL_enc M lay a, toKeyL_enc M lay b, KTy.toKey]

/-- `==` on a key type is equality. -/
theorem lawfulK : (k : KTy) → @LawfulBEq k.T k.beqI
  | .nat => inferInstance | .int => inferInstance | .string => inferInstance
  | .bool => inferInstance | .char => inferInstance
  | .fixed .u8 => inferInstance | .fixed .u16 => inferInstance
  | .fixed .u32 => inferInstance | .fixed .u64 => inferInstance
  | .fixed .i8 => inferInstance | .fixed .i16 => inferInstance
  | .fixed .i32 => inferInstance | .fixed .i64 => inferInstance
  | .prod a b => by
    letI := a.beqI; letI := b.beqI; letI := lawfulK a; letI := lawfulK b
    exact inferInstance

/-- Replacing a key of a set by an equal key changes nothing. -/
theorem replace_unit {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ l : Std.DHashMap.Internal.AssocList α (fun _ => Unit), l.replace a () = l
  | .nil => rfl
  | .cons k v l => by
    simp only [Std.DHashMap.Internal.AssocList.replace]
    cases hk : k == a with
    | true => rw [eq_of_beq hk]; rfl
    | false => simp only [Bool.cond_false]; rw [replace_unit a l]

/-- On a set (a map to `Unit`) with a lawful `==`, `insert` is `insertIfNew`:
the evaluator runs the first for `HashSet.insert` (`map_insert`), Lean the
second. -/
theorem insert_unit {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (m : Std.DHashMap.Internal.Raw₀ α (fun _ => Unit)) (a : α) :
    Std.DHashMap.Internal.Raw₀.insert m a () = Std.DHashMap.Internal.Raw₀.insertIfNew m a () := by
  obtain ⟨⟨sz, bs⟩, hm⟩ := m
  simp only [Std.DHashMap.Internal.Raw₀.insert, Std.DHashMap.Internal.Raw₀.insertIfNew]
  split
  · apply Subtype.ext
    simp only [replace_unit, Array.uset]
    simp
  · rfl

/-! ## The map's operations, on an encoded map -/

section
variable (k : KTy) {β : Type} (ψ : β → Val)

/-- The evaluator's map of a Lean map. -/
abbrev rmap (m : @Std.HashMap k.T β k.beqI k.hashI) : Std.HashMap.Raw Key Val :=
  ⟨relabel k.toKey ψ m.inner.inner⟩

theorem rmap_size_pos (m : @Std.HashMap k.T β k.beqI k.hashI) :
    0 < (relabel k.toKey ψ m.inner.inner).buckets.size := by
  simpa [relabel] using m.inner.2.size_buckets_pos

theorem insert_enc (m : @Std.HashMap k.T β k.beqI k.hashI) (a : k.T) (b : β) :
    (rmap k ψ m).insert (k.toKey a) (ψ b) = rmap k ψ (m.insert a b) := by
  simp only [rmap, Std.HashMap.Raw.insert, Std.DHashMap.Raw.insert, rmap_size_pos, ↓reduceDIte,
    Std.HashMap.insert, Std.DHashMap.insert]
  congr 1
  exact insert_rel (keyMap k) _ _ _ _ a b

theorem erase_enc (m : @Std.HashMap k.T β k.beqI k.hashI) (a : k.T) :
    (rmap k ψ m).erase (k.toKey a) = rmap k ψ (m.erase a) := by
  simp only [rmap, Std.HashMap.Raw.erase, Std.DHashMap.Raw.erase, rmap_size_pos, ↓reduceDIte,
    Std.HashMap.erase, Std.DHashMap.erase]
  congr 1
  exact erase_rel (keyMap k) _ _ _ _ a

theorem contains_enc (m : @Std.HashMap k.T β k.beqI k.hashI) (a : k.T) :
    (rmap k ψ m).contains (k.toKey a) = m.contains a := by
  simp only [Std.HashMap.Raw.contains, Std.DHashMap.Raw.contains, rmap_size_pos, ↓reduceDIte,
    Std.HashMap.contains, Std.DHashMap.contains]
  exact contains_rel (keyMap k) _ _ _ _ a

theorem get?_enc (m : @Std.HashMap k.T β k.beqI k.hashI) (a : k.T) :
    (rmap k ψ m).get? (k.toKey a) = (m.get? a).map ψ := by
  simp only [Std.HashMap.Raw.get?, Std.DHashMap.Raw.Const.get?, rmap_size_pos, ↓reduceDIte,
    Std.HashMap.get?, Std.DHashMap.Const.get?]
  exact get?_rel (keyMap k) _ _ _ _ a

theorem getD_enc (m : @Std.HashMap k.T β k.beqI k.hashI) (a : k.T) (d : β) :
    (rmap k ψ m).getD (k.toKey a) (ψ d) = ψ (m.getD a d) := by
  simp only [Std.HashMap.Raw.getD, Std.DHashMap.Raw.Const.getD, rmap_size_pos, ↓reduceDIte,
    Std.HashMap.getD, Std.DHashMap.Const.getD]
  exact getD_rel (keyMap k) _ _ _ _ a d

theorem size_enc (m : @Std.HashMap k.T β k.beqI k.hashI) : (rmap k ψ m).size = m.size := rfl

theorem isEmpty_enc (m : @Std.HashMap k.T β k.beqI k.hashI) : (rmap k ψ m).isEmpty = m.isEmpty := rfl

theorem empty_enc : (∅ : Std.HashMap.Raw Key Val) = rmap k ψ (∅ : @Std.HashMap k.T β k.beqI k.hashI) := by
  simp only [rmap, relabel]
  show (⟨⟨0, Array.replicate _ Std.DHashMap.Internal.AssocList.nil⟩⟩ : Std.HashMap.Raw Key Val) =
    ⟨⟨0, (Array.replicate _ Std.DHashMap.Internal.AssocList.nil).map _⟩⟩
  rw [Array.map_replicate]
  rfl

/-- The evaluator's set of a Lean set: its map to `unit`. -/
theorem encSet_eq (m : @Std.HashSet k.T k.beqI k.hashI) :
    encSet k m = .map (rmap k (fun _ => Val.unit) m.inner) := rfl

theorem set_insert_enc (m : @Std.HashSet k.T k.beqI k.hashI) (a : k.T) :
    (rmap k (fun _ => Val.unit) m.inner).insert (k.toKey a) .unit = rmap k (fun _ => Val.unit) (m.insert a).inner := by
  letI := lawfulK k
  rw [insert_enc k (fun _ => Val.unit) m.inner a ()]
  simp only [Std.HashSet.insert, Std.HashMap.insert, Std.HashMap.insertIfNew, Std.DHashMap.insert,
    Std.DHashMap.insertIfNew, insert_unit]

end

end Correctness.Transcription.MapKeys
