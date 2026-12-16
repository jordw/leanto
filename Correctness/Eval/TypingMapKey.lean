import Correctness.Eval.TypingPost

/-!
# Keys of a map at its key type

A map's key type is `keyTy` (Leanto/IR/Typing.lean) (scalars and pairs of them; structure keys are
not covered yet). At such a type:

* a value of the type is a key (`Val.toKeyL`) whose value is itself
  (`key_of_hasTy`), whatever the program's layouts;
* `convertKeyLike` on two keys of the type returns the key unchanged
  (`convertKeyLike_self`);
* so `mapKeyIn`, on a map whose keys have the type and a key of the type,
  returns both unchanged (`mapKeyIn_typed`): the normalisation the evaluator
  applies to a numeral key does nothing to a typed one.
-/

namespace Correctness.Eval.Typing

open Leanto.IR Leanto.IR.Eval Leanto.IR.Typing Correctness.Eval

variable {E : Typing.Env}

theorem key_of_hasTy (lay : Layouts) : ∀ {t : Ty} {v : Val}, keyTy t = true → HasTy E v t →
    ∃ key, v.toKeyL lay = some key ∧ key.toVal = v ∧ HasTy E key.toVal t
  | .nat, _, _, .nat n => ⟨.nat n, by simp [Val.toKeyL], rfl, .nat n⟩
  | .int, _, _, .int i => ⟨.int i, by simp [Val.toKeyL], rfl, .int i⟩
  | .bounded _, _, _, .n53 n hn => ⟨.nat n, by simp [Val.toKeyL], rfl, .n53 n hn⟩
  | .bounded _, _, _, .i53 i hi => ⟨.int i, by simp [Val.toKeyL], rfl, .i53 i hi⟩
  | .uint _, _, _, .uint b n hb hn => ⟨.uint b n, by simp [Val.toKeyL], rfl, .uint b n hb hn⟩
  | .sint _, _, _, .sint b i hb hi => ⟨.sint b i, by simp [Val.toKeyL], rfl, .sint b i hb hi⟩
  | .bool, _, _, .bool x => ⟨.bool x, by simp [Val.toKeyL], rfl, .bool x⟩
  | .string, _, _, .str s => ⟨.str s, by simp [Val.toKeyL], rfl, .str s⟩
  | .char, _, _, .char c => ⟨.char c, by simp [Val.toKeyL], rfl, .char c⟩
  | .prod a b, _, hk, .prod hx hy => by
    simp only [keyTy, Bool.and_eq_true] at hk
    obtain ⟨k1, h1, e1, t1⟩ := key_of_hasTy lay hk.1 hx
    obtain ⟨k2, h2, e2, t2⟩ := key_of_hasTy lay hk.2 hy
    refine ⟨.prod k1 k2, ?_, by simp [Key.toVal, e1, e2], by rw [Key.toVal, e1, e2]; exact .prod hx hy⟩
    rw [Val.toKeyL, h1, h2]
    rfl

theorem wrapSigned_self {b : Nat} {i : Int} (hb : isWidth b = true) (hi : SIntIn b i) :
    wrapSigned b i = some i := by
  unfold isWidth at hb
  simp only [Bool.or_eq_true, beq_iff_eq] at hb
  obtain ⟨h1, h2⟩ := hi
  rcases hb with ((rfl | rfl) | rfl) | rfl
  · exact congrArg some (Int8.toInt_ofInt_of_le h1 h2)
  · exact congrArg some (Int16.toInt_ofInt_of_le h1 h2)
  · exact congrArg some (Int32.toInt_ofInt_of_le h1 h2)
  · exact congrArg some (Int64.toInt_ofInt_of_le h1 h2)

/-- A key whose value has a key type is a key of that shape. -/
theorem key_shape : ∀ {t : Ty} {k : Key}, HasTy E k.toVal t → keyTy t = true →
    ((t = .nat ∨ t = .bounded false) ∧ ∃ n, k = .nat n) ∨ ((t = .int ∨ t = .bounded true) ∧ ∃ i, k = .int i) ∨
    (∃ b n, t = .uint b ∧ k = .uint b n ∧ n < 2 ^ b) ∨
    (∃ b i, t = .sint b ∧ k = .sint b i ∧ isWidth b = true ∧ SIntIn b i) ∨
    (keyInt? k = none ∧ (t = .bool ∨ t = .string ∨ t = .char) ∧ (∀ tm, convertKeyLike tm k = k)) ∨
    (∃ a b k1 k2, t = .prod a b ∧ k = .prod k1 k2 ∧ HasTy E k1.toVal a ∧ HasTy E k2.toVal b ∧
      keyTy a = true ∧ keyTy b = true)
  | t, k, h, hk => by
    cases k with
    | nat n => cases h <;> simp_all [keyTy]
    | int i => cases h <;> simp_all [keyTy]
    | uint b n => cases h with | uint _ _ _ hn => exact .inr (.inr (.inl ⟨_, _, rfl, rfl, hn⟩))
    | sint b i => cases h with | sint _ _ hb hi => exact .inr (.inr (.inr (.inl ⟨_, _, rfl, rfl, hb, hi⟩)))
    | bool x =>
      cases h
      exact .inr (.inr (.inr (.inr (.inl ⟨rfl, .inl rfl, fun tm => by cases tm <;> simp [convertKeyLike, keyInt?]⟩))))
    | str s =>
      cases h with
      | strBuf => simp [keyTy] at hk
      | str => exact .inr (.inr (.inr (.inr (.inl ⟨rfl, .inr (.inl rfl), fun tm => by cases tm <;> simp [convertKeyLike, keyInt?]⟩))))
    | char c =>
      cases h
      exact .inr (.inr (.inr (.inr (.inl ⟨rfl, .inr (.inr rfl), fun tm => by cases tm <;> simp [convertKeyLike, keyInt?]⟩))))
    | prod k1 k2 =>
      cases h with
      | prod h1 h2 =>
        simp only [keyTy, Bool.and_eq_true] at hk
        exact .inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, rfl, rfl, h1, h2, hk.1, hk.2⟩))))
    | obj ty c idx fs => cases h <;> simp [keyTy] at hk

/-- `convertKeyLike` on two keys of a key type returns the key unchanged. -/
theorem convertKeyLike_self : ∀ {t : Ty} {tm k : Key}, keyTy t = true → HasTy E tm.toVal t →
    HasTy E k.toVal t → convertKeyLike tm k = k
  | t, tm, k, hk, htm, hkv => by
    rcases key_shape hkv hk with ⟨h0, n, rfl⟩ | ⟨h0, i, rfl⟩ | ⟨b, n, rfl, rfl, hn⟩ |
        ⟨b, i, rfl, rfl, hb, hi⟩ | ⟨_, _, hc⟩ | ⟨a, b, k1, k2, rfl, rfl, h1, h2, ha, hb⟩
    · rcases key_shape htm hk with ⟨_, m, rfl⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, (h | h | h), _⟩ |
          ⟨_, _, _, _, h, _⟩ <;> (try simp [convertKeyLike, keyInt?]) <;> (rcases h0 with rfl | rfl) <;>
        (try rcases h with h | h) <;> cases h
    · rcases key_shape htm hk with ⟨h, _⟩ | ⟨_, m, rfl⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, (h | h | h), _⟩ |
          ⟨_, _, _, _, h, _⟩ <;> (try simp [convertKeyLike, keyInt?]) <;> (rcases h0 with rfl | rfl) <;>
        (try rcases h with h | h) <;> cases h
    · rcases key_shape htm hk with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, m, h, rfl, _⟩ | ⟨_, _, h, _⟩ | ⟨_, (h | h | h), _⟩ | ⟨_, _, _, _, h, _⟩ <;>
        first | (rcases h with h | h <;> cases h) | cases h | skip
      try cases h
      simp only [convertKeyLike, keyInt?]
      have : (Int.ofNat n % 2 ^ b).toNat = n := by
        rw [Int.ofNat_eq_natCast, Int.emod_eq_of_lt (Int.natCast_nonneg n) (by exact_mod_cast hn)]
        exact Int.toNat_natCast n
      rw [this]
    · rcases key_shape htm hk with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, m, h, rfl, _⟩ | ⟨_, (h | h | h), _⟩ | ⟨_, _, _, _, h, _⟩ <;>
        first | (rcases h with h | h <;> cases h) | cases h | skip
      try cases h
      simp only [convertKeyLike, keyInt?, wrapSigned_self hb hi, Option.getD_some]
    · exact hc tm
    · rcases key_shape htm (by simp [keyTy, ha, hb]) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
          ⟨_, (h | h | h), _⟩ | ⟨_, _, m1, m2, h, rfl, g1, g2, _, _⟩ <;>
        first | (rcases h with h | h <;> cases h) | cases h | skip
      try cases h
      rw [convertKeyLike, convertKeyLike_self ha g1 h1, convertKeyLike_self hb g2 h2]

theorem keys_typed {m : Std.HashMap.Raw Key Val} {t : Ty} (hwf : m.WF)
    (hm : ∀ p ∈ m.toList, HasTy E p.1.toVal t) {k : Key} (hk : k ∈ m.keys) : HasTy E k.toVal t := by
  rw [← Std.HashMap.Raw.map_fst_toList_eq_keys hwf] at hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
  exact hm p hp

/-- `mapKeyIn` on a map whose keys have a key type, and a key of that type,
returns both unchanged. -/
theorem mapKeyIn_typed {m : Std.HashMap.Raw Key Val} {k : Key} {t : Ty} (hwf : m.WF)
    (ht : keyTy t = true) (hm : ∀ p ∈ m.toList, HasTy E p.1.toVal t) (hk : HasTy E k.toVal t) :
    mapKeyIn m k = (m, k) := by
  have hreb : ∀ tm : Key, HasTy E tm.toVal t →
      ((if m.toList.any (fun (s, _) => !(convertKeyLike tm s == s)) then
        Std.HashMap.Raw.ofList (m.toList.map fun (s, v) => (convertKeyLike tm s, v))
      else m), convertKeyLike tm k) = (m, k) := by
    intro tm htm
    have hany : (m.toList.any (fun (s, _) => !(convertKeyLike tm s == s))) = false := by
      rw [List.any_eq_false]
      intro ⟨s, v⟩ hp
      have := convertKeyLike_self ht htm (hm _ hp)
      simp only at this ⊢
      rw [this]
      simp
    rw [hany, convertKeyLike_self ht htm hk]
    rfl
  unfold mapKeyIn
  split
  · rename_i tm hf
    exact hreb tm (keys_typed hwf hm (List.mem_of_find?_eq_some hf))
  · split
    · exact hreb k hk
    · rfl

end Correctness.Eval.Typing
