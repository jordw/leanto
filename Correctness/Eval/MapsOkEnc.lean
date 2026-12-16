import Correctness.Eval.MapsOk
import Correctness.Transcription.MapKeys

/-!
# Arguments from the encoding are `MapsOk`

The premise of the evaluator's preservation theorem, for the values a call
receives from the denotation's encoding (`enc`, `encs`). A Lean `HashMap` or
`HashSet` is encoded by relabelling its buckets in place (`encMap`, `encSet`):
the relabelled map is well formed because `KTy.toKey` keeps hashes and `==`
(`toKey_hash`, `toKey_beq`), so the source map's invariant (`Raw.WFImp`)
carries over (`relabel_wfImp`). A user type's encoder (`UEnc`) is arbitrary,
so that is the one hypothesis: each user type's encoder gives `MapsOk` values.
-/

namespace Correctness.Eval.MapsOk

open Leanto.IR Leanto.IR.Eval Leanto.Denote

section Relabel

open Std.DHashMap.Internal
open Correctness.Transcription.MapRelabel (relAL_toList)

variable {α α' β β' : Type} [BEq α] [Hashable α] [BEq α'] [Hashable α']

omit [BEq α] [Hashable α] [BEq α'] [Hashable α'] in
theorem toListModel_relabel (φ : α → α') (ψ : β → β') (m : Std.DHashMap.Raw α (fun _ => β)) :
    toListModel (relabel φ ψ m).buckets = (toListModel m.buckets).map (fun e => ⟨φ e.1, ψ e.2⟩) := by
  simp only [toListModel, relabel, Array.toList_map, List.flatMap_map, relAL_toList, List.map_flatMap]

omit [BEq α] [Hashable α] [BEq α'] [Hashable α'] in
theorem keys_map (φ : α → α') (ψ : β → β') :
    ∀ l : List ((_ : α) × β), Std.Internal.List.keys (l.map (fun e => (⟨φ e.1, ψ e.2⟩ : (_ : α') × β'))) =
      (Std.Internal.List.keys l).map φ
  | [] => rfl
  | e :: l => by simp [Std.Internal.List.keys, keys_map φ ψ l]

/-- Relabelling with a key map that keeps hashes and `==` keeps a hash map's
invariant. -/
theorem relabel_wfImp {φ : α → α'} (ψ : β → β') (hh : ∀ a, hash (φ a) = hash a)
    (hb : ∀ a b, (φ a == φ b) = (a == b)) {m : Std.DHashMap.Raw α (fun _ => β)}
    (h : Raw.WFImp m) : Raw.WFImp (relabel φ ψ m) where
  buckets_hash_self := by
    refine ⟨fun i hi => ⟨fun hs p hp => ?_⟩⟩
    have hi' : i < m.buckets.size := by simpa [relabel] using hi
    have e : (relabel φ ψ m).buckets[i] = relAL φ ψ m.buckets[i] := by simp [relabel]
    rw [e, relAL_toList, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hs' : 0 < m.buckets.size := by simpa [relabel] using hs
    have := (h.buckets_hash_self.hashes_to i hi').hash_self hs' q hq
    rw [← this]
    simp only [hh]
    exact congrArg USize.toNat
      (Correctness.Transcription.MapRelabel.mkIdx_val (by simp [relabel]) rfl)
  size_eq := by
    rw [toListModel_relabel, List.length_map, ← h.size_eq]; rfl
  distinct := by
    refine ⟨?_⟩
    rw [toListModel_relabel, keys_map]
    refine List.Pairwise.map _ (fun a b hab => ?_) h.distinct.distinct
    rw [hb]; exact hab

end Relabel

theorem relabel_wf (k : KTy) {β : Type} (ψ : β → Val) (m : @Std.HashMap k.T β k.beqI k.hashI) :
    (⟨relabel k.toKey ψ m.inner.inner⟩ : Std.HashMap.Raw Key Val).WF := by
  letI := k.beqI; letI := k.hashI; haveI := Correctness.Transcription.MapKeys.lawfulK k
  refine ⟨.wf ?_ (by
    intros
    exact relabel_wfImp ψ (fun a => Correctness.Transcription.MapKeys.toKey_hash k a)
      (fun a b => Correctness.Transcription.MapKeys.toKey_beq k a b)
      (Std.DHashMap.Internal.Raw.WF.out m.inner.2))⟩
  simpa [relabel] using m.inner.2.size_buckets_pos

theorem encMap_ok (k : KTy) {β : Type} (ψ : β → Val) (hψ : ∀ b, MapsOk (ψ b))
    (m : @Std.HashMap k.T β k.beqI k.hashI) : MapsOk (encMap k ψ m) := by
  refine map_iff.mpr ⟨relabel_wf k ψ m, ?_⟩
  intro p hp
  rw [Correctness.Transcription.MapKeys.toList_relabel, List.mem_map] at hp
  obtain ⟨q, -, rfl⟩ := hp
  exact hψ q.2

theorem encSet_ok (k : KTy) (m : @Std.HashSet k.T k.beqI k.hashI) : MapsOk (encSet k m) :=
  encMap_ok k (fun _ => Val.unit) (fun _ => unit) m.inner

theorem fw_val_ok (k : FW) (x : k.T) : MapsOk (k.val x) := by
  cases k <;> simp [FW.val]

theorem enc_ok {M : TyMap} (hU : ∀ n (x : (STy.user n).T M), MapsOk (UEnc (M n) x)) :
    ∀ (t : STy) (x : t.T M), MapsOk (enc M t x)
  | .nat, _ | .int, _ | .bool, _ | .string, _ | .unit, _ | .float, _ | .char, _ => by simp [enc]
  | .list t, xs => by
    simp only [enc, list_iff, List.mem_map]
    rintro _ ⟨x, -, rfl⟩
    exact enc_ok hU t x
  | .array t, xs => by
    simp only [enc, array_iff]
    intro v hv
    obtain ⟨x, -, rfl⟩ := Array.mem_map.mp (Array.mem_def.mpr hv)
    exact enc_ok hU t x
  | .option t, o => by
    simp only [enc, opt_iff, Option.map_eq_some_iff]
    rintro _ ⟨x, -, rfl⟩
    exact enc_ok hU t x
  | .prod a b, x => by
    simp only [enc, prod_iff]
    exact ⟨enc_ok hU a x.1, enc_ok hU b x.2⟩
  | .user n, x => hU n x
  | .fixed k, x => fw_val_ok k x
  | .hmap k v, m => encMap_ok k (enc M v) (enc_ok hU v) m
  | .hset k, m => encSet_ok k m

theorem encs_ok {M : TyMap} (hU : ∀ n (x : (STy.user n).T M), MapsOk (UEnc (M n) x)) :
    ∀ (ts : List STy) (xs : Ts M ts), ∀ v ∈ encs M ts xs, MapsOk v
  | [], _ => by simp [encs]
  | t :: ts, x => by
    simp only [encs, List.mem_cons, forall_eq_or_imp]
    exact ⟨enc_ok hU t x.1, encs_ok hU ts x.2⟩

#print axioms encs_ok

end Correctness.Eval.MapsOk
