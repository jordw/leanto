import Correctness.Eval.MapsOk
import Leanto.Denote

/-!
# Arguments from the encoding are `MapsOk`

The premise of the evaluator's preservation theorem, for the values a call
receives from the denotation's encoding (`enc`, `encs`, `encCtx`). The covered
types hold no map themselves; a map can come only from a user type's encoder
(`UEnc`), so that is the hypothesis: each user type's encoder gives `MapsOk`
values.
-/

namespace Correctness.Eval.MapsOk

open Leanto.IR Leanto.IR.Eval Leanto.Denote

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

theorem encs_ok {M : TyMap} (hU : ∀ n (x : (STy.user n).T M), MapsOk (UEnc (M n) x)) :
    ∀ (ts : List STy) (xs : Ts M ts), ∀ v ∈ encs M ts xs, MapsOk v
  | [], _ => by simp [encs]
  | t :: ts, x => by
    simp only [encs, List.mem_cons, forall_eq_or_imp]
    exact ⟨enc_ok hU t x.1, encs_ok hU ts x.2⟩

end Correctness.Eval.MapsOk
