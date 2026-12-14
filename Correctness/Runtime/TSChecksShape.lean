import Correctness.Runtime.TSChecks

/-!
# `runtime/ts/runtime.ts`: the shape checks, the string checks, and the host-effect helpers

The checks that look at the kind of a host value (`ckBool`, `ckUnit`, `ckFn`, `ckObj`, `ckArr`,
`ckPair`, `ckExcept`, `ckMap`, `ckTreeMap`) and the string checks `ckStr`, `ckChar`: each
accepts exactly the values of its Lean type. The host values are the model `HV` (trusted:
`typeof`, `Array.isArray`, `instanceof`, `Object.hasOwn` of ECMA-262 are the constructors'
tests). `panicUnless`, `unreachable`, `badTag`, `consumeArg`, `consumeRet`: what they return.
-/

namespace Correctness.Runtime.TSString

/-- -- model: the host values the shape checks tell apart. -/
inductive HV
  | big (v : Int)
  | num (o : Option Int)
  | bool (b : Bool)
  | undef
  | null
  | str (A : Units)
  | arr (n : Nat)
  | obj (hasOk hasErr : Bool)
  | fn
  | hashMap
  | treeMap

/- source: runtime/ts/runtime.ts
export function ckBool(v: unknown, p: string, f = ""): void {
  if (typeof v !== "boolean") argError(p + f, "a Bool (a boolean)", v);
}
-/
def ckBoolOk : HV → Bool
  | .bool _ => true
  | _ => false

theorem ckBool_iff (v : HV) : ckBoolOk v = true ↔ ∃ b : Bool, v = .bool b := by
  cases v <;> simp [ckBoolOk]

/- source: runtime/ts/runtime.ts
export function ckUnit(v: unknown, p: string, f = ""): void {
  if (v !== undefined) argError(p + f, "Unit (undefined)", v);
}
-/
def ckUnitOk : HV → Bool
  | .undef => true
  | _ => false

theorem ckUnit_iff (v : HV) : ckUnitOk v = true ↔ v = .undef := by
  cases v <;> simp [ckUnitOk]

/- source: runtime/ts/runtime.ts
export function ckFn(v: unknown, p: string, f = ""): void {
  if (typeof v !== "function") argError(p + f, "a function", v);
}
-/
def ckFnOk : HV → Bool
  | .fn => true
  | _ => false

theorem ckFn_iff (v : HV) : ckFnOk v = true ↔ v = .fn := by
  cases v <;> simp [ckFnOk]

/- source: runtime/ts/runtime.ts
export function ckObj(v: unknown, p: string, f = ""): { readonly [k: string]: unknown } {
  if (typeof v !== "object" || v === null || Array.isArray(v)) argError(p + f, "an object", v);
  return v as { readonly [k: string]: unknown };
}
-/
/-- An object here is a non-null, non-array `object`: a structure, union value, `Some`, `Except`
(and, by `typeof`, also a `Map` or `TreeMap`). -/
def ckObjOk : HV → Bool
  | .obj _ _ => true
  | .hashMap => true
  | .treeMap => true
  | _ => false

theorem ckObj_iff (v : HV) : ckObjOk v = true ↔ (∃ a b, v = .obj a b) ∨ v = .hashMap ∨ v = .treeMap := by
  cases v <;> simp [ckObjOk]

/- source: runtime/ts/runtime.ts
export function ckArr(v: unknown, p: string, f = ""): readonly unknown[] {
  if (!Array.isArray(v)) argError(p + f, "an array", v);
  return v;
}
-/
def ckArrOk : HV → Bool
  | .arr _ => true
  | _ => false

theorem ckArr_iff (v : HV) : ckArrOk v = true ↔ ∃ n, v = .arr n := by
  cases v <;> simp [ckArrOk]

/- source: runtime/ts/runtime.ts
export function ckPair(v: unknown, p: string, f = ""): readonly unknown[] {
  if (!Array.isArray(v) || v.length !== 2) argError(p + f, "a pair (an array of 2)", v);
  return v;
}
-/
def ckPairOk : HV → Bool
  | .arr n => decide (n = 2)
  | _ => false

theorem ckPair_iff (v : HV) : ckPairOk v = true ↔ v = .arr 2 := by
  cases v <;> simp [ckPairOk]

/- source: runtime/ts/runtime.ts
export function ckExcept(v: unknown, p: string, f = ""): boolean {
  const o = ckObj(v, p, f);
  if (Object.hasOwn(o, "ok")) return true;
  if (Object.hasOwn(o, "error")) return false;
  return argError(p + f, "an Except ({ ok } or { error })", v);
}
-/
/-- `none` is the thrown `TypeError`. -/
def ckExceptRes : HV → Option Bool
  | .obj ok err => if ok then some true else if err then some false else none
  | _ => none

theorem ckExcept_iff (v : HV) (b : Bool) :
    ckExceptRes v = some b ↔ ∃ ok err, v = .obj ok err ∧ ((ok = true ∧ b = true) ∨ (ok = false ∧ err = true ∧ b = false)) := by
  cases v with
  | obj ok err => cases ok <;> cases err <;> cases b <;> simp [ckExceptRes]
  | _ => simp [ckExceptRes]

/- source: runtime/ts/runtime.ts
export function ckTreeMap(v: unknown, p: string, f = ""): TreeMap<unknown, unknown> {
  if (!(v instanceof TreeMap)) argError(p + f, "a TreeMap (rt.treeMapOf)", v);
  return v as TreeMap<unknown, unknown>;
}
-/
def ckTreeMapOk : HV → Bool
  | .treeMap => true
  | _ => false

theorem ckTreeMap_iff (v : HV) : ckTreeMapOk v = true ↔ v = .treeMap := by
  cases v <;> simp [ckTreeMapOk]

/- source: runtime/ts/runtime.ts
export function ckMap(v: unknown, p: string, f = ""): ReadonlyMap<unknown, unknown> {
  if (!(v instanceof Map) && !(v instanceof PMap)) argError(p + f, "a HashMap (rt.mapOf)", v);
  return v as ReadonlyMap<unknown, unknown>;
}
-/
def ckMapOk : HV → Bool
  | .hashMap => true
  | _ => false

theorem ckMap_iff (v : HV) : ckMapOk v = true ↔ v = .hashMap := by
  cases v <;> simp [ckMapOk]

/- source: runtime/ts/runtime.ts
export function ckStr(v: unknown, p: string, f = ""): void {
  if (typeof v !== "string") argError(p + f, "a String (a string)", v);
  if (!wellFormed(v)) {
    throw new RangeError(`leanto: ${p + f}: a string with a lone surrogate is not a Lean String`);
  }
}
-/
/-- -- model: `wellFormed(s)` is `wf` on the units (the host `isWellFormed` for long strings is
the same predicate: ECMA-262 `String.prototype.isWellFormed`). -/
def ckStrOk : HV → Bool
  | .str A => wf A
  | _ => false

/-- `ckStr` accepts exactly the strings of Lean `String`s (over code units: `u < 2^16`). -/
theorem ckStr_iff (v : HV) (hb : ∀ A, v = .str A → ∀ u ∈ A, u < 0x10000) :
    ckStrOk v = true ↔ ∃ xs : List Char, v = .str (enc xs) := by
  cases v with
  | str A =>
    simp only [ckStrOk, HV.str.injEq]
    exact wf_iff A (hb A rfl)
  | _ => simp [ckStrOk]

/- source: runtime/ts/runtime.ts
export function ckChar(v: unknown, p: string, f = ""): void {
  if (typeof v !== "string" || v.length === 0 || v.length > 2 || [...v].length !== 1) argError(p + f, "a Char (a string of one code point)", v);
  ckStr(v, p, f);
}
-/
def ckCharOk : HV → Bool
  | .str A => decide (A.length ≠ 0 ∧ A.length ≤ 2 ∧ (decodeCP A).length = 1) && wf A
  | _ => false

/-- `ckChar` accepts exactly the one-character strings. -/
theorem ckChar_iff (v : HV) (hb : ∀ A, v = .str A → ∀ u ∈ A, u < 0x10000) :
    ckCharOk v = true ↔ ∃ c : Char, v = .str (enc [c]) := by
  cases v with
  | str A =>
    simp only [ckCharOk, HV.str.injEq, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h0, h2, h1⟩, hw⟩
      obtain ⟨xs, rfl⟩ := (wf_iff A (hb A rfl)).1 hw
      have := decodeCP_enc xs []
      rw [List.append_nil, decodeCP_nil, List.append_nil] at this
      rw [this] at h1
      simp only [List.length_map] at h1
      match xs, h1 with
      | [c], _ => exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      have hl := encCP_length c.val.toNat
      have := decodeCP_enc [c] []
      rw [List.append_nil, decodeCP_nil, List.append_nil] at this
      refine ⟨⟨?_, ?_, ?_⟩, wf_enc [c]⟩
      · simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil]; split at hl <;> omega
      · simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil]; split at hl <;> omega
      · rw [this]; rfl
  | _ => simp [ckCharOk]

end Correctness.Runtime.TSString
