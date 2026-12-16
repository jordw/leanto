import Leanto.IR.Eval
import Std.Data.HashMap
import Std.Data.TreeMap.Raw.Lemmas

/-!
# Every map inside a value is well formed (`MapsOk`)

A map value of the evaluator holds a `Std.HashMap.Raw` or a `Std.TreeMap.Raw`
(`Val.map`, `Val.tmap`): the map without its well-formedness proof, which a
value may not contain. `Std`'s lemmas about a `Raw` map (its lookups, its
`toList`, ...) ask for that proof. `MapsOk v` says every map anywhere inside `v`
is well formed (`Raw.WF`), down through lists, arrays, options, `Except`s,
pairs, structures, closures' environments and the maps' own values.

The evaluator keeps it: Correctness/Eval/MapsOkPrims.lean (every primitive),
Correctness/Eval/MapsOkEval.lean (every evaluation step, and `evalCall`). Key
equality and hashing laws (`EquivBEq Key`, `LawfulHashable Key`) are instance
arguments where a lemma needs them: they are about `Key`'s own instances,
proved elsewhere.
-/

namespace Correctness.Eval.MapsOk

open Leanto.IR Leanto.IR.Eval

/-- A value with nothing inside it: a scalar, a string, a char, `unit`, `undef`. -/
def Val.isLeaf : Val → Bool
  | .list _ | .array _ | .opt _ | .exc _ | .prod _ _ | .map _ | .tmap _ | .rec_ .. | .fn .. => false
  | _ => true

/-- Every map inside a value is well formed. -/
inductive MapsOk : Val → Prop where
  | leaf {v : Val} : Val.isLeaf v = true → MapsOk v
  | list {xs : List Val} : (∀ x ∈ xs, MapsOk x) → MapsOk (.list xs)
  | array {xs : Array Val} : (∀ x ∈ xs.toList, MapsOk x) → MapsOk (.array xs)
  | opt {o : Option Val} : (∀ x, o = some x → MapsOk x) → MapsOk (.opt o)
  | exc {e : Except Val Val} : (∀ x, (e = .ok x ∨ e = .error x) → MapsOk x) → MapsOk (.exc e)
  | prod {a b : Val} : MapsOk a → MapsOk b → MapsOk (.prod a b)
  | rec_ {ty : Lean.Name} {c : String} {fs : List (String × Val)} :
      (∀ p ∈ fs, MapsOk p.2) → MapsOk (.rec_ ty c fs)
  | fn {ps : List (String × Ty)} {r : Ty} {b : List Stmt} {env : List (String × Val)} :
      (∀ p ∈ env, MapsOk p.2) → MapsOk (.fn ps r b env)
  | map {m : Std.HashMap.Raw Key Val} : m.WF → (∀ p ∈ m.toList, MapsOk p.2) → MapsOk (.map m)
  | tmap {m : Std.TreeMap.Raw Key Val Key.cmp} : m.WF → (∀ p ∈ m.toList, MapsOk p.2) →
      MapsOk (.tmap m)

/-! ## One lemma per shape -/

@[simp] theorem nat (n : Nat) : MapsOk (.nat n) := .leaf rfl
@[simp] theorem int (i : Int) : MapsOk (.int i) := .leaf rfl
@[simp] theorem uint (b n : Nat) : MapsOk (.uint b n) := .leaf rfl
@[simp] theorem sint (b : Nat) (i : Int) : MapsOk (.sint b i) := .leaf rfl
@[simp] theorem float (x : Float) : MapsOk (.float x) := .leaf rfl
@[simp] theorem bool (x : Bool) : MapsOk (.bool x) := .leaf rfl
@[simp] theorem str (x : String) : MapsOk (.str x) := .leaf rfl
@[simp] theorem char (x : Char) : MapsOk (.char x) := .leaf rfl
@[simp] theorem unit : MapsOk .unit := .leaf rfl
@[simp] theorem undef : MapsOk .undef := .leaf rfl

@[simp] theorem list_iff {xs : List Val} : MapsOk (.list xs) ↔ ∀ x ∈ xs, MapsOk x :=
  ⟨fun h => by cases h with | leaf h => simp [Val.isLeaf] at h | list h => exact h, .list⟩

@[simp] theorem array_iff {xs : Array Val} : MapsOk (.array xs) ↔ ∀ x ∈ xs.toList, MapsOk x :=
  ⟨fun h => by cases h with | leaf h => simp [Val.isLeaf] at h | array h => exact h, .array⟩

@[simp] theorem opt_iff {o : Option Val} : MapsOk (.opt o) ↔ ∀ x, o = some x → MapsOk x :=
  ⟨fun h => by cases h with | leaf h => simp [Val.isLeaf] at h | opt h => exact h, .opt⟩

@[simp] theorem exc_iff {e : Except Val Val} :
    MapsOk (.exc e) ↔ ∀ x, (e = .ok x ∨ e = .error x) → MapsOk x :=
  ⟨fun h => by cases h with | leaf h => simp [Val.isLeaf] at h | exc h => exact h, .exc⟩

@[simp] theorem prod_iff {a b : Val} : MapsOk (.prod a b) ↔ MapsOk a ∧ MapsOk b :=
  ⟨fun h => by cases h with | leaf h => simp [Val.isLeaf] at h | prod ha hb => exact ⟨ha, hb⟩,
   fun ⟨ha, hb⟩ => .prod ha hb⟩

@[simp] theorem rec_iff {ty : Lean.Name} {c : String} {fs : List (String × Val)} :
    MapsOk (.rec_ ty c fs) ↔ ∀ p ∈ fs, MapsOk p.2 :=
  ⟨fun h => by cases h with | leaf h => simp [Val.isLeaf] at h | rec_ h => exact h, .rec_⟩

@[simp] theorem fn_iff {ps : List (String × Ty)} {r : Ty} {b : List Stmt} {env : List (String × Val)} :
    MapsOk (.fn ps r b env) ↔ ∀ p ∈ env, MapsOk p.2 :=
  ⟨fun h => by cases h with | leaf h => simp [Val.isLeaf] at h | fn h => exact h, .fn⟩

theorem map_iff {m : Std.HashMap.Raw Key Val} :
    MapsOk (.map m) ↔ m.WF ∧ ∀ p ∈ m.toList, MapsOk p.2 :=
  ⟨fun h => by cases h with | leaf h => simp [Val.isLeaf] at h | map hw h => exact ⟨hw, h⟩,
   fun ⟨hw, h⟩ => .map hw h⟩

theorem tmap_iff {m : Std.TreeMap.Raw Key Val Key.cmp} :
    MapsOk (.tmap m) ↔ m.WF ∧ ∀ p ∈ m.toList, MapsOk p.2 :=
  ⟨fun h => by cases h with | leaf h => simp [Val.isLeaf] at h | tmap hw h => exact ⟨hw, h⟩,
   fun ⟨hw, h⟩ => .tmap hw h⟩

/-- A key, as a value, has no map inside it. -/
theorem key_toVal : ∀ k : Key, MapsOk k.toVal
  | .nat _ | .int _ | .uint .. | .sint .. | .bool _ | .str _ | .char _ => by simp [Key.toVal]
  | .prod a b => by simp only [Key.toVal, prod_iff]; exact ⟨key_toVal a, key_toVal b⟩
  | .obj _ _ _ fs => by
    simp only [Key.toVal, rec_iff]
    exact key_toValFields fs
where
  key_toValFields : ∀ fs : List (String × Key), ∀ p ∈ Key.toValFields fs, MapsOk p.2
  | [] => by simp [Key.toValFields]
  | (n, k) :: rest => by
    simp only [Key.toValFields, List.mem_cons]
    rintro p (rfl | hp)
    · exact key_toVal k
    · exact key_toValFields rest p hp

end Correctness.Eval.MapsOk
