import Leanto.Core.Lib
import Leanto.JsonDecode
/-!
# What a type with a `Map` or a `Set` in it derives

`Repr`, `BEq`, `DecidableEq`, `Hashable`, `EncodeJson` and `DecodeJson`, so that a structure that holds one can derive them, be shown
by `leanto eval`, and be a machine's state.

Two maps with the same entries can be different trees (Leanto/Core/Lib.lean). `==` compares the entries, which is what a program
asks; `=`, and so `DecidableEq`, compares the trees, as Lean does. A machine needs a `==` that is `=`: derive `DecidableEq` for its
state, not `BEq`.
-/
namespace Leanto
open Leanto (Key)

namespace Map
variable {α β : Type}

instance [Repr α] [Repr β] : Repr (Map α β) := ⟨fun m n => Repr.addAppParen ("Leanto.Map.ofList " ++ reprArg m.toList) n⟩
deriving instance DecidableEq for Map
instance [BEq α] [BEq β] : BEq (Map α β) := ⟨fun a b => a.toList == b.toList⟩
instance [Hashable α] [Hashable β] : Hashable (Map α β) := ⟨fun m => hash m.toList⟩

/-- Its entries, `[key, value]` each, in key order. -/
instance [EncodeJson α] [EncodeJson β] : EncodeJson (Map α β) := ⟨fun m => EncodeJson.encodeJson m.toList, false⟩
/-- From `[key, value]` pairs whose keys are strictly increasing. -/
instance [Key α] [DecodeJson α] [DecodeJson β] : DecodeJson (Map α β) where
  decodeJson j path := do
    let es : Array (α × β) ← DecodeJson.decodeJson j path
    for ((a, _), (b, _)) in es.zip (es.drop 1), i in [1:es.size] do
      unless Key.lt a b do .error s!"{path}[{i}]: keys must be strictly increasing: this key is not after the one before it"
    return ofList es.toList

theorem sorted_foldl_insert [Key α] (es : List (α × β)) {m : Map α β} (h : m.Sorted) :
    (es.foldl (fun m e => m.insert e.1 e.2) m).Sorted := by
  induction es generalizing m with
  | nil => exact h
  | cons e es ih => exact ih (sorted_insert h e.1 e.2)
theorem ofList_sorted [Key α] (es : List (α × β)) : (ofList es).Sorted := sorted_foldl_insert es .nil
theorem empty_sorted [Key α] : (empty : Map α β).Sorted := .nil

/-! ### The empty map, written `{}` -/
@[simp] theorem get?_empty [Key α] (k : α) : ({} : Map α β).get? k = none := rfl
@[simp] theorem getD_empty [Key α] (k : α) (d : β) : ({} : Map α β).getD k d = d := rfl
@[simp] theorem contains_empty [Key α] (k : α) : ({} : Map α β).contains k = false := rfl
@[simp] theorem toList_empty : ({} : Map α β).toList = [] := rfl

/-- `get?` after `insert`, for any key. -/
theorem get?_insert [Key α] [DecidableEq α] {m : Map α β} (h : m.Sorted) (k x : α) (v : β) :
    (m.insert k v).get? x = if x = k then some v else m.get? x := by
  split
  · next e => rw [e]; exact get?_insert_self h k v
  · next e => exact get?_insert_other h e
end Map

namespace Set
variable {α : Type} [Key α]

instance [Repr α] : Repr (Set α) := ⟨fun s n => Repr.addAppParen ("Leanto.Set.ofList " ++ reprArg s.toList) n⟩
deriving instance DecidableEq for Set
instance [BEq α] : BEq (Set α) := ⟨fun a b => a.toList == b.toList⟩
instance [Hashable α] : Hashable (Set α) := ⟨fun s => hash s.toList⟩
/-- Its elements, in order. -/
instance [EncodeJson α] : EncodeJson (Set α) := ⟨fun s => EncodeJson.encodeJson s.toList, false⟩
instance [DecodeJson α] : DecodeJson (Set α) where
  decodeJson j path := do
    let xs : Array α ← DecodeJson.decodeJson j path
    for (a, b) in xs.zip (xs.drop 1), i in [1:xs.size] do
      unless Key.lt a b do .error s!"{path}[{i}]: elements must be strictly increasing: this one is not after the one before it"
    return ofList xs.toList
end Set
end Leanto
