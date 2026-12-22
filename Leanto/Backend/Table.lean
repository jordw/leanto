import Leanto.Core.Names
/-!
# Tables of names

What a program's names stand for, for the checks of the files: a name among hundreds is found as soon as one among ten, where in a
list each lookup passes all that stand before it.
-/
namespace Leanto.Backend
open Leanto.Core

/-- That each name has its number. -/
def keyed {α : Type} : Names.Tree α → Bool
  | .leaf => true
  | .node l k x _ r => Nat.beq (Names.key x) k && keyed l && keyed r
def entries {α : Type} : Names.Tree α → List (String × α) → List (String × α)
  | .leaf, out => out
  | .node l _ x a r, out => entries l ((x, a) :: entries r out)

structure Table (α : Type) where
  tree : Names.Tree α
  ok : keyed tree = true
namespace Table
variable {α : Type}
def lookup (T : Table α) (x : String) : Option α := T.tree.find (Names.key x)
def list (T : Table α) : List (String × α) := entries T.tree []
def empty : Table α := ⟨.leaf, rfl⟩
instance : Inhabited (Table α) := ⟨empty⟩
/-- Of a name that is there twice, one is found. -/
def of (l : List (String × α)) : Table α := let t := .ofList l; if h : keyed t = true then ⟨t, h⟩ else empty
def has (T : Table α) (x : String) : Bool := (T.lookup x).isSome
instance [Lean.ToExpr α] [Lean.ToLevel.{0}] : Lean.ToExpr (Table α) where
  toTypeExpr := .app (.const ``Table []) (Lean.toTypeExpr α)
  toExpr T := Lean.mkApp3 (.const ``Table.mk []) (Lean.toTypeExpr α) (Lean.toExpr T.tree)
    (Lean.mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true []))

theorem entries_mem : ∀ {t : Names.Tree α} {out p}, p ∈ out → p ∈ entries t out
  | .leaf, _, _, h => h
  | .node l _ x a r, _, _, h => by unfold entries; exact entries_mem (t := l) (List.mem_cons_of_mem _ (entries_mem (t := r) h))
theorem all_of {p : String → α → Prop} : ∀ {t : Names.Tree α} {out}, keyed t = true → (∀ x a, (x, a) ∈ entries t out → p x a) → t.All p
  | .leaf, _, _, _ => trivial
  | .node l k x a r, out, h, hp => by
    simp only [keyed, Bool.and_eq_true] at h
    unfold entries at hp
    exact ⟨⟨Nat.eq_of_beq_eq_true h.1.1, hp _ _ (entries_mem (t := l) List.mem_cons_self)⟩, all_of h.1.2 hp,
      all_of h.2 fun y b hy => hp y b (entries_mem (t := l) (List.mem_cons_of_mem _ hy))⟩
theorem mem {T : Table α} {x a} (h : T.lookup x = some a) : (x, a) ∈ T.list :=
  Names.Tree.find_ok (p := fun x a => (x, a) ∈ T.list) (all_of T.ok fun _ _ h => h) h
end Table

/-! ## What a module's names stand for, by where they are -/

/-- The entry at `i`, if it has that name. -/
def entry {α : Type} (name : α → String) (M : List α) (i : Option Nat) (n : String) : Option α :=
  match i with
  | none => none
  | some i => match M[i]? with
    | some a => if Names.same (name a) n then some a else none
    | none => none
theorem entry_eq {α : Type} {name : α → String} {n : String} {a : α} : ∀ {M : List α} {i}, (M.map name).Nodup → entry name M i n = some a → M.find? (name · == n) = some a
  | _, none, _, h => by cases h
  | [], some i, _, h => by simp [entry] at h
  | b :: M, some 0, _, h => by
    simp only [entry, List.getElem?_cons_zero, Names.same_eq] at h
    split at h
    · rename_i e; cases h; simp [e]
    · cases h
  | b :: M, some (i + 1), hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have h' : entry name M (some i) n = some a := by simpa only [entry, List.getElem?_cons_succ] using h
    have e : (name b == n) = false := by
      refine beq_eq_false_iff_ne.2 fun e => hn.1 ?_
      have := entry_eq hn.2 h'
      have h1 := List.find?_some this; have h2 := List.mem_of_find?_eq_some this
      rw [e, ← eq_of_beq h1]; exact List.mem_map_of_mem h2
    simp only [List.find?, e]; exact entry_eq hn.2 h'
theorem absent {α : Type} {name : α → String} {out : List String} {M : List α} (h : (out ++ M.map name).Nodup) : ∀ b ∈ out, M.find? (name · == b) = none := fun b hb => by
  rw [List.find?_eq_none]; intro a ha e
  exact (List.nodup_append.1 h).2.2 b hb _ (List.mem_map_of_mem ha) (eq_of_beq e).symm
end Leanto.Backend
