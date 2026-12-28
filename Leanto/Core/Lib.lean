import Leanto.Core.Core
import Leanto.Bounded
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# What generated code gets from Lean itself

Ordinary Lean, translated and proved like a user's code: nothing here is an operation, and no
target language has its own version.

* A map: a balanced tree.
* Lean's list functions as loops, each proved equal to Lean's own, so that a long list does not
  exhaust the stack.
-/
namespace Leanto

/-! ## Maps -/

/-- A type that can be a map's key: `lt` is a strict total order. -/
protected class Key (α : Type) where
  lt : α → α → Bool
  trans {a b c} : lt a b = true → lt b c = true → lt a c = true
  irrefl (a) : lt a a = false
  total {a b} : lt a b = false → lt b a = false → a = b

/- Protected: a `Key` of your own stays yours after `open Leanto`. -/
open Leanto (Key)

instance : Key Nat where
  lt a b := decide (a < b)
  trans := by simp; omega
  irrefl := by simp
  total := by simp; omega
instance : Key Int where
  lt a b := decide (a < b)
  trans := by simp; omega
  irrefl := by simp
  total := by simp; omega
instance : Key Char where
  lt a b := decide (a < b)
  trans h h' := by simp only [decide_eq_true_eq] at *; exact Char.lt_trans h h'
  irrefl a := by simp
  total h h' := by
    simp only [decide_eq_false_iff_not, Char.not_lt] at *; exact Char.le_antisymm h' h
instance : Key String where
  lt a b := decide (a < b)
  trans h h' := by simp only [decide_eq_true_eq] at *; exact Std.lt_trans h h'
  irrefl a := by simp only [decide_eq_false_iff_not]; exact Std.lt_irrefl
  total h h' := by
    simp only [decide_eq_false_iff_not, Std.not_lt] at *; exact Std.le_antisymm h' h
/-- By the first part, then by the second. -/
def Key.pair {α β} [Key α] [Key β] (a b : α × β) : Bool :=
  Key.lt a.1 b.1 || (!Key.lt b.1 a.1 && Key.lt a.2 b.2)
instance {α β} [Key α] [Key β] : Key (α × β) where
  lt := Key.pair
  trans {a b c} h h' := by
    simp only [Key.pair, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at *
    rcases h with h | ⟨h, h2⟩ <;> rcases h' with h' | ⟨h', h2'⟩
    · exact .inl (Key.trans h h')
    · cases e : Key.lt b.1 c.1 with
      | true => exact .inl (Key.trans h e)
      | false => exact .inl (Key.total e h' ▸ h)
    · cases e : Key.lt a.1 b.1 with
      | true => exact .inl (Key.trans e h')
      | false => exact .inl (Key.total e h ▸ h')
    · cases e : Key.lt a.1 b.1 with
      | true => cases e' : Key.lt b.1 c.1 with
        | true => exact .inl (Key.trans e e')
        | false => exact .inl (Key.total e' h' ▸ e)
      | false =>
        have e1 := Key.total e h
        cases e' : Key.lt b.1 c.1 with
        | true => exact .inl (e1 ▸ e')
        | false => exact .inr ⟨e1 ▸ h', Key.trans h2 h2'⟩
  irrefl a := by simp [Key.pair, Key.irrefl]
  total {a b} h h' := by
    simp only [Key.pair, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at *
    obtain ⟨h1, h2⟩ := h; obtain ⟨h1', h2'⟩ := h'
    refine Prod.ext (Key.total h1 h1') (Key.total ?_ ?_)
    · rcases h2 with h2 | h2
      · rw [h1'] at h2; cases h2
      · exact h2
    · rcases h2' with h2 | h2
      · rw [h1] at h2; cases h2
      · exact h2

/-- A map: a search tree, balanced by size. Two maps with the same entries can be different trees:
compare `toList`. -/
inductive Map (α β : Type) where
  | leaf
  | node (size : Nat) (key : α) (val : β) (left right : Map α β)
  deriving Inhabited

open Core in
noncomputable instance {α β} [Enc α] [Enc β] : Enc (Map α β) :=
  ⟨fun m => Map.rec (.con 0 []) (fun n k v _ _ l r => .con 1 [enc n, enc k, enc v, l, r]) m⟩

namespace Map
variable {α β : Type}

def empty : Map α β := .leaf
def size : Map α β → Nat
  | leaf => 0
  | node n .. => n
def mk (k : α) (v : β) (l r : Map α β) : Map α β := node (l.size + r.size + 1) k v l r

def rotateL (k : α) (v : β) (l r : Map α β) : Map α β :=
  match r with
  | leaf => mk k v l r
  | node _ rk rv rl rr =>
    if rl.size < 2 * rr.size then mk rk rv (mk k v l rl) rr
    else match rl with
      | leaf => mk rk rv (mk k v l rl) rr
      | node _ k' v' a b => mk k' v' (mk k v l a) (mk rk rv b rr)
def rotateR (k : α) (v : β) (l r : Map α β) : Map α β :=
  match l with
  | leaf => mk k v l r
  | node _ lk lv ll lr =>
    if lr.size < 2 * ll.size then mk lk lv ll (mk k v lr r)
    else match lr with
      | leaf => mk lk lv ll (mk k v lr r)
      | node _ k' v' a b => mk k' v' (mk lk lv ll a) (mk k v b r)
/-- A node of trees that were balanced before one entry came or went. -/
def balance (k : α) (v : β) (l r : Map α β) : Map α β :=
  if l.size + r.size ≤ 1 then mk k v l r
  else if 3 * l.size < r.size then rotateL k v l r
  else if 3 * r.size < l.size then rotateR k v l r
  else mk k v l r

def get? [Key α] (m : Map α β) (k : α) : Option β :=
  match m with
  | leaf => none
  | node _ a b l r => if Key.lt k a then l.get? k else if Key.lt a k then r.get? k else some b
def getD [Key α] (m : Map α β) (k : α) (d : β) : β := (m.get? k).getD d
def contains [Key α] (m : Map α β) (k : α) : Bool :=
  match m with
  | leaf => false
  | node _ a _ l r => if Key.lt k a then l.contains k else if Key.lt a k then r.contains k else true
def insert [Key α] (m : Map α β) (k : α) (v : β) : Map α β :=
  match m with
  | leaf => node 1 k v leaf leaf
  | node n a b l r =>
    if Key.lt k a then balance a b (l.insert k v) r
    else if Key.lt a k then balance a b l (r.insert k v)
    else node n k v l r
instance : EmptyCollection (Map α β) := ⟨empty⟩
/-- The first entry, and the rest. -/
def popFirst : Map α β → Option ((α × β) × Map α β)
  | leaf => none
  | node _ k v l r => match l.popFirst with
    | none => some ((k, v), r)
    | some (e, l') => some (e, balance k v l' r)
def join (l r : Map α β) : Map α β :=
  match r.popFirst with
  | none => l
  | some ((k, v), r') => balance k v l r'
def erase [Key α] (m : Map α β) (k : α) : Map α β :=
  match m with
  | leaf => leaf
  | node _ a b l r =>
    if Key.lt k a then balance a b (l.erase k) r
    else if Key.lt a k then balance a b l (r.erase k)
    else join l r
def toListGo (m : Map α β) (acc : List (α × β)) : List (α × β) :=
  match m with
  | leaf => acc
  | node _ k v l r => l.toListGo ((k, v) :: r.toListGo acc)
/-- The entries, in key order. -/
def toList (m : Map α β) : List (α × β) := m.toListGo []
def ofList [Key α] (es : List (α × β)) : Map α β := es.foldl (fun m e => m.insert e.1 e.2) empty

/-! ### What a map's keys are -/

/-- The keys, left to right. -/
def keys : Map α β → List α
  | leaf => []
  | node _ k _ l r => l.keys ++ k :: r.keys

theorem keys_mk (k : α) (v : β) (l r : Map α β) : (mk k v l r).keys = l.keys ++ k :: r.keys := rfl
theorem keys_rotateL (k : α) (v : β) (l r : Map α β) : (rotateL k v l r).keys = l.keys ++ k :: r.keys := by
  unfold rotateL; split
  · rfl
  · split
    · simp [keys_mk, keys]
    · split <;> simp [keys_mk, keys]
theorem keys_rotateR (k : α) (v : β) (l r : Map α β) : (rotateR k v l r).keys = l.keys ++ k :: r.keys := by
  unfold rotateR; split
  · rfl
  · split
    · simp [keys_mk, keys]
    · split <;> simp [keys_mk, keys]
theorem keys_balance (k : α) (v : β) (l r : Map α β) : (balance k v l r).keys = l.keys ++ k :: r.keys := by
  unfold balance; repeat' split
  all_goals first | exact keys_mk .. | exact keys_rotateL .. | exact keys_rotateR ..

theorem toListGo_eq (m : Map α β) (acc : List (α × β)) :
    (m.toListGo acc).map (·.1) = m.keys ++ acc.map (·.1) := by
  induction m generalizing acc with
  | leaf => rfl
  | node _ k v l r ihl ihr => simp [toListGo, keys, ihl, ihr]
theorem toList_keys (m : Map α β) : m.toList.map (·.1) = m.keys := by simp [toList, toListGo_eq]

variable [Key α]

/-- The keys are in order, so that a search finds what there is. -/
def Sorted (m : Map α β) : Prop := m.keys.Pairwise (Key.lt · · = true)

theorem mem_insert {m : Map α β} {k x : α} {v : β} : x ∈ (m.insert k v).keys ↔ x = k ∨ x ∈ m.keys := by
  induction m with
  | leaf => simp [insert, keys]
  | node _ a b l r ihl ihr =>
    unfold insert; split
    · simp only [keys_balance, keys, List.mem_append, List.mem_cons, ihl, or_assoc]
    · split
      · simp only [keys_balance, keys, List.mem_append, List.mem_cons, ihr]
        constructor
        · rintro (h | h | h | h) <;> simp [h]
        · rintro (h | h | h | h) <;> simp [h]
      · rename_i h h'
        have e : k = a := Key.total (by simpa using h) (by simpa using h')
        subst e
        simp only [keys, List.mem_append, List.mem_cons]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h | h) <;> simp [h]

theorem sorted_insert {m : Map α β} (h : m.Sorted) (k : α) (v : β) : (m.insert k v).Sorted := by
  induction m with
  | leaf => simp [insert, Sorted, keys]
  | node _ a b l r ihl ihr =>
    unfold Sorted at *
    simp only [keys, List.pairwise_append, List.pairwise_cons, List.mem_cons] at h
    obtain ⟨hl, ⟨har, hr⟩, hlr⟩ := h
    unfold insert; split
    · rename_i hk
      simp only [keys_balance, List.pairwise_append, List.pairwise_cons, List.mem_cons]
      refine ⟨ihl hl, ⟨har, hr⟩, fun x hx y hy => ?_⟩
      rcases mem_insert.mp hx with rfl | hx
      · rcases hy with rfl | hy
        · exact hk
        · exact Key.trans hk (har _ hy)
      · exact hlr x hx y hy
    · split
      · rename_i hk
        simp only [keys_balance, List.pairwise_append, List.pairwise_cons, List.mem_cons]
        refine ⟨hl, ⟨fun y hy => ?_, ihr hr⟩, fun x hx y hy => ?_⟩
        · rcases mem_insert.mp hy with rfl | hy
          · exact hk
          · exact har _ hy
        · rcases hy with rfl | hy
          · exact hlr x hx _ (.inl rfl)
          · rcases mem_insert.mp hy with rfl | hy
            · exact Key.trans (hlr x hx _ (.inl rfl)) hk
            · exact hlr x hx _ (.inr hy)
      · rename_i h h'
        have e : k = a := Key.total (by simpa using h) (by simpa using h')
        subst e
        simp only [keys, List.pairwise_append, List.pairwise_cons, List.mem_cons]
        exact ⟨hl, ⟨har, hr⟩, hlr⟩

theorem contains_iff {m : Map α β} (h : m.Sorted) {k : α} : m.contains k = true ↔ k ∈ m.keys := by
  induction m with
  | leaf => simp [contains, keys]
  | node _ a b l r ihl ihr =>
    unfold Sorted at *
    simp only [keys, List.pairwise_append, List.pairwise_cons, List.mem_cons] at h
    obtain ⟨hl, ⟨har, hr⟩, hlr⟩ := h
    have no {x y : α} (h : Key.lt x y = true) (h' : Key.lt y x = true) : False := by
      have := Key.trans h h'; rw [Key.irrefl] at this; cases this
    simp only [contains, keys, List.mem_append, List.mem_cons]
    split
    · rename_i hk
      rw [ihl hl]
      refine ⟨.inl, ?_⟩
      rintro (h | rfl | h)
      · exact h
      · exact (no hk hk).elim
      · exact (no hk (har _ h)).elim
    · split
      · rename_i hk
        rw [ihr hr]
        refine ⟨fun h => .inr (.inr h), ?_⟩
        rintro (h | rfl | h)
        · exact (no hk (hlr _ h _ (.inl rfl))).elim
        · exact (no hk hk).elim
        · exact h
      · rename_i h h'
        simp [Key.total (by simpa using h) (by simpa using h')]

theorem toListGo_append (m : Map α β) (acc : List (α × β)) :
    m.toListGo acc = m.toList ++ acc := by
  induction m generalizing acc with
  | leaf => simp [toListGo, toList]
  | node sz k v l r ihl ihr =>
    have hn : (node sz k v l r).toList = l.toList ++ (k, v) :: r.toList := by
      show l.toListGo ((k, v) :: r.toListGo []) = l.toList ++ (k, v) :: r.toList
      rw [ihl, ihr]; simp
    show l.toListGo ((k, v) :: r.toListGo acc) = (node sz k v l r).toList ++ acc
    rw [ihl, ihr, hn]; simp [List.append_assoc]

theorem toList_node (k : α) (v : β) (l r : Map α β) (n : Nat) :
    (node n k v l r).toList = l.toList ++ (k, v) :: r.toList := by
  show l.toListGo ((k, v) :: r.toListGo []) = l.toList ++ (k, v) :: r.toList
  rw [toListGo_append l ((k, v) :: r.toListGo []), toListGo_append r []]
  simp

theorem toList_mk (k : α) (v : β) (l r : Map α β) :
    (mk k v l r).toList = l.toList ++ (k, v) :: r.toList := toList_node k v l r _

theorem toList_rotateL (k : α) (v : β) (l r : Map α β) :
    (rotateL k v l r).toList = l.toList ++ (k, v) :: r.toList := by
  unfold rotateL; split
  · simp [toList_mk]
  · split
    · simp [toList_mk, toList_node, List.append_assoc]
    · split <;> simp [toList_mk, toList_node, List.append_assoc]

theorem toList_rotateR (k : α) (v : β) (l r : Map α β) :
    (rotateR k v l r).toList = l.toList ++ (k, v) :: r.toList := by
  unfold rotateR; split
  · simp [toList_mk]
  · split
    · simp [toList_mk, toList_node, List.append_assoc]
    · split <;> simp [toList_mk, toList_node, List.append_assoc]

theorem toList_balance (k : α) (v : β) (l r : Map α β) :
    (balance k v l r).toList = l.toList ++ (k, v) :: r.toList := by
  unfold balance; repeat' split
  all_goals simp [toList_mk, toList_rotateL, toList_rotateR]

/-- In a sorted map, `get?` finds exactly the pairs in `toList`. -/
theorem get?_eq_some_iff {m : Map α β} (h : m.Sorted) {k : α} {v : β} :
    m.get? k = some v ↔ (k, v) ∈ m.toList := by
  induction m with
  | leaf => simp [get?, toList, toListGo]
  | node _ a b l r ihl ihr =>
    unfold Sorted at h
    simp only [keys, List.pairwise_append, List.pairwise_cons, List.mem_cons] at h
    obtain ⟨hl, ⟨har, hr⟩, hlr⟩ := h
    have hlB {x : α} (hx : x ∈ l.keys) : Key.lt x a = true := hlr x hx a (by simp)
    have hrB {x : α} (hx : x ∈ r.keys) : Key.lt a x = true := har x hx
    have no {x y : α} (h1 : Key.lt x y = true) (h2 : Key.lt y x = true) : False := by
      have := Key.trans h1 h2; rw [Key.irrefl] at this; cases this
    have memKeys {v' : β} {x : α} {t : Map α β} (hm : (x, v') ∈ t.toList) : x ∈ t.keys := by
      have h2 : x ∈ t.toList.map Prod.fst := List.mem_map.2 ⟨(x, v'), hm, rfl⟩
      rwa [toList_keys] at h2
    simp only [get?, toList_node, List.mem_append, List.mem_cons, Prod.mk.injEq]
    split
    · rename_i hk
      rw [ihl hl]
      constructor
      · exact fun hm => .inl hm
      · rintro (hm | ⟨rfl, -⟩ | hm)
        · exact hm
        · exact (no hk hk).elim
        · exact (no hk (hrB (memKeys hm))).elim
    · split
      · rename_i hk
        rw [ihr hr]
        constructor
        · exact fun hm => .inr (.inr hm)
        · rintro (hm | ⟨rfl, -⟩ | hm)
          · exact (no (hlB (memKeys hm)) hk).elim
          · exact (no hk hk).elim
          · exact hm
      · rename_i h1 h2
        have e : k = a := Key.total (by simpa using h1) (by simpa using h2)
        subst e
        simp only [Key.irrefl, if_true, ↓reduceIte]
        constructor
        · intro hm
          have hv : v = b := by injection hm with h2; exact h2.symm
          subst hv
          exact .inr (.inl ⟨trivial, rfl⟩)
        · rintro (hm | ⟨-, rfl⟩ | hm)
          · exact (no (hlB (memKeys hm)) (hlB (memKeys hm))).elim
          · rfl
          · exact (no (hrB (memKeys hm)) (hrB (memKeys hm))).elim

/-- In a sorted map, `get?` is `none` exactly outside the keys. -/
theorem get?_eq_none_iff {m : Map α β} (h : m.Sorted) {k : α} :
    m.get? k = none ↔ k ∉ m.keys := by
  constructor
  · intro hg hk
    have hmem : k ∈ m.toList.map (·.1) := by rwa [toList_keys]
    obtain ⟨⟨x, v⟩, hm, hx⟩ := List.mem_map.1 hmem
    simp only [] at hx
    subst hx
    rw [(get?_eq_some_iff h).2 hm] at hg; cases hg
  · intro hk
    cases hg : m.get? k with
    | none => rfl
    | some v =>
      have hmem : k ∈ m.keys := by
        have h2 : k ∈ m.toList.map Prod.fst :=
          List.mem_map.2 ⟨(k, v), (get?_eq_some_iff h).1 hg, rfl⟩
        rwa [toList_keys] at h2
      exact absurd hmem hk

/-- What inserting does to `toList`, for a sorted map. -/
theorem toList_insert {m : Map α β} (h : m.Sorted) (k : α) (v : β) :
    (k, v) ∈ (m.insert k v).toList ∧
    (∀ x w, (x, w) ∈ (m.insert k v).toList → (x = k ∧ w = v) ∨ (x, w) ∈ m.toList) ∧
    (∀ x w, (x, w) ∈ m.toList → x ≠ k → (x, w) ∈ (m.insert k v).toList) := by
  induction m with
  | leaf => simp [insert, toList_node, toList, toListGo]
  | node _ a b l r ihl ihr =>
    unfold Sorted at h
    simp only [keys, List.pairwise_append, List.pairwise_cons, List.mem_cons] at h
    obtain ⟨hl, ⟨har, hr⟩, -⟩ := h
    have hhl := ihl hl
    have hhr := ihr hr
    simp only [toList_node, List.mem_append, List.mem_cons, Prod.mk.injEq]
    unfold insert
    split
    · rw [toList_balance]
      simp only [toList_node, List.mem_append, List.mem_cons, Prod.mk.injEq]
      refine ⟨.inl hhl.1, fun x w hx => ?_, fun x w hx hxne => ?_⟩
      · rcases hx with hx | ⟨rfl, rfl⟩ | hx
        · rcases hhl.2.1 x w hx with h | h
          · exact .inl h
          · exact .inr (.inl h)
        · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
        · exact .inr (.inr (.inr hx))
      · rcases hx with hx | ⟨rfl, rfl⟩ | hx
        · exact .inl (hhl.2.2 x w hx hxne)
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inr (.inr hx)
    · split
      · rw [toList_balance]
        simp only [toList_node, List.mem_append, List.mem_cons, Prod.mk.injEq]
        refine ⟨.inr (.inr hhr.1), fun x w hx => ?_, fun x w hx hxne => ?_⟩
        · rcases hx with hx | ⟨rfl, rfl⟩ | hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
          · rcases hhr.2.1 x w hx with h | h
            · exact .inl h
            · exact .inr (.inr (.inr h))
        · rcases hx with hx | ⟨rfl, rfl⟩ | hx
          · exact .inl hx
          · exact .inr (.inl ⟨rfl, rfl⟩)
          · exact .inr (.inr (hhr.2.2 x w hx hxne))
      · rename_i h1 h2
        have e : k = a := Key.total (by simpa using h1) (by simpa using h2)
        subst e
        simp only [toList_node, List.mem_append, List.mem_cons, Prod.mk.injEq]
        refine ⟨.inr (.inl trivial), fun x w hx => ?_, fun x w hx hxne => ?_⟩
        · rcases hx with hx | ⟨rfl, rfl⟩ | hx
          · exact .inr (.inl hx)
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr (.inr (.inr hx))
        · rcases hx with hx | ⟨rfl, rfl⟩ | hx
          · exact .inl hx
          · exact absurd rfl hxne
          · exact .inr (.inr hx)

/-- Lookup after inserting the same key, in a sorted map. -/
theorem get?_insert_self {m : Map α β} (h : m.Sorted) (k : α) (v : β) :
    (m.insert k v).get? k = some v :=
  (get?_eq_some_iff (sorted_insert h k v)).2 (toList_insert h k v).1

/-- Lookup after inserting a different key, in a sorted map. -/
theorem get?_insert_other {m : Map α β} (h : m.Sorted) {k x : α} {v : β} (hx : x ≠ k) :
    (m.insert k v).get? x = m.get? x := by
  have hs := sorted_insert h k v
  have hspec := toList_insert h k v
  cases hg : m.get? x with
  | none =>
    have h1 : x ∉ (m.insert k v).keys := by
      rw [mem_insert]
      exact fun hh => hh.elim hx ((get?_eq_none_iff h).1 hg)
    exact (get?_eq_none_iff hs).2 h1
  | some w =>
    have hm : (x, w) ∈ (m.insert k v).toList := hspec.2.2 x w ((get?_eq_some_iff h).1 hg) hx
    exact (get?_eq_some_iff hs).2 hm

theorem getD_insert_self {m : Map α β} (h : m.Sorted) (k : α) (v d : β) :
    (m.insert k v).getD k d = v := by simp [getD, get?_insert_self h]

theorem getD_insert_other {m : Map α β} (h : m.Sorted) {k x : α} {v : β} (d : β) (hx : x ≠ k) :
    (m.insert k v).getD x d = m.getD x d := by simp [getD, get?_insert_other h hx]
end Map

/-! ## Sets -/

/-- A set: a map's keys, with the proof that they are in order. Generated code has no proofs.
Two sets with the same elements can be different trees: compare `toList`. -/
structure Set (α : Type) [Key α] where
  tree : Map α Bool
  sorted : tree.Sorted

namespace Set
variable {α : Type} [Key α]

def empty : Set α := ⟨.empty, .nil⟩
instance : EmptyCollection (Set α) := ⟨empty⟩
instance : Inhabited (Set α) := ⟨empty⟩
def size (s : Set α) : Nat := s.tree.size
def insert (s : Set α) (x : α) : Set α := ⟨s.tree.insert x true, Map.sorted_insert s.sorted x true⟩
def contains (s : Set α) (x : α) : Bool := s.tree.contains x
/-- The elements, in order. -/
def toList (s : Set α) : List α := s.tree.toList.map (·.1)
def insertAll (s : Set α) (xs : List α) : Set α := xs.foldl insert s
def ofList (xs : List α) : Set α := insertAll {} xs
def filter (p : α → Bool) (s : Set α) : Set α := ofList (s.toList.filter p)
def any (p : α → Bool) (s : Set α) : Bool := s.toList.any p
instance : Union (Set α) := ⟨fun a b => a.insertAll b.toList⟩
instance : SDiff (Set α) := ⟨fun a b => a.filter fun x => !b.contains x⟩
instance : Membership α (Set α) := ⟨fun s x => x ∈ s.tree.keys⟩

@[simp] theorem mem_toList {s : Set α} {x} : x ∈ s.toList ↔ x ∈ s := by
  unfold toList; rw [Map.toList_keys]; exact Iff.rfl
@[simp] theorem not_mem_empty {x : α} : ¬ x ∈ ({} : Set α) := fun h => nomatch h
@[simp] theorem mem_insert {s : Set α} {x y} : x ∈ s.insert y ↔ x = y ∨ x ∈ s := Map.mem_insert
theorem contains_iff {s : Set α} {x} : s.contains x = true ↔ x ∈ s := Map.contains_iff s.sorted
@[simp] theorem mem_insertAll {xs : List α} {s : Set α} {x} : x ∈ s.insertAll xs ↔ x ∈ xs ∨ x ∈ s := by
  induction xs generalizing s with
  | nil => simp [insertAll]
  | cons y ys ih =>
    rw [show s.insertAll (y :: ys) = (s.insert y).insertAll ys from rfl, ih, mem_insert, List.mem_cons]
    constructor
    · rintro (h | h | h) <;> simp [h]
    · rintro ((h | h) | h) <;> simp [h]
@[simp] theorem mem_ofList {xs : List α} {x} : x ∈ ofList xs ↔ x ∈ xs := by simp [ofList]
@[simp] theorem mem_union {a b : Set α} {x} : x ∈ a ∪ b ↔ x ∈ a ∨ x ∈ b :=
  (mem_insertAll (xs := b.toList) (s := a)).trans (by simp [or_comm])
@[simp] theorem mem_filter {p : α → Bool} {s : Set α} {x} : x ∈ s.filter p ↔ x ∈ s ∧ p x = true := by simp [filter]
@[simp] theorem mem_diff {a b : Set α} {x} : x ∈ a \ b ↔ x ∈ a ∧ ¬ x ∈ b :=
  (mem_filter (p := fun x => !b.contains x)).trans (by simp [← contains_iff])
theorem any_iff {p : α → Bool} {s : Set α} : s.any p = true ↔ ∃ x, x ∈ s ∧ p x = true := by simp [any]
end Set
end Leanto

namespace Leanto.Core

/-! ## Lean's list functions as loops -/
namespace Loop
variable {α β : Type}

def length (n : Nat) : List α → Nat
  | [] => n
  | _ :: t => length (n + 1) t
def map (f : α → β) (acc : List β) : List α → List β
  | [] => acc.reverse
  | x :: t => map f (f x :: acc) t
def filter (p : α → Bool) (acc : List α) : List α → List α
  | [] => acc.reverse
  | x :: t => if p x then filter p (x :: acc) t else filter p acc t
def filterMap (f : α → Option β) (acc : List β) : List α → List β
  | [] => acc.reverse
  | x :: t => match f x with
    | none => filterMap f acc t
    | some y => filterMap f (y :: acc) t
def flatMap (f : α → List β) (acc : List β) : List α → List β
  | [] => acc.reverse
  | x :: t => flatMap f ((f x).reverseAux acc) t

def take (acc : List α) (n : Nat) : List α → List α
  | [] => acc.reverse
  | x :: t => if n = 0 then acc.reverse else take (x :: acc) (n - 1) t
def takeWhile (p : α → Bool) (acc : List α) : List α → List α
  | [] => acc.reverse
  | x :: t => if p x then takeWhile p (x :: acc) t else acc.reverse
def zipWith {γ : Type} (f : α → β → γ) (acc : List γ) : List α → List β → List γ
  | x :: t, y :: u => zipWith f (f x y :: acc) t u
  | _, _ => acc.reverse

theorem take_go (xs : List α) : ∀ n acc, take acc n xs = acc.reverse ++ xs.take n := by
  induction xs with
  | nil => intro n acc; simp [take]
  | cons x _ ih => intro n acc; cases n <;> simp [take, ih]
theorem takeWhile_go (p : α → Bool) (xs : List α) : ∀ acc, takeWhile p acc xs = acc.reverse ++ xs.takeWhile p := by
  induction xs with
  | nil => intro acc; simp [takeWhile]
  | cons x _ ih => intro acc; cases h : p x <;> simp [takeWhile, ih, h]
theorem zipWith_go {γ : Type} (f : α → β → γ) (xs : List α) : ∀ ys acc, zipWith f acc xs ys = acc.reverse ++ xs.zipWith f ys := by
  induction xs with
  | nil => intro ys acc; simp [zipWith]
  | cons x _ ih => intro ys acc; cases ys <;> simp [zipWith, ih]
def merge (le : α → α → Bool) (acc : List α) : List α → List α → List α
  | [], ys => acc.reverseAux ys
  | xs, [] => acc.reverseAux xs
  | x :: xs, y :: ys => if le x y then merge le (x :: acc) xs (y :: ys) else merge le (y :: acc) (x :: xs) ys
theorem merge_go (le : α → α → Bool) (xs ys : List α) (acc : List α) :
    merge le acc xs ys = acc.reverse ++ List.merge xs ys le := by
  fun_induction merge le acc xs ys <;> simp_all [List.merge, List.reverseAux_eq]
theorem merge_eq (xs ys : List α) (le : α → α → Bool) : List.merge xs ys le = merge le [] xs ys := by simp [merge_go]
theorem mergeSort_eq (xs : List α) (le : α → α → Bool) : xs.mergeSort le = if xs.length ≤ 1 then xs else
    List.merge ((xs.take ((xs.length + 1) / 2)).mergeSort le) ((xs.drop ((xs.length + 1) / 2)).mergeSort le) le := by
  match xs with
  | [] => simp
  | [a] => simp
  | a :: b :: xs =>
    rw [if_neg (by simp)]
    conv => lhs; rw [List.mergeSort]
    simp [List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd]
theorem getLast_eq (xs : List α) : xs.getLast? = xs.foldl (fun _ x => some x) none := by
  have : ∀ (xs : List α) (o : Option α), xs.foldl (fun _ x => some x) o = if xs = [] then o else xs.getLast? := by
    intro xs
    induction xs with
    | nil => intro o; simp
    | cons x xs ih =>
      intro o; rw [List.foldl_cons, ih]
      cases xs <;> simp [List.getLast?_cons]
  rw [this]; split <;> simp_all
theorem arrSetBang (xs : Array α) (i : Nat) (x : α) : xs.set! i x = if h : i < xs.size then xs.set i x h else xs := by
  simp only [Array.set!, Array.setIfInBounds]
theorem arrModify (xs : Array α) (i : Nat) (f : α → α) :
    xs.modify i f = if h : i < xs.size then xs.set i (f xs[i]) h else xs := by
  apply Array.ext
  · split <;> simp
  · intro j h1 h2
    rw [Array.getElem_modify]
    split
    · rename_i e; subst e
      have hj : i < xs.size := by simpa using h1
      simp [hj]
    · split <;> simp_all [Array.getElem_set]
theorem arrEraseBang (xs : Array α) (i : Nat) :
    xs.eraseIdx! i = if i < xs.size then (xs.extract 0 i).append (xs.extract (i + 1) xs.size) else #[] := by
  unfold Array.eraseIdx!
  split
  · apply Array.toList_inj.mp; simp [List.eraseIdx_eq_take_drop_succ, List.extract_eq_take_drop]
    rw [List.take_of_length_le (by simp)]
  · rfl
theorem arrAll (xs : Array α) (p : α → Bool) : xs.all p = xs.toList.all p := by simp
theorem arrAny (xs : Array α) (p : α → Bool) : xs.any p = xs.toList.any p := by simp
theorem arrFoldl (f : β → α → β) (i : β) (xs : Array α) : xs.foldl f i = xs.toList.foldl f i := by simp
theorem arrFilter (p : α → Bool) (xs : Array α) : xs.filter p = (xs.toList.filter p).toArray := by
  apply Array.toList_inj.mp; simp
theorem arrContains [BEq α] (xs : Array α) (a : α) : xs.contains a = xs.toList.contains a := by simp
theorem arrIsEmpty (xs : Array α) : xs.isEmpty = decide (xs.size = 0) := rfl
theorem take_eq (n : Nat) (xs : List α) : xs.take n = take [] n xs := by simp [take_go]
theorem takeWhile_eq (p : α → Bool) (xs : List α) : xs.takeWhile p = takeWhile p [] xs := by simp [takeWhile_go]
theorem zipWith_eq {γ : Type} (f : α → β → γ) (xs : List α) (ys : List β) : xs.zipWith f ys = zipWith f [] xs ys := by simp [zipWith_go]
theorem length_go (xs : List α) : ∀ n, length n xs = n + xs.length := by
  induction xs with
  | nil => intro n; rfl
  | cons _ _ ih => intro n; simp [length, ih]; omega
theorem map_go (f : α → β) (xs : List α) : ∀ acc, map f acc xs = acc.reverse ++ xs.map f := by
  induction xs with
  | nil => intro acc; simp [map]
  | cons _ _ ih => intro acc; simp [map, ih]
theorem filter_go (p : α → Bool) (xs : List α) : ∀ acc, filter p acc xs = acc.reverse ++ xs.filter p := by
  induction xs with
  | nil => intro acc; simp [filter]
  | cons x _ ih => intro acc; cases h : p x <;> simp [filter, ih, h]
theorem filterMap_go (f : α → Option β) (xs : List α) : ∀ acc, filterMap f acc xs = acc.reverse ++ xs.filterMap f := by
  induction xs with
  | nil => intro acc; simp [filterMap]
  | cons x _ ih => intro acc; cases h : f x <;> simp [filterMap, ih, h]
theorem flatMap_go (f : α → List β) (xs : List α) : ∀ acc, flatMap f acc xs = acc.reverse ++ xs.flatMap f := by
  induction xs with
  | nil => intro acc; simp [flatMap]
  | cons x _ ih => intro acc; simp [flatMap, ih, List.reverseAux_eq]

def flatten (acc : List α) : List (List α) → List α
  | [] => acc.reverse
  | x :: t => flatten (x.reverseAux acc) t
def intersperse (sep : α) (acc : List α) : List α → List α
  | [] => acc.reverse
  | [x] => (x :: acc).reverse
  | x :: y :: t => intersperse sep (sep :: x :: acc) (y :: t)
def eraseIdx (acc : List α) (n : Nat) : List α → List α
  | [] => acc.reverse
  | x :: t => if n = 0 then acc.reverseAux t else eraseIdx (x :: acc) (n - 1) t
def erase [BEq α] (a : α) (acc : List α) : List α → List α
  | [] => acc.reverse
  | x :: t => if x == a then acc.reverseAux t else erase a (x :: acc) t
/-- `n`, halved `k` times. -/
def halve (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => halve (n / 2) k
theorem flatten_go (xs : List (List α)) : ∀ acc, flatten acc xs = acc.reverse ++ xs.flatten := by
  induction xs with
  | nil => intro acc; simp [flatten]
  | cons x _ ih => intro acc; simp [flatten, ih, List.reverseAux_eq]
theorem intersperse_go (sep : α) (acc xs : List α) : intersperse sep acc xs = acc.reverse ++ xs.intersperse sep := by
  fun_induction intersperse sep acc xs <;> simp_all [List.intersperse]
theorem eraseIdx_go (xs : List α) : ∀ n acc, eraseIdx acc n xs = acc.reverse ++ xs.eraseIdx n := by
  induction xs with
  | nil => intro n acc; simp [eraseIdx]
  | cons x _ ih => intro n acc; cases n <;> simp [eraseIdx, ih, List.reverseAux_eq]
theorem erase_go [BEq α] (a : α) (xs : List α) : ∀ acc, erase a acc xs = acc.reverse ++ xs.erase a := by
  induction xs with
  | nil => intro acc; simp [erase]
  | cons x _ ih => intro acc; cases h : x == a <;> simp [erase, ih, h, List.erase_cons, List.reverseAux_eq]
theorem flatten_eq (xs : List (List α)) : xs.flatten = flatten [] xs := by simp [flatten_go]
theorem intersperse_eq (sep : α) (xs : List α) : xs.intersperse sep = intersperse sep [] xs := by simp [intersperse_go]
theorem eraseIdx_eq (xs : List α) (n : Nat) : xs.eraseIdx n = eraseIdx [] n xs := by simp [eraseIdx_go]
theorem erase_eq [BEq α] (xs : List α) (a : α) : xs.erase a = erase a [] xs := by simp [erase_go]
theorem shiftRight_eq (n k : Nat) : n.shiftRight k = halve n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [halve, ← ih]; exact Nat.shiftRight_succ_inside n k

theorem length_eq (xs : List α) : xs.length = length 0 xs := by simp [length_go]
theorem map_eq (f : α → β) (xs : List α) : xs.map f = map f [] xs := by simp [map_go]
theorem filter_eq (p : α → Bool) (xs : List α) : xs.filter p = filter p [] xs := by simp [filter_go]
theorem filterMap_eq (f : α → Option β) (xs : List α) : xs.filterMap f = filterMap f [] xs := by simp [filterMap_go]
theorem flatMap_eq (f : α → List β) (xs : List α) : xs.flatMap f = flatMap f [] xs := by simp [flatMap_go]
theorem append_eq (xs ys : List α) : xs.append ys = xs.reverse.reverseAux ys := by
  simp [List.reverseAux_eq]
theorem foldr_eq (f : α → β → β) (b : β) (xs : List α) : xs.foldr f b = xs.reverse.foldl (fun b a => f a b) b := by
  simp

/-- A function defined by the two foldr equations is the foldr: the
translator rewrites such recursions (the nil equation and one
cons equation whose only recursive call is on the tail, other
arguments unchanged) to `List.foldr`, which is stack-safe in every
target. The extra arguments ride along as one packed parameter. -/
theorem foldr_of_eq {α γ β : Type} (g : α → γ → β → β) (b : γ → β) (f : List α → γ → β)
    (hnil : ∀ c, f [] c = b c) (hcons : ∀ x xs c, f (x :: xs) c = g x c (f xs c)) :
    ∀ xs c, f xs c = xs.foldr (fun x acc => g x c acc) (b c) := by
  intro xs
  induction xs with
  | nil => intro c; exact hnil c
  | cons x xs ih =>
    intro c
    simp [hcons, ih]
theorem arrayMap_eq (f : α → β) (xs : Array α) : xs.map f = (xs.toList.map f).toArray := by
  apply Array.toList_inj.mp; exact Array.toList_map
/-! A function that calls itself for the rest of a list that it makes (`x :: f rest`): with what it has made so far, last first, it is a loop -/
theorem onto_append (acc xs ys : List α) : acc.reverseAux (xs ++ ys) = (xs.reverseAux acc).reverseAux ys := by
  simp [List.reverseAux_eq]
theorem onto_ite {c : Prop} [Decidable c] {acc x y x' y' : List α} (hx : acc.reverseAux x = x') (hy : acc.reverseAux y = y') :
    acc.reverseAux (if c then x else y) = if c then x' else y' := by split <;> assumption
theorem onto_dite {c : Prop} [Decidable c] {acc : List α} {x x' : c → List α} {y y' : ¬c → List α} (hx : ∀ h, acc.reverseAux (x h) = x' h)
    (hy : ∀ h, acc.reverseAux (y h) = y' h) : acc.reverseAux (if h : c then x h else y h) = if h : c then x' h else y' h := by
  split <;> simp_all

/-! `for`, in a function that is no monad's -/
theorem at_ite {α β : Type} {c : Prop} {i : Decidable c} {f : α → β} {x y : α} {x' y' : β} (hx : f x = x') (hy : f y = y') :
    f (if c then x else y) = if c then x' else y' := by split <;> assumption
theorem at_dite {α β : Type} {c : Prop} {i : Decidable c} {f : α → β} {x : c → α} {y : ¬c → α} {x' : c → β} {y' : ¬c → β}
    (hx : ∀ h, f (x h) = x' h) (hy : ∀ h, f (y h) = y' h) : f (if h : c then x h else y h) = if h : c then x' h else y' h := by
  split <;> simp_all
/-- `for x in xs do …`, whose body gives the next values of the variables, and whether to go on. -/
def loop (f : α → β → ForInStep β) : List α → β → β
  | [], b => b
  | x :: t, b => match f x b with
    | .done b => b
    | .yield b => loop f t b
/-- `for i in [i:i + n] do …`. -/
def range (f : Nat → β → ForInStep β) : Nat → Nat → β → β
  | 0, _, b => b
  | n + 1, i, b => match f i b with
    | .done b => b
    | .yield b => range f n (i + 1) b
/-- `for i in [i:…:s] do …`, of `n` numbers. -/
def steps (f : Nat → β → ForInStep β) (s : Nat) : Nat → Nat → β → β
  | 0, _, b => b
  | n + 1, i, b => match f i b with
    | .done b => b
    | .yield b => steps f s n (i + s) b
theorem forIn_list (xs : List α) (b : β) (f : α → β → Id (ForInStep β)) : forIn (m := Id) xs b f = loop f xs b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x t ih =>
    rw [List.forIn_cons, loop]
    show (match f x b with | .done b => _ | .yield b => _) = _
    cases f x b with
    | done b => rfl
    | yield b => exact ih b
theorem forIn_arr (xs : Array α) (b : β) (f : α → β → Id (ForInStep β)) : forIn (m := Id) xs b f = loop f xs.toList b := by
  rw [← forIn_list, Array.forIn_toList]
theorem forIn_steps (r : Std.Legacy.Range) (b : β) (f : Nat → β → Id (ForInStep β)) :
    forIn (m := Id) r b f = steps f r.step ((r.stop - r.start + r.step - 1) / r.step) r.start b := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_list]
  show loop f (List.range' r.start r.size r.step) b = steps f r.step r.size r.start b
  generalize r.size = n; generalize r.start = i
  induction n generalizing i b with
  | zero => rfl
  | succ n ih => rw [List.range'_succ, loop, steps]; split <;> simp_all
theorem steps_one (f : Nat → β → ForInStep β) (n i : Nat) (b : β) : steps f 1 n i b = range f n i b := by
  induction n generalizing i b with
  | zero => rfl
  | succ n ih => rw [steps, range]; split <;> simp_all
theorem forIn_range (lo hi : Nat) (h : 0 < 1) (b : β) (f : Nat → β → Id (ForInStep β)) :
    forIn (m := Id) (Std.Legacy.Range.mk lo hi 1 h) b f = range f (hi - lo) lo b := by
  rw [forIn_steps, steps_one]; simp
theorem forIn_range0 (hi : Nat) (h : 0 < 1) (b : β) (f : Nat → β → Id (ForInStep β)) :
    forIn (m := Id) (Std.Legacy.Range.mk 0 hi 1 h) b f = range f hi 0 b := forIn_range 0 hi h b f
theorem loop_rco (f : Nat → β → ForInStep β) (hi : Nat) : ∀ n lo b, hi - lo = n → loop f (lo...hi).toList b = range f n lo b := by
  intro n
  induction n with
  | zero => intro lo b h; rw [Nat.toList_rco_eq_nil (by omega)]; rfl
  | succ n ih =>
    intro lo b h
    rw [Nat.toList_rco_eq_cons (by omega), loop, range]
    split
    · rfl
    · exact ih _ _ (by omega)
theorem forIn_rco (r : Std.Rco Nat) (b : β) (f : Nat → β → Id (ForInStep β)) :
    forIn (m := Id) r b f = range f (r.upper - r.lower) r.lower b := by
  change forIn' (m := Id) r b (fun x _ => f x) = _
  rw [Std.Rco.forIn'_eq_forIn'_toList]
  change forIn (m := Id) r.toList b f = _
  rw [forIn_list]; exact loop_rco f r.upper _ _ b rfl
theorem forIn_rco0 (hi : Nat) (b : β) (f : Nat → β → Id (ForInStep β)) :
    forIn (m := Id) (Std.Rco.mk 0 hi) b f = range f hi 0 b := forIn_rco ⟨0, hi⟩ b f
theorem forIn_rcc (r : Std.Rcc Nat) (b : β) (f : Nat → β → Id (ForInStep β)) :
    forIn (m := Id) r b f = range f (r.upper + 1 - r.lower) r.lower b := by
  change forIn' (m := Id) r b (fun x _ => f x) = _
  rw [Std.Rcc.forIn'_eq_forIn'_toList]
  change forIn (m := Id) r.toList b f = _
  rw [forIn_list]; cases r; rw [Nat.toList_rcc_eq_toList_rco]; exact loop_rco f _ _ _ b rfl
end Loop

/-! ## Conditions and conversions in terms of the operations -/
namespace Loop
/-- Equality of lists, options, from equality of their elements. -/
def eqList {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => if eq x y then eqList eq xs ys else false
  | _, _ => false
def eqOption {α : Type} (eq : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some x, some y => eq x y
  | _, _ => false
end Loop

namespace AsOp
theorem not_ (p : Prop) [i : Decidable (¬p)] [j : Decidable p] : @decide (¬p) i = !(@decide p j) := by
  by_cases h : p <;> simp [h]
theorem and_ (p q : Prop) [i : Decidable (p ∧ q)] [Decidable p] [Decidable q] : @decide (p ∧ q) i = (decide p && decide q) := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h']
theorem or_ (p q : Prop) [i : Decidable (p ∨ q)] [Decidable p] [Decidable q] : @decide (p ∨ q) i = (decide p || decide q) := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h']
theorem charEq (a b : Char) [i : Decidable (a = b)] : @decide (a = b) i = decide (a.toNat = b.toNat) := by
  simp only [decide_eq_decide]
  exact ⟨fun h => h ▸ rfl, fun h => Char.ext (UInt32.toNat_inj.mp h)⟩
theorem charLe (a b : Char) [i : Decidable (a ≤ b)] : @decide (a ≤ b) i = decide (a.toNat ≤ b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem charLt (a b : Char) [i : Decidable (a < b)] : @decide (a < b) i = decide (a.toNat < b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem charVal (c : Char) : c.val = UInt32.ofNat c.toNat := UInt32.ofNat_toNat.symm
theorem u8Eq (a b : UInt8) [i : Decidable (a = b)] : @decide (a = b) i = decide (a.toNat = b.toNat) := by
  simp only [decide_eq_decide]; exact UInt8.toNat_inj.symm
theorem u8Le (a b : UInt8) [i : Decidable (a ≤ b)] : @decide (a ≤ b) i = decide (a.toNat ≤ b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u8Lt (a b : UInt8) [i : Decidable (a < b)] : @decide (a < b) i = decide (a.toNat < b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u16Eq (a b : UInt16) [i : Decidable (a = b)] : @decide (a = b) i = decide (a.toNat = b.toNat) := by
  simp only [decide_eq_decide]; exact UInt16.toNat_inj.symm
theorem u16Le (a b : UInt16) [i : Decidable (a ≤ b)] : @decide (a ≤ b) i = decide (a.toNat ≤ b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u16Lt (a b : UInt16) [i : Decidable (a < b)] : @decide (a < b) i = decide (a.toNat < b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u32Eq (a b : UInt32) [i : Decidable (a = b)] : @decide (a = b) i = decide (a.toNat = b.toNat) := by
  simp only [decide_eq_decide]; exact UInt32.toNat_inj.symm
theorem u32Le (a b : UInt32) [i : Decidable (a ≤ b)] : @decide (a ≤ b) i = decide (a.toNat ≤ b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u32Lt (a b : UInt32) [i : Decidable (a < b)] : @decide (a < b) i = decide (a.toNat < b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u64Eq (a b : UInt64) [i : Decidable (a = b)] : @decide (a = b) i = decide (a.toNat = b.toNat) := by
  simp only [decide_eq_decide]; exact UInt64.toNat_inj.symm
theorem u64Le (a b : UInt64) [i : Decidable (a ≤ b)] : @decide (a ≤ b) i = decide (a.toNat ≤ b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u64Lt (a b : UInt64) [i : Decidable (a < b)] : @decide (a < b) i = decide (a.toNat < b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem nat53Le (a b : Leanto.Nat53) [i : Decidable (a ≤ b)] : @decide (a ≤ b) i = decide (a.val ≤ b.val) := by
  simp only [decide_eq_decide]; exact Leanto.Nat53.le_iff a b
theorem nat53Lt (a b : Leanto.Nat53) [i : Decidable (a < b)] : @decide (a < b) i = decide (a.val < b.val) := by
  simp only [decide_eq_decide]; exact Leanto.Nat53.lt_iff a b
theorem nat53Eq (a b : Leanto.Nat53) [i : Decidable (a = b)] : @decide (a = b) i = decide (a.val = b.val) := by
  simp only [decide_eq_decide]; exact Leanto.Nat53.eq_iff a b
theorem int53Le (a b : Leanto.Int53) [i : Decidable (a ≤ b)] : @decide (a ≤ b) i = decide (a.val ≤ b.val) := by
  simp only [decide_eq_decide]; exact Leanto.Int53.le_iff a b
theorem int53Lt (a b : Leanto.Int53) [i : Decidable (a < b)] : @decide (a < b) i = decide (a.val < b.val) := by
  simp only [decide_eq_decide]; exact Leanto.Int53.lt_iff a b
theorem int53Eq (a b : Leanto.Int53) [i : Decidable (a = b)] : @decide (a = b) i = decide (a.val = b.val) := by
  simp only [decide_eq_decide]; exact Leanto.Int53.eq_iff a b
theorem charValNat (c : Char) : c.val.toNat = c.toNat := rfl
theorem intNeg (a : Int) : -a = 0 - a := by omega
theorem natAbs (a : Int) : a.natAbs = if a < 0 then (0 - a).toNat else a.toNat := by split <;> omega
theorem strIsEmpty (s : String) : s.isEmpty = decide (s = "") := by
  rw [Bool.eq_iff_iff]; simp
theorem strLength (s : String) : s.length = s.toList.length := String.length_toList.symm
theorem strLe (a b : String) [i : Decidable (a ≤ b)] : @decide (a ≤ b) i = !(decide (b < a)) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  exact Iff.rfl
theorem strGe (a b : String) [i : Decidable (a ≥ b)] : @decide (a ≥ b) i = !(decide (a < b)) :=
  strLe b a
theorem natCases {β : Type} (n : Nat) (z : β) (s : Nat → β) :
    @Nat.casesOn (fun _ => β) n z s = if n = 0 then z else s (n - 1) := by cases n <;> rfl
theorem ndrecSymm {α β : Type} {a b : α} (m : β) (h : b = a) : @Eq.ndrec_symm α a (fun _ => β) m b h = m := by cases h; rfl
theorem ndrec {α β : Type} {a b : α} (m : β) (h : a = b) : @Eq.ndrec α a (fun _ => β) m b h = m := by cases h; rfl
theorem eqRec {α β : Type} {a b : α} (m : β) (h : a = b) : @Eq.rec α a (fun _ _ => β) m b h = m := by cases h; rfl
theorem boolEq (a b : Bool) [i : Decidable (a = b)] : @decide (a = b) i = if a then b else !b := by
  cases a <;> cases b <;> simp
theorem listEq {α : Type} (a b : List α) [i : Decidable (a = b)] [DecidableEq α] :
    @decide (a = b) i = Loop.eqList (fun x y => decide (x = y)) a b := by
  rw [Bool.eq_iff_iff]
  induction a generalizing b with
  | nil => cases b <;> simp [Loop.eqList]
  | cons x xs ih => cases b with
    | nil => simp [Loop.eqList]
    | cons y ys =>
      have : DecidableEq (List α) := inferInstance
      have := @ih ys (this _ _)
      simp only [decide_eq_true_eq] at this
      simp [Loop.eqList, ← this]
theorem optionEq {α : Type} (a b : Option α) [i : Decidable (a = b)] [DecidableEq α] :
    @decide (a = b) i = Loop.eqOption (fun x y => decide (x = y)) a b := by
  rw [Bool.eq_iff_iff]; cases a <;> cases b <;> simp [Loop.eqOption]
theorem pairEq {α β : Type} (a b : α × β) [i : Decidable (a = b)] [DecidableEq α] [DecidableEq β] :
    @decide (a = b) i = (decide (a.1 = b.1) && decide (a.2 = b.2)) := by
  rw [Bool.eq_iff_iff]; simp [Prod.ext_iff]
theorem arrayEq {α : Type} (a b : Array α) [i : Decidable (a = b)] [DecidableEq α] :
    @decide (a = b) i = decide (a.toList = b.toList) := by
  rw [Bool.eq_iff_iff]; simp
theorem strCompare (a b : String) : compare a b = if a < b then .lt else if a = b then .eq else .gt := by
  by_cases h : a < b
  · rw [if_pos h]; exact Std.compare_eq_lt.mpr h
  · rw [if_neg h]
    by_cases e : a = b
    · rw [if_pos e]; exact Std.LawfulEqOrd.compare_eq_iff_eq.mpr e
    · rw [if_neg e]
      cases hc : compare a b with
      | lt => exact absurd (Std.compare_eq_lt.mp hc) h
      | eq => exact absurd (Std.LawfulEqOrd.compare_eq_iff_eq.mp hc) e
      | gt => rfl
theorem bne_ {α : Type} [BEq α] (a b : α) : (a != b) = !(a == b) := rfl
theorem arrGetBang {α : Type} [Inhabited α] (xs : Array α) (i : Nat) : xs[i]! = if h : i < xs.size then xs[i] else default := by
  split <;> simp_all
theorem listGetBang {α : Type} [Inhabited α] (xs : List α) (i : Nat) : xs[i]! = xs.getD i default := by simp [List.getD]
theorem arrEq {α : Type} [BEq α] (xs ys : Array α) : (xs == ys) = (xs.toList == ys.toList) := by simp
theorem id_ {α : Type} (a : α) : id a = a := rfl
theorem natZero : Nat.zero = 0 := rfl
theorem natSucc (n : Nat) : Nat.succ n = n + 1 := rfl
theorem natCast (n : Nat) : @Nat.cast Int instNatCastInt n = Int.ofNat n := rfl
theorem natCast' (n : Nat) : @IntCast.intCast Int instIntCastInt (Int.ofNat n) = Int.ofNat n := rfl
theorem ofNat_val {n : Nat} (h : n < 55296) : (Char.ofNat n).val.toNat = n := by
  have hv : n.isValidChar := .inl h
  simp [Char.ofNat, hv, Char.ofNatAux]
theorem toUpper (c : Char) : c.toUpper = if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then Char.ofNat (c.toNat - 32) else c := by
  have hc : ('a'.val ≤ c.val ∧ c.val ≤ 'z'.val) ↔ (97 ≤ c.toNat ∧ c.toNat ≤ 122) := Iff.rfl
  unfold Char.toUpper
  by_cases h : 97 ≤ c.toNat ∧ c.toNat ≤ 122
  · rw [dif_pos (hc.mpr h), if_pos h]
    apply Char.ext; apply UInt32.toNat_inj.mp
    rw [ofNat_val (by omega)]
    show (c.val + ('A'.val - 'a'.val)).toNat = _
    have h1 : ('A'.val - 'a'.val).toNat = 4294967264 := by decide
    have h2 : c.val.toNat = c.toNat := rfl
    rw [UInt32.toNat_add, h1, h2]; omega
  · rw [dif_neg (fun x => h (hc.mp x)), if_neg h]
theorem toLower (c : Char) : c.toLower = if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c := by
  have hc : (c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val) ↔ (65 ≤ c.toNat ∧ c.toNat ≤ 90) := Iff.rfl
  unfold Char.toLower
  by_cases h : 65 ≤ c.toNat ∧ c.toNat ≤ 90
  · rw [dif_pos (hc.mpr h), if_pos h]
    apply Char.ext; apply UInt32.toNat_inj.mp
    rw [ofNat_val (by omega)]
    show (c.val + ('a'.val - 'A'.val)).toNat = _
    have h1 : ('a'.val - 'A'.val).toNat = 32 := by decide
    have h2 : c.val.toNat = c.toNat := rfl
    rw [UInt32.toNat_add, h1, h2]; omega
  · rw [dif_neg (fun x => h (hc.mp x)), if_neg h]
end AsOp

/-! ## Arithmetic

Lean's functions of numbers as loops of the operations that there are, each proved equal to Lean's own. -/
namespace Arith
/-- Lean's `Nat.gcd`; `k` bounds the steps. -/
def gcd : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | k + 1, m, n => if m = 0 then n else gcd k (n % m) m
theorem gcd_go : ∀ k m n, m ≤ k → gcd k m n = Nat.gcd m n
  | 0, m, n, h => by have : m = 0 := by omega
                     subst this; simp [gcd]
  | k + 1, m, n, h => by
    rw [gcd]; split
    · next h0 => subst h0; simp
    · next h0 => rw [gcd_go k _ _ (by have := Nat.mod_lt n (Nat.pos_of_ne_zero h0); omega), Nat.gcd_rec m n]
theorem gcd_eq (m n : Nat) : Nat.gcd m n = gcd m m n := (gcd_go m m n (Nat.le_refl m)).symm
/-- Lean's `b ^ e`, times `acc`: by squares, the last of which is one that counts. -/
def pow : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, b, e, acc => if e < 2 then (if e = 0 then acc else acc * b) else pow k (b * b) (e / 2) (if e % 2 = 1 then acc * b else acc)
theorem pow_go : ∀ k b e acc, e ≤ k → pow k b e acc = acc * b ^ e
  | 0, b, e, acc, h => by have : e = 0 := by omega
                          subst this; simp [pow]
  | k + 1, b, e, acc, h => by
    rw [pow]; split
    · next h0 =>
      split
      · next h1 => subst h1; simp
      · next h1 => have : e = 1 := by omega
                   subst this; rw [Nat.pow_one]
    · next h0 =>
      rw [pow_go k _ _ _ (by omega)]
      have h2 : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
      rw [h2]; split
      · next h1 => rw [h1, Nat.pow_one, Nat.mul_assoc, Nat.mul_comm b]
      · next h1 => have : e % 2 = 0 := by omega
                   rw [this, Nat.pow_zero, Nat.mul_one]
theorem pow_eq (b e : Nat) : Nat.pow b e = pow e b e 1 := by rw [pow_go e b e 1 (Nat.le_refl e), Nat.one_mul]; rfl
/-- The same, of an integer. -/
def ipow : Nat → Int → Nat → Int → Int
  | 0, _, _, acc => acc
  | k + 1, b, e, acc => if e < 2 then (if e = 0 then acc else acc * b) else ipow k (b * b) (e / 2) (if e % 2 = 1 then acc * b else acc)
theorem ipow_go : ∀ k b e acc, e ≤ k → ipow k b e acc = acc * b ^ e
  | 0, b, e, acc, h => by have : e = 0 := by omega
                          subst this; simp [ipow]
  | k + 1, b, e, acc, h => by
    rw [ipow]; split
    · next h0 =>
      split
      · next h1 => subst h1; simp
      · next h1 => have : e = 1 := by omega
                   subst this; rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
    · next h0 =>
      rw [ipow_go k _ _ _ (by omega)]
      have h2 : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        have h3 : b * b = b ^ 2 := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
        rw [h3, ← Int.pow_mul, ← Int.pow_add, Nat.div_add_mod]
      rw [h2]; split
      · next h1 => rw [h1, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc, Int.mul_comm b]
      · next h1 => have : e % 2 = 0 := by omega
                   rw [this, Int.pow_zero, Int.mul_one]
theorem ipow_eq (b : Int) (e : Nat) : Int.pow b e = ipow e b e 1 := by rw [ipow_go e b e 1 (Nat.le_refl e), Int.one_mul]; rfl
/-- Lean's `Nat.log2 n`, and `acc`. -/
def log2 : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, n, acc => if n < 2 then acc else log2 k (n / 2) (acc + 1)
theorem log2_go : ∀ k n acc, n ≤ k → log2 k n acc = acc + Nat.log2 n
  | 0, n, acc, h => by have : n = 0 := by omega
                       subst this; simp [log2]
  | k + 1, n, acc, h => by
    rw [log2, Nat.log2_def]; split
    · next h0 => rw [ite_eq_right (by omega)]; rfl
    · next h0 => rw [log2_go k _ _ (by omega), ite_eq_left (by omega)]; omega
theorem log2_eq (n : Nat) : Nat.log2 n = log2 n n 0 := by rw [log2_go n n 0 (Nat.le_refl n), Nat.zero_add]
/-- `a` and `b` bit by bit: `f` of each pair of bits, `w` times, onto `acc`. -/
def bits (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | k + 1, a, b, w, acc => if a = 0 ∧ b = 0 then acc else
    bits f k (a / 2) (b / 2) (w * 2) (if f (decide (a % 2 = 1)) (decide (b % 2 = 1)) then acc + w else acc)
theorem bitwise_step (f : Bool → Bool → Bool) (hf : f false false = false) (a b : Nat) :
    Nat.bitwise f a b = 2 * Nat.bitwise f (a / 2) (b / 2) + if f (decide (a % 2 = 1)) (decide (b % 2 = 1)) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => rw [Nat.testBit_bitwise hf]; simp only [Nat.testBit_zero]; split <;> simp_all <;> omega
  | succ i =>
    rw [Nat.testBit_bitwise hf, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, ← Nat.testBit_bitwise hf]
    congr 1; split <;> omega
theorem bits_go (f : Bool → Bool → Bool) (hf : f false false = false) :
    ∀ k a b w acc, a + b ≤ k → bits f k a b w acc = acc + w * Nat.bitwise f a b
  | 0, a, b, w, acc, h => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; simp [bits, Nat.bitwise]
  | k + 1, a, b, w, acc, h => by
    rw [bits]; split
    · next h0 => obtain ⟨ha, hb⟩ := h0; subst ha hb; simp [Nat.bitwise]
    · next h0 =>
      rw [bits_go f hf k _ _ _ _ (by omega), bitwise_step f hf a b, Nat.mul_add, Nat.mul_assoc]
      split <;> omega
theorem and_eq (a b : Nat) : Nat.land a b = bits (fun x y => x && y) (a + b) a b 1 0 := by rw [bits_go _ rfl _ _ _ _ _ (Nat.le_refl _)]; simp [Nat.land]
theorem or_eq (a b : Nat) : Nat.lor a b = bits (fun x y => x || y) (a + b) a b 1 0 := by rw [bits_go _ rfl _ _ _ _ _ (Nat.le_refl _)]; simp [Nat.lor]
theorem xor_eq (a b : Nat) : Nat.xor a b = bits (fun x y => x != y) (a + b) a b 1 0 := by rw [bits_go _ rfl _ _ _ _ _ (Nat.le_refl _)]; simp [Nat.xor]
theorem tdiv_eq (a b : Int) : Int.tdiv a b = if a < 0 then (if b < 0 then (0 - a) / (0 - b) else 0 - (0 - a) / b) else (if b < 0 then 0 - a / (0 - b) else a / b) := by
  simp only [Int.zero_sub]
  split
  · have h1 : a.tdiv b = -((-a).tdiv b) := by rw [Int.neg_tdiv, Int.neg_neg]
    split
    · have : (-a).tdiv b = -((-a).tdiv (-b)) := by rw [Int.tdiv_neg, Int.neg_neg]
      rw [h1, this, Int.neg_neg, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    · rw [h1, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  · split
    · have : a.tdiv b = -(a.tdiv (-b)) := by rw [Int.tdiv_neg, Int.neg_neg]
      rw [this, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
theorem tmod_eq (a b : Int) : Int.tmod a b = a - b * a.tdiv b := Int.tmod_def a b
theorem fdiv_eq (a b : Int) : Int.fdiv a b = if 0 ≤ b ∨ a % b = 0 then a / b else a / b - 1 := by
  rw [Int.fdiv_eq_ediv]; simp only [Int.dvd_iff_emod_eq_zero]; split <;> simp
theorem fmod_eq (a b : Int) : Int.fmod a b = a - b * a.fdiv b := Int.fmod_def a b
/-- Lean's `Nat.sqrt`, by Newton's steps from `g` down. -/
def sqrt (n : Nat) : Nat → Nat → Nat
  | 0, g => g
  | k + 1, g => let next := (g + n / g) / 2; if next < g then sqrt n k next else g
theorem sqrt_go (n : Nat) : ∀ k g, g ≤ k → sqrt n k g = Nat.sqrt.iter n g
  | 0, g, h => by have : g = 0 := by omega
                  subst this; rw [sqrt, Nat.sqrt.iter]; simp
  | k + 1, g, h => by
    rw [sqrt, Nat.sqrt.iter]; split
    · next h0 => exact sqrt_go n k _ (by omega)
    · rfl
theorem sqrt_eq (n : Nat) : Nat.sqrt n = if n ≤ 1 then n else let g := 2 ^ (n.log2 / 2 + 1); sqrt n g g := by
  rw [Nat.sqrt]; simp only [sqrt_go n _ _ (Nat.le_refl _), Nat.shiftLeft_eq, Nat.one_mul]
theorem u8Div (a b : UInt8) : a / b = UInt8.ofNat (a.toNat / b.toNat) := by apply UInt8.toNat_inj.mp; simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toNat_lt)]
theorem u8Mod (a b : UInt8) : a % b = UInt8.ofNat (a.toNat % b.toNat) := by apply UInt8.toNat_inj.mp; simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.toNat_lt)]
theorem u8And (a b : UInt8) : a &&& b = UInt8.ofNat (a.toNat &&& b.toNat) := by apply UInt8.toNat_inj.mp; simp
theorem u8Or (a b : UInt8) : a ||| b = UInt8.ofNat (a.toNat ||| b.toNat) := by apply UInt8.toNat_inj.mp; simp
theorem u8Shl (a b : UInt8) : a <<< b = UInt8.ofNat (a.toNat * 2 ^ (b.toNat % 8)) := by apply UInt8.toNat_inj.mp; simp [Nat.shiftLeft_eq]
theorem u16Div (a b : UInt16) : a / b = UInt16.ofNat (a.toNat / b.toNat) := by apply UInt16.toNat_inj.mp; simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toNat_lt)]
theorem u16Mod (a b : UInt16) : a % b = UInt16.ofNat (a.toNat % b.toNat) := by apply UInt16.toNat_inj.mp; simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.toNat_lt)]
theorem u16And (a b : UInt16) : a &&& b = UInt16.ofNat (a.toNat &&& b.toNat) := by apply UInt16.toNat_inj.mp; simp
theorem u16Or (a b : UInt16) : a ||| b = UInt16.ofNat (a.toNat ||| b.toNat) := by apply UInt16.toNat_inj.mp; simp
theorem u16Shl (a b : UInt16) : a <<< b = UInt16.ofNat (a.toNat * 2 ^ (b.toNat % 16)) := by apply UInt16.toNat_inj.mp; simp [Nat.shiftLeft_eq]
theorem u32Div (a b : UInt32) : a / b = UInt32.ofNat (a.toNat / b.toNat) := by apply UInt32.toNat_inj.mp; simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toNat_lt)]
theorem u32Mod (a b : UInt32) : a % b = UInt32.ofNat (a.toNat % b.toNat) := by apply UInt32.toNat_inj.mp; simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.toNat_lt)]
theorem u32And (a b : UInt32) : a &&& b = UInt32.ofNat (a.toNat &&& b.toNat) := by apply UInt32.toNat_inj.mp; simp
theorem u32Or (a b : UInt32) : a ||| b = UInt32.ofNat (a.toNat ||| b.toNat) := by apply UInt32.toNat_inj.mp; simp
theorem u32Shl (a b : UInt32) : a <<< b = UInt32.ofNat (a.toNat * 2 ^ (b.toNat % 32)) := by apply UInt32.toNat_inj.mp; simp [Nat.shiftLeft_eq]
theorem u64Div (a b : UInt64) : a / b = UInt64.ofNat (a.toNat / b.toNat) := by apply UInt64.toNat_inj.mp; simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toNat_lt)]
theorem u64Mod (a b : UInt64) : a % b = UInt64.ofNat (a.toNat % b.toNat) := by apply UInt64.toNat_inj.mp; simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.toNat_lt)]
theorem u64And (a b : UInt64) : a &&& b = UInt64.ofNat (a.toNat &&& b.toNat) := by apply UInt64.toNat_inj.mp; simp
theorem u64Or (a b : UInt64) : a ||| b = UInt64.ofNat (a.toNat ||| b.toNat) := by apply UInt64.toNat_inj.mp; simp
theorem u64Shl (a b : UInt64) : a <<< b = UInt64.ofNat (a.toNat * 2 ^ (b.toNat % 64)) := by apply UInt64.toNat_inj.mp; simp [Nat.shiftLeft_eq]
end Arith

/-! ## The sizes of lists, for recursion on what is in one -/
namespace Smaller
theorem append {α} [SizeOf α] (xs ys : List α) : sizeOf (xs ++ ys) + 1 = sizeOf xs + sizeOf ys := by
  induction xs with
  | nil => simp; omega
  | cons x xs ih => simp only [List.cons_append, List.cons.sizeOf_spec]; omega
theorem reverse {α} [SizeOf α] (xs : List α) : sizeOf xs.reverse = sizeOf xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => have := append xs.reverse [x]; simp only [List.reverse_cons, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at *; omega
theorem filter {α} [SizeOf α] (p : α → Bool) (xs : List α) : sizeOf (xs.filter p) ≤ sizeOf xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.filter_cons]; split <;> simp only [List.cons.sizeOf_spec] <;> omega
theorem drop {α} [SizeOf α] (n : Nat) (xs : List α) : sizeOf (xs.drop n) ≤ sizeOf xs := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => cases n with
    | zero => simp
    | succ n => have := ih n; simp only [List.drop_succ_cons, List.cons.sizeOf_spec]; omega
theorem take {α} [SizeOf α] (n : Nat) (xs : List α) : sizeOf (xs.take n) ≤ sizeOf xs := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => cases n with
    | zero => simp; omega
    | succ n => have := ih n; simp only [List.take_succ_cons, List.cons.sizeOf_spec]; omega
theorem tail {α} [SizeOf α] (xs : List α) : sizeOf xs.tail ≤ sizeOf xs := by cases xs <;> simp
theorem toList {α} [SizeOf α] (xs : Array α) : sizeOf xs = 1 + sizeOf xs.toList := by cases xs; rfl
theorem toArray {α} [SizeOf α] (xs : List α) : sizeOf xs.toArray = 1 + sizeOf xs := rfl
theorem of_mem {α} [SizeOf α] {x : α} {xs : List α} (h : x ∈ xs) : sizeOf x < sizeOf xs := List.sizeOf_lt_of_mem h
theorem pair {α β} [SizeOf α] [SizeOf β] (p : α × β) : sizeOf p = 1 + sizeOf p.1 + sizeOf p.2 := by cases p; rfl
/-- What is in a list or an array of a value is smaller than the value: for the conversions that HostTwin.lean writes. -/
macro "leanto_part_smaller" : tactic => `(tactic| (
  repeat (rename _ ∈ (_ : List _) => h; replace h := of_mem h; revert h)
  intros
  try subst_vars
  simp_all [toList, pair]
  try omega))
/-- What a list has some of the elements of, and that theorem. -/
def parts : List (Lean.Name × Lean.Name) := [(``List.filter, ``filter), (``List.drop, ``drop), (``List.take, ``take), (``List.tail, ``tail)]
end Smaller

/-- Rewrites by the head of the term; for `decide p`, by the head of `p` and the type it compares (`none`: any). -/
def asOp : List (Lean.Name × Option Lean.Name × Lean.Name) := [
  (``ForIn.forIn, some ``List, ``Loop.forIn_list), (``ForIn.forIn, some ``Array, ``Loop.forIn_arr),
  (``ForIn.forIn, some ``Std.Legacy.Range, ``Loop.forIn_range0), (``ForIn.forIn, some ``Std.Legacy.Range, ``Loop.forIn_range),
  (``ForIn.forIn, some ``Std.Legacy.Range, ``Loop.forIn_steps),
  (``ForIn.forIn, some ``Std.Rco, ``Loop.forIn_rco0), (``ForIn.forIn, some ``Std.Rco, ``Loop.forIn_rco), (``ForIn.forIn, some ``Std.Rcc, ``Loop.forIn_rcc),
  (``Not, none, ``AsOp.not_), (``Ne, none, ``AsOp.not_), (``And, none, ``AsOp.and_), (``Or, none, ``AsOp.or_),
  (``Eq, some ``Char, ``AsOp.charEq), (``LE.le, some ``Char, ``AsOp.charLe), (``LT.lt, some ``Char, ``AsOp.charLt),
  (``GE.ge, some ``Char, ``AsOp.charLe), (``GT.gt, some ``Char, ``AsOp.charLt),
  (``Eq, some ``UInt8, ``AsOp.u8Eq), (``LE.le, some ``UInt8, ``AsOp.u8Le), (``LT.lt, some ``UInt8, ``AsOp.u8Lt),
  (``GE.ge, some ``UInt8, ``AsOp.u8Le), (``GT.gt, some ``UInt8, ``AsOp.u8Lt),
  (``Eq, some ``UInt16, ``AsOp.u16Eq), (``LE.le, some ``UInt16, ``AsOp.u16Le), (``LT.lt, some ``UInt16, ``AsOp.u16Lt),
  (``GE.ge, some ``UInt16, ``AsOp.u16Le), (``GT.gt, some ``UInt16, ``AsOp.u16Lt),
  (``Eq, some ``UInt32, ``AsOp.u32Eq), (``LE.le, some ``UInt32, ``AsOp.u32Le), (``LT.lt, some ``UInt32, ``AsOp.u32Lt),
  (``GE.ge, some ``UInt32, ``AsOp.u32Le), (``GT.gt, some ``UInt32, ``AsOp.u32Lt),
  (``Eq, some ``UInt64, ``AsOp.u64Eq), (``LE.le, some ``UInt64, ``AsOp.u64Le), (``LT.lt, some ``UInt64, ``AsOp.u64Lt),
  (``GE.ge, some ``UInt64, ``AsOp.u64Le), (``GT.gt, some ``UInt64, ``AsOp.u64Lt),
  (``HDiv.hDiv, some ``UInt8, ``Arith.u8Div), (``HMod.hMod, some ``UInt8, ``Arith.u8Mod), (``HAnd.hAnd, some ``UInt8, ``Arith.u8And), (``HOr.hOr, some ``UInt8, ``Arith.u8Or), (``HShiftLeft.hShiftLeft, some ``UInt8, ``Arith.u8Shl),
  (``HDiv.hDiv, some ``UInt16, ``Arith.u16Div), (``HMod.hMod, some ``UInt16, ``Arith.u16Mod), (``HAnd.hAnd, some ``UInt16, ``Arith.u16And), (``HOr.hOr, some ``UInt16, ``Arith.u16Or), (``HShiftLeft.hShiftLeft, some ``UInt16, ``Arith.u16Shl),
  (``HDiv.hDiv, some ``UInt32, ``Arith.u32Div), (``HMod.hMod, some ``UInt32, ``Arith.u32Mod), (``HAnd.hAnd, some ``UInt32, ``Arith.u32And), (``HOr.hOr, some ``UInt32, ``Arith.u32Or), (``HShiftLeft.hShiftLeft, some ``UInt32, ``Arith.u32Shl),
  (``HDiv.hDiv, some ``UInt64, ``Arith.u64Div), (``HMod.hMod, some ``UInt64, ``Arith.u64Mod), (``HAnd.hAnd, some ``UInt64, ``Arith.u64And), (``HOr.hOr, some ``UInt64, ``Arith.u64Or), (``HShiftLeft.hShiftLeft, some ``UInt64, ``Arith.u64Shl),
  (``Nat.casesOn, none, ``AsOp.natCases), (``Eq.ndrec_symm, none, ``AsOp.ndrecSymm), (``Eq.ndrec, none, ``AsOp.ndrec),
  (``Eq.rec, none, ``AsOp.eqRec), (``Eq, some ``Bool, ``AsOp.boolEq), (``Eq, some ``List, ``AsOp.listEq),
  (``Eq, some ``Option, ``AsOp.optionEq), (``Eq, some ``Prod, ``AsOp.pairEq), (``Eq, some ``Array, ``AsOp.arrayEq),
  (``id, none, ``AsOp.id_), (``bne, none, ``AsOp.bne_), (``Nat.zero, none, ``AsOp.natZero), (``Nat.succ, none, ``AsOp.natSucc), (``Array.all, none, ``Loop.arrAll), (``Array.any, none, ``Loop.arrAny), (``Array.isEmpty, none, ``Loop.arrIsEmpty),
  (``Array.foldl, none, ``Loop.arrFoldl), (``Array.filter, none, ``Loop.arrFilter), (``Array.contains, none, ``Loop.arrContains), (``GetElem?.getElem!, some ``Array, ``AsOp.arrGetBang), (``GetElem?.getElem!, some ``List, ``AsOp.listGetBang),
  (``BEq.beq, some ``Array, ``AsOp.arrEq), (``Ord.compare, some ``String, ``AsOp.strCompare), (``Nat.cast, some ``Int, ``AsOp.natCast),
  (``Char.toUpper, none, ``AsOp.toUpper), (``Char.toLower, none, ``AsOp.toLower),
  (``UInt32.toNat, none, ``AsOp.charValNat), (``Char.val, none, ``AsOp.charVal),
  (``Neg.neg, some ``Int, ``AsOp.intNeg), (``Int.neg, none, ``AsOp.intNeg), (``Int.natAbs, none, ``AsOp.natAbs),
  (``String.isEmpty, none, ``AsOp.strIsEmpty), (``String.length, none, ``AsOp.strLength),
  (``LE.le, some ``String, ``AsOp.strLe), (``GE.ge, some ``String, ``AsOp.strGe),
  (``LE.le, some ``Leanto.Nat53, ``AsOp.nat53Le), (``LT.lt, some ``Leanto.Nat53, ``AsOp.nat53Lt),
  (``GE.ge, some ``Leanto.Nat53, ``AsOp.nat53Le), (``GT.gt, some ``Leanto.Nat53, ``AsOp.nat53Lt),
  (``Eq, some ``Leanto.Nat53, ``AsOp.nat53Eq),
  (``LE.le, some ``Leanto.Int53, ``AsOp.int53Le), (``LT.lt, some ``Leanto.Int53, ``AsOp.int53Lt),
  (``GE.ge, some ``Leanto.Int53, ``AsOp.int53Le), (``GT.gt, some ``Leanto.Int53, ``AsOp.int53Lt),
  (``Eq, some ``Leanto.Int53, ``AsOp.int53Eq)]

/-- The equation a library function is translated by, instead of its definition. -/
def loopEqn : List (Lean.Name × Lean.Name) := [
  (``List.length, ``Loop.length_eq), (``List.map, ``Loop.map_eq), (``List.filter, ``Loop.filter_eq),
  (``List.filterMap, ``Loop.filterMap_eq), (``List.flatMap, ``Loop.flatMap_eq), (``List.append, ``Loop.append_eq),
  (``List.foldr, ``Loop.foldr_eq), (``List.take, ``Loop.take_eq), (``List.getLast?, ``Loop.getLast_eq),
  (``List.merge, ``Loop.merge_eq), (``List.mergeSort, ``Loop.mergeSort_eq),
  (``List.flatten, ``Loop.flatten_eq), (``List.intersperse, ``Loop.intersperse_eq), (``List.eraseIdx, ``Loop.eraseIdx_eq),
  (``List.erase, ``Loop.erase_eq), (``Nat.shiftRight, ``Loop.shiftRight_eq),
  (``Nat.gcd, ``Arith.gcd_eq), (``Nat.pow, ``Arith.pow_eq), (``Int.pow, ``Arith.ipow_eq), (``Nat.log2, ``Arith.log2_eq), (``Nat.sqrt, ``Arith.sqrt_eq),
  (``Nat.land, ``Arith.and_eq), (``Nat.lor, ``Arith.or_eq), (``Nat.xor, ``Arith.xor_eq),
  (``Int.tdiv, ``Arith.tdiv_eq), (``Int.tmod, ``Arith.tmod_eq), (``Int.fdiv, ``Arith.fdiv_eq), (``Int.fmod, ``Arith.fmod_eq),
  (``Array.set!, ``Loop.arrSetBang), (``Array.modify, ``Loop.arrModify),
  (``Array.eraseIdx!, ``Loop.arrEraseBang),
  (``List.takeWhile, ``Loop.takeWhile_eq), (``List.zipWith, ``Loop.zipWith_eq), (``Array.map, ``Loop.arrayMap_eq)]

end Leanto.Core
