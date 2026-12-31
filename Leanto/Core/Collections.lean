import Leanto.Core.Core
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# Ordered maps and sets (`Leanto.Key`, `Leanto.Map`, `Leanto.Set`)

Balanced trees translated and proved like user code: nothing here is a target
runtime primitive, so every language shares the same ordered collection semantics.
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
