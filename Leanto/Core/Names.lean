import Lean.ToExpr
/-!
# Names, compared by number

The proofs of `leanto gen` work by evaluation, and most of what they evaluated was one name against
another. The kernel has no quick way to compare two strings: it works out the bytes of each and
compares those, for every pair. So a function's place in the program, not what it does, decided how
long its proof took to check, and the whole grew with the square of the program.

Here a name has a number, and the kernel compares numbers at once. `same`, `has` and `look` are
`==`, `List.contains` and `List.lookup` by those numbers, equal to them (`same_eq`, `has_eq`,
`look_eq`); compiled code runs the plain ones. `Tree` finds a name among many without passing the
others. `lookup_at` finds a function by its position, given once that the program's names differ.
-/
namespace Leanto.Core.Names

/-- Digits in base `b`, each from 1 to `b - 1`: no two lists have the same number. -/
def digits {α : Type} (d : α → Nat) (b : Nat) (l : List α) : Nat := l.foldr (fun a n => n * b + (d a + 1)) 0

theorem digits_inj {α : Type} {d : α → Nat} {b : Nat} (hd : ∀ x y, d x = d y → x = y) (hb : ∀ x, d x + 1 < b) :
    ∀ {l m : List α}, digits d b l = digits d b m → l = m
  | [], [], _ => rfl
  | [], y :: m, h => by simp only [digits, List.foldr] at h; omega
  | x :: l, [], h => by simp only [digits, List.foldr] at h; omega
  | x :: l, y :: m, h => by
    have h : digits d b l * b + (d x + 1) = digits d b m * b + (d y + 1) := h
    have hx := hb x; have hy := hb y
    have e1 := congrArg (· % b) h
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e1
    have e2 : digits d b l * b = digits d b m * b := by omega
    rw [hd x y (by omega), digits_inj hd hb (Nat.eq_of_mul_eq_mul_right (by omega) e2)]

/-- A string's number, from its bytes. -/
def key (s : String) : Nat := digits UInt8.toNat 257 s.toByteArray.data.toList

theorem key_inj {a b : String} (h : key a = key b) : a = b := by
  have := digits_inj (fun x y => UInt8.toNat_inj.mp) (fun x => by have := x.toNat_lt; omega) h
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp this))

/-- `a == b`. -/
def same (a b : String) : Bool := Nat.beq (key a) (key b)

theorem same_eq (a b : String) : same a b = (a == b) := by
  by_cases h : a = b
  · subst h; simp [same]
  · have : key a ≠ key b := fun e => h (key_inj e)
    rw [beq_eq_false_iff_ne.mpr h]
    exact Bool.eq_false_iff.mpr fun e => this (Nat.eq_of_beq_eq_true e)

def sameRun (a b : String) : Bool := a == b
@[csimp] theorem same_run : @same = @sameRun := by funext a b; exact same_eq a b

/-- Whether two names are one, for `decide (a = b)`: where it is an instance (`attribute [local instance high]`), the kernel
compares numbers. -/
@[reducible] def dec (a b : String) : Decidable (a = b) :=
  match h : same a b with
  | true => .isTrue (by rw [same_eq] at h; exact eq_of_beq h)
  | false => .isFalse (by rw [same_eq] at h; exact ne_of_beq_false h)

/-- `u.contains x`. -/
def has (u : List String) (x : String) : Bool := u.any (same x)

theorem has_eq (u : List String) (x : String) : has u x = u.contains x := by
  induction u with
  | nil => rfl
  | cons y u ih => simp only [has, List.any_cons, List.contains_cons, same_eq] at ih ⊢; rw [ih]

/-- `l.lookup x`. -/
def look {α : Type} (x : String) : List (String × α) → Option α
  | [] => none
  | (y, a) :: l => match same x y with
    | true => some a
    | false => look x l

theorem look_eq {α : Type} (x : String) : ∀ l : List (String × α), look x l = l.lookup x
  | [] => rfl
  | (y, a) :: l => by rw [look, List.lookup, same_eq, look_eq x l]; cases x == y <;> rfl

/-! ## A search tree of names -/

/-- Entries by name, in the order of the names' numbers. -/
inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (k : Nat) (x : String) (a : α) (r : Tree α)
  deriving Lean.ToExpr

namespace Tree
variable {α : Type}

/-- The entry whose name has the number `n`. -/
def find (n : Nat) : Tree α → Option α
  | .leaf => none
  | .node l k _ a r => match Nat.beq n k with
    | true => some a
    | false => match Nat.blt n k with
      | true => find n l
      | false => find n r

/-- `p` of each entry, and that its number is its name's. -/
def All (p : String → α → Prop) : Tree α → Prop
  | .leaf => True
  | .node l k x a r => (key x = k ∧ p x a) ∧ All p l ∧ All p r

/-- What a name finds is an entry of that name. -/
theorem find_ok {p : String → α → Prop} {x : String} {a : α} : ∀ {t : Tree α}, t.All p → t.find (key x) = some a → p x a
  | .leaf, _, h => by simp [find] at h
  | .node l k y b r, ⟨⟨hk, hp⟩, hl, hr⟩, h => by
    unfold find at h
    split at h
    · rename_i e
      cases h
      rw [key_inj (hk.trans (Nat.eq_of_beq_eq_true e).symm)] at hp; exact hp
    · split at h
      · exact find_ok hl h
      · exact find_ok hr h

/-- A list in order, as a tree of the least depth; `n` is at least its length. -/
def ofSorted : Nat → List (Nat × String × α) → Tree α
  | 0, _ => .leaf
  | n + 1, l => match l.drop (l.length / 2) with
    | [] => .leaf
    | (k, x, a) :: r => .node (ofSorted n (l.take (l.length / 2))) k x a (ofSorted n r)

def ofList (l : List (String × α)) : Tree α :=
  ofSorted l.length ((l.map fun (x, a) => (key x, x, a)).mergeSort fun a b => a.1 ≤ b.1)

end Tree

/-! ## A program's functions, by position -/

/-- A name's number, from its characters: for the kernel, quicker still than from a string. -/
def charKey (l : List Char) : Nat := digits Char.toNat 1114113 l

theorem charKey_inj {l m : List Char} (h : charKey l = charKey m) : l = m :=
  digits_inj (fun x y => Char.toNat_inj.mp)
    (fun x => by have := x.valid; simp only [UInt32.isValidChar, Nat.isValidChar] at this; simp only [Char.toNat]; omega) h

def distinct : List Nat → Bool
  | [] => true
  | k :: ks => !ks.any (Nat.beq k) && distinct ks

theorem distinct_nodup : ∀ {ks : List Nat}, distinct ks = true → ks.Nodup
  | [], _ => .nil
  | k :: ks, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hk => ?_, distinct_nodup h.2⟩
    have := List.any_eq_false.mp h.1 k hk; simp at this

/-- A program's names differ, given the characters of each. -/
theorem nodup_of {l : List String} {names : List (List Char)} (hn : l = names.map String.ofList)
    (hd : distinct (names.map charKey) = true) : l.Nodup := by
  subst hn
  have h : names.Pairwise (· ≠ ·) :=
    List.Pairwise.of_map charKey (fun _ _ h e => h (congrArg charKey e)) (distinct_nodup hd)
  exact h.map String.ofList fun _ _ h e => h (String.ofList_injective e)

/-- The entry at `i` is what its name finds, in a list whose names differ. -/
theorem lookup_at {α : Type} : ∀ {P : List (String × α)}, (P.map (·.1)).Nodup →
    ∀ (i : Nat) {f : String} {a : α}, P[i]? = some (f, a) → P.lookup f = some a
  | [], _, i, _, _, h => by simp at h
  | (g, b) :: P, hn, i, f, a, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    match i with
    | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; simp [List.lookup, h.1, h.2]
    | i + 1 =>
      simp only [List.getElem?_cons_succ] at h
      have hne : (f == g) = false :=
        beq_eq_false_iff_ne.mpr fun e => hn.1 (e ▸ List.mem_map.mpr ⟨(f, a), List.mem_of_getElem? h, rfl⟩)
      simp only [List.lookup, hne]
      exact lookup_at hn.2 i h

end Leanto.Core.Names
