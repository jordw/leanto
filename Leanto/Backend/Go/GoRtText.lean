import Leanto.Backend.Go.GoRtList
/-!
# What the texts of chars.go have in memory

A list of characters is a string, and maybe the address of the rest of the list. None of it ever changes. The bytes that a function
writes a new string in are its own.
-/
namespace Leanto.Backend.Go.Rt
open RuntimeGo HostGo
open Check.Read (X)

/-! ## Texts by their bytes -/

theorem size_nil : size [] = 0 := rfl
theorem size_cons {c : Char} {t : List Char} : size (c :: t) = c.utf8Size + size t := by simp [size]
theorem size_append {s t : List Char} : size (s ++ t) = size s + size t := by simp [size]
theorem size_pos {t : List Char} (h : t ≠ []) : 0 < size t := by
  cases t with | nil => exact absurd rfl h | cons c t => rw [size_cons]; have := Char.utf8Size_pos c; omega
theorem cut_app : ∀ (s t : List Char), cutAt (size s) (s ++ t) = some (s, t)
  | [], t => by rw [size_nil, List.nil_append, cutAt]
  | c :: s, t => by
    have p := Char.utf8Size_pos c
    obtain ⟨k, e⟩ : ∃ k, size (c :: s) = k + 1 := ⟨size (c :: s) - 1, by rw [size_cons]; omega⟩
    have e' := e; rw [size_cons] at e'
    rw [e, List.cons_append, cutAt, ite_eq_left (by omega), show k + 1 - c.utf8Size = size s by omega, cut_app s t]; rfl
theorem slice_first {s : List Char} {c : Char} : slice (.s (c :: s)) 0 c.utf8Size = some (.s [c]) := by
  unfold slice; simp only [cut_one, Option.bind_some, Nat.zero_le, ite_true]; rw [cutAt]; rfl

/-! ## The characters in a room -/

theorem chars_nil {ds i} : chars ds i i = some [] := by rw [chars]; simp
theorem chars_cons {ds : List (Nat × Char)} {i j : Nat} {c : Char} {t} : chars ds i j = some (c :: t) ↔ ds.lookup i = some c ∧ i + c.utf8Size ≤ j ∧ chars ds (i + c.utf8Size) j = some t := by
  have p := Char.utf8Size_pos c
  constructor
  · intro h; rw [chars] at h
    split at h
    · cases h
    · cases e : ds.lookup i with
      | none => rw [e] at h; cases h
      | some d =>
        rw [e] at h; simp only [Option.bind_some] at h
        split at h
        · obtain ⟨u, hu, e'⟩ := Option.map_eq_some_iff.1 h; cases e'; exact ⟨rfl, ‹_›, hu⟩
        · cases h
  · rintro ⟨a, b, d⟩
    rw [chars, ite_eq_right (by omega), a]; simp only [Option.bind_some]; rw [ite_eq_left b, d]; rfl
theorem chars_empty {ds : List (Nat × Char)} {i j : Nat} (h : chars ds i j = some []) : i = j := by
  rw [chars] at h
  split at h
  · assumption
  · cases e : ds.lookup i with
    | none => rw [e] at h; cases h
    | some d =>
      rw [e] at h; simp only [Option.bind_some] at h
      split at h
      · obtain ⟨u, hu, e'⟩ := Option.map_eq_some_iff.1 h; cases e'
      · cases h
theorem chars_size {ds : List (Nat × Char)} {j : Nat} : ∀ {t : List Char} {i : Nat}, chars ds i j = some t → j = i + size t
  | [], _, h => by rw [chars_empty h, size_nil, Nat.add_zero]
  | c :: t, i, h => by have := chars_size (chars_cons.1 h).2.2; rw [size_cons]; omega
theorem lookup_app {ds es : List (Nat × Char)} {i : Nat} {c} (h : ds.lookup i = some c) : (ds ++ es).lookup i = some c := by rw [List.lookup_append, h]; rfl
/-- Who reads what is there doesn't see what is written after. -/
theorem chars_app {ds es : List (Nat × Char)} {j : Nat} : ∀ {t : List Char} {i : Nat}, chars ds i j = some t → chars (ds ++ es) i j = some t
  | [], _, h => by rw [chars_empty h]; exact chars_nil
  | _ :: _, _, h => by obtain ⟨a, b, c⟩ := chars_cons.1 h; exact chars_cons.2 ⟨lookup_app a, b, chars_app c⟩
theorem chars_pre {ds : List (Nat × Char)} {j : Nat} {s : List Char} : ∀ {t : List Char} {i : Nat}, chars ds i j = some (t ++ s) → chars ds i (i + size t) = some t
  | [], i, _ => by rw [size_nil]; exact chars_nil
  | c :: t, i, h => by
    obtain ⟨a, _, d⟩ := chars_cons.1 h
    refine chars_cons.2 ⟨a, by rw [size_cons]; omega, ?_⟩
    have := chars_pre (t := t) d; rwa [show i + c.utf8Size + size t = i + size (c :: t) by rw [size_cons]; omega] at this
/-- Every character ends where `u` says or before. -/
def Below (ds : List (Nat × Char)) (u : Nat) : Prop := ∀ d ∈ ds, d.1 + d.2.utf8Size ≤ u
theorem lookup_none {ds : List (Nat × Char)} {i : Nat} (h : ∀ d ∈ ds, d.1 ≠ i) : ds.lookup i = none := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨k, c⟩ := d
    have := h (k, c) List.mem_cons_self
    rw [List.lookup_cons, show (i == k) = false by simpa using Ne.symm this]
    exact ih fun d hd => h d (List.mem_cons_of_mem _ hd)
theorem Below.none {ds : List (Nat × Char)} {u : Nat} (h : Below ds u) : ds.lookup u = none :=
  lookup_none fun d hd e => by have := h d hd; have := Char.utf8Size_pos d.2; omega
/-- One more character, after the others. -/
theorem chars_snoc {ds : List (Nat × Char)} {j : Nat} {c : Char} (h : ds.lookup j = none) : ∀ {t : List Char} {i : Nat}, chars ds i j = some t → chars (ds ++ [(j, c)]) i (j + c.utf8Size) = some (t ++ [c])
  | [], _, e => by
    rw [chars_empty e]
    exact chars_cons.2 ⟨by rw [List.lookup_append, h]; simp, Nat.le_refl _, chars_nil⟩
  | _ :: _, _, e => by
    obtain ⟨a, b, d⟩ := chars_cons.1 e
    exact chars_cons.2 ⟨lookup_app a, by omega, chars_snoc h d⟩
/-- … and one before them. -/
theorem chars_front {ds : List (Nat × Char)} {i j : Nat} {c : Char} {t : List Char} (h : ds.lookup i = none) (e : chars ds (i + c.utf8Size) j = some t) : chars (ds ++ [(i, c)]) i j = some (c :: t) :=
  chars_cons.2 ⟨by rw [List.lookup_append, h]; simp, by have := chars_size e; omega, chars_app e⟩

/-! ## Writing -/

/-- Where the characters of a text that starts at `i` are. -/
def lay : Nat → List Char → List (Nat × Char)
  | _, [] => []
  | i, c :: t => (i, c) :: lay (i + c.utf8Size) t
theorem lay_fold : ∀ (t : List Char) (i : Nat) (r : List (Nat × Char)), (t.foldl (fun (at_, r) c => (at_ + c.utf8Size, r ++ [(at_, c)])) (i, r)).2 = r ++ lay i t
  | [], i, r => by simp [lay]
  | c :: t, i, r => by rw [List.foldl_cons, lay_fold t]; simp [lay]
theorem lay_below : ∀ (t : List Char) (i : Nat), Below (lay i t) (i + size t)
  | [], _, _, h => by cases h
  | c :: t, i, d, h => by
    rw [size_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp only; omega
    · have := lay_below t _ d h; omega
theorem chars_lay : ∀ (t : List Char) (i : Nat) (es : List (Nat × Char)), (∀ d ∈ es, d.1 < i) → chars (es ++ lay i t) i (i + size t) = some t
  | [], i, es, _ => by rw [size_nil]; exact chars_nil
  | c :: t, i, es, h => by
    have p := Char.utf8Size_pos c
    have := chars_lay t (i + c.utf8Size) (es ++ [(i, c)]) fun d hd => by
      rcases List.mem_append.1 hd with hd | hd
      · have := h d hd; omega
      · simp at hd; subst hd; simp only; omega
    rw [List.append_assoc] at this
    refine chars_cons.2 ⟨by rw [List.lookup_append, lookup_none fun d hd e => by have := h d hd; omega]; simp [lay], by rw [size_cons]; omega, ?_⟩
    rw [size_cons, ← Nat.add_assoc]; exact this
theorem write_is {H : Heap} {a i : Nat} {t : List Char} {ds} (h : H[a]? = some (.room ds)) (hd : ∀ d ∈ ds, d.1 + d.2.utf8Size ≤ i ∨ i + size t ≤ d.1) :
    write H a i t = some (H.set a (.room (ds ++ lay i t))) := by
  unfold write; rw [h]; dsimp only
  rw [ite_eq_left (List.all_eq_true.2 fun d m => by simpa using hd d m), lay_fold]; rfl

/-! ## What a value of `Chars` is -/

def chv (t : List Char) (x : V) : V := .o "Chars" [("s", .s t), ("next", x)]
/-- `v` is the list `cs`. -/
inductive Chs (H : Heap) : List Char → V → Prop
  | plain {t} : Chs H t (chv t .nil)
  | more {a t w rest} : t ≠ [] → H[a]? = some w → Chs H rest w → Chs H (t ++ rest) (chv t (.p a))
theorem Chs.is {H : Heap} {cs v} (h : Chs H cs v) : ∃ t x, v = chv t x := by cases h <;> exact ⟨_, _, rfl⟩
/-- Who holds a list still holds the same one after any call. -/
theorem Chs.ext {H H' : Heap} (e : Ext H H') {cs v} (h : Chs H cs v) : Chs H' cs v := by
  induction h with
  | plain => exact .plain
  | more t h _ ih => exact .more t (e.at_ h) ih
/-- The text of a list is empty in the empty list alone. -/
theorem Chs.nil_iff {H : Heap} {cs t x} (l : Chs H cs (chv t x)) : t = [] ↔ cs = [] := by
  generalize e : chv t x = v at l
  cases l with
  | plain => cases e; exact Iff.rfl
  | more t0 => cases e; simp [t0]
theorem Chs.size_le {H : Heap} {cs t x} (l : Chs H cs (chv t x)) : size t ≤ size cs := by
  generalize e : chv t x = v at l
  cases l with
  | plain => cases e; exact Nat.le_refl _
  | more => cases e; rw [size_append]; omega
/-- A list's first character is that of its text; what is left of the list has what is left of the text, or is the rest. -/
theorem Chs.uncons {H : Heap} {c cs t x} (l : Chs H (c :: cs) (chv t x)) : ∃ t', t = c :: t' ∧
    ((t' ≠ [] ∧ Chs H cs (chv t' x)) ∨ (t' = [] ∧ x = .nil ∧ cs = []) ∨ ∃ a w, t' = [] ∧ x = .p a ∧ H[a]? = some w ∧ Chs H cs w) := by
  generalize e : chv t x = v at l; generalize e' : c :: cs = l' at l
  cases l with
  | plain =>
    cases e; subst e'
    by_cases h : cs = []
    · exact ⟨_, rfl, .inr (.inl ⟨h, rfl, h⟩)⟩
    · exact ⟨_, rfl, .inl ⟨h, .plain⟩⟩
  | more t0 h r =>
    cases e
    match t, t0 with
    | d :: t, _ =>
      cases e'
      by_cases h0 : t = []
      · subst h0; exact ⟨_, rfl, .inr (.inr ⟨_, _, rfl, rfl, h, r⟩)⟩
      · exact ⟨_, rfl, .inl ⟨h0, .more h0 h r⟩⟩
theorem Chs.one {H : Heap} {cs v} (l : Chs H cs v) : ∀ {ds}, Chs H ds v → cs = ds := by
  induction l with
  | plain => intro ds l'; generalize e : chv _ _ = v at l'; cases l' <;> cases e; rfl
  | more t h r ih =>
    intro ds l'; generalize e : chv _ _ = v at l'
    cases l' with
    | plain => cases e
    | more t' h' r' => cases e; rw [h] at h'; cases h'; rw [ih r']
end Leanto.Backend.Go.Rt
