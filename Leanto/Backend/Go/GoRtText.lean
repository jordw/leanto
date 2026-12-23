import Leanto.Backend.Go.GoRtList
/-!
# What the texts of chars.go have in memory

A list of characters may have its text in bytes that others have too, and `ConsChar` writes after it. `WF` is what is always so of a
memory: bytes belong to one `ext`, and none are written after what its `used` says. `Grow` is what a call may do to it; `Chs.grow`:
who holds a list still holds the same one after that.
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
/-- No place inside a character is one to cut at. -/
theorem cut_inside {c : Char} {k : Nat} (h0 : 0 < k) (hk : k < c.utf8Size) : ∀ s : List Char, cutAt (size s + k) (s ++ [c]) = none
  | [] => by obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
             rw [size_nil, Nat.zero_add, List.nil_append, cutAt, ite_eq_right (by omega)]
  | d :: s => by
    obtain ⟨j, e⟩ : ∃ j, size (d :: s) + k = j + 1 := ⟨size (d :: s) + k - 1, by omega⟩
    have e' := e; rw [size_cons] at e'
    rw [e, List.cons_append, cutAt, ite_eq_left (by omega), show j + 1 - d.utf8Size = size s + k by omega, cut_inside h0 hk s]; rfl
theorem slice_back {s : List Char} {c : Char} : slice (.s (s ++ [c])) 0 (size s) = some (.s s) := by
  unfold slice; simp only [cut_app, Option.bind_some, Nat.zero_le, ite_true]; rw [cutAt]; rfl
theorem slice_last {s : List Char} {c : Char} : slice (.s (s ++ [c])) (size s) (size (s ++ [c])) = some (.s [c]) := by
  unfold slice; simp only [cut_all, cut_app, Option.bind_some]; rw [ite_eq_left (by rw [size_append]; omega)]; rfl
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

/-! ## Memory -/

/-- An `ext` is a cell of its own, or a part of a `room` or a `tied`. -/
inductive Kind where | ext | room (small : V) | tied (rest : V)
def Kind.name : Kind → String | .ext => "ext" | .room _ => "room" | .tied _ => "tied"
def Kind.pre : Kind → List (String × V) | .ext => [] | .room v => [("small", v)] | .tied v => [("rest", v)]
def xcell (k : Kind) (u : Int) (n : Nat) (bf nx : V) (b : Bool) : V :=
  .o k.name (k.pre ++ [("used", .i "int64" u), ("size", .i "int" n), ("buf", bf), ("next", nx), ("back", .b b)])
theorem xcell_inj {k k' u u' n n' bf bf' nx nx' b b'} (h : xcell k u n bf nx b = xcell k' u' n' bf' nx' b') : k = k' ∧ u = u' ∧ n = n' ∧ bf = bf' ∧ nx = nx' ∧ b = b' := by
  cases k <;> cases k' <;> simp [xcell, Kind.name, Kind.pre] at h ⊢ <;> simp_all <;> omega
theorem calm_x {k u n bf nx b} : calm (xcell k u n bf nx b) = true ↔ n = 0 := by
  cases k <;> cases n <;> simp [calm, xcell, Kind.name, Kind.pre, List.lookup] <;> split <;> simp_all <;> omega
theorem nc {k u n bf nx b} (h : n ≠ 0) : calm (xcell k u n bf nx b) = false := by
  cases c : calm (xcell k u n bf nx b)
  · rfl
  · exact absurd (calm_x.1 c) h
/-- What has room for more text has it to itself, and nothing is written there after what is in use. -/
structure WF (H : Heap) : Prop where
  none : H[0]? = some (xcell .ext (-1) 0 .nil .nil true)
  own : ∀ (a : Nat) (v : V), H[a]? = some v → calm v = false → ∃ (k : Kind) (u n r : Nat) (ds : List (Nat × Char)) (nx : V) (b : Bool), v = xcell k u n (.bs r 0 n n) nx b ∧ H[r]? = some (.room ds) ∧ Below ds u ∧ n < 9223372036854775808
  one : ∀ (a a' : Nat) k k' u u' n n' r m m' (nx nx' : V) b b', n ≠ 0 → n' ≠ 0 → H[a]? = some (xcell k u n (.bs r 0 m m) nx b) → H[a']? = some (xcell k' u' n' (.bs r 0 m' m') nx' b') → a = a'
/-- What a cell may become. -/
inductive Step : V → V → Prop
  | same {v} : Step v v
  | used {k u u' n bf nx b} : u ≤ u' → Step (xcell k u n bf nx b) (xcell k u' n bf nx b)
  | room {ds es} : Step (.room ds) (.room (ds ++ es))
theorem Step.trans {a b c : V} (x : Step a b) (y : Step b c) : Step a c := by
  cases x with
  | same => exact y
  | used h =>
    generalize e : xcell _ _ _ _ _ _ = v at y
    cases y with
    | same => rw [← e]; exact .used h
    | used h' => obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := xcell_inj e; exact .used (Int.le_trans h h')
    | room => cases e
  | room =>
    generalize e : V.room _ = v at y
    cases y with
    | same => rw [← e]; exact .room
    | used => cases e
    | room => cases e; rw [List.append_assoc]; exact .room
/-- What a call does to memory. -/
structure Grow (H H' : Heap) : Prop where
  cells : ∀ (i : Nat) (v : V), H[i]? = some v → ∃ v', H'[i]? = some v' ∧ Step v v'
  wf : WF H → WF H'
theorem Grow.refl {H : Heap} : Grow H H := ⟨fun _ v h => ⟨v, h, .same⟩, id⟩
theorem Grow.trans {H H' H'' : Heap} (x : Grow H H') (y : Grow H' H'') : Grow H H'' :=
  ⟨fun i v h => by obtain ⟨v', h', s⟩ := x.cells i v h; obtain ⟨v'', h'', s'⟩ := y.cells i v' h'; exact ⟨v'', h'', s.trans s'⟩, y.wf ∘ x.wf⟩
theorem Ext.grow {H H' : Heap} (e : Ext H H') : Grow H H' := by
  refine ⟨fun i v h => ⟨v, e.at_ h, .same⟩, fun w => ?_⟩
  have old : ∀ (a : Nat) v, H'[a]? = some v → calm v = false → H[a]? = some v := by
    obtain ⟨T, rfl, cT⟩ := e
    intro i v e c
    by_cases l : i < H.length
    · rwa [List.getElem?_append_left l] at e
    · rw [List.getElem?_append_right (by omega)] at e
      have := List.all_eq_true.1 cT v (List.mem_of_getElem? e); rw [c] at this; cases this
  refine ⟨e.at_ w.none, fun a v h c => ?_, fun a a' k k' u u' n n' r m m' nx nx' b b' h h' x y => w.one a a' k k' u u' n n' r m m' nx nx' b b' h h' (old _ _ x (nc h)) (old _ _ y (nc h'))⟩
  obtain ⟨k, u, n, r, ds, nx, b, e1, e2, e3⟩ := w.own a v (old a v h c) c
  exact ⟨k, u, n, r, ds, nx, b, e1, e.at_ e2, e3⟩

/-! ## What a value of `Chars` is -/

def chv (t : List Char) (x : V) : V := .o "Chars" [("s", .s t), ("x", x)]
/-- A text in the order that its `ext` says. -/
def way (b : Bool) (t : List Char) : List Char := if b then t.reverse else t
/-- Where the `ext` has bytes, the text is the first of them. -/
def Fits (H : Heap) (t : List Char) (u : Int) (n : Nat) (bf : V) (b : Bool) : Prop :=
  n = 0 ∨ b = true ∧ ∃ r ds, bf = .bs r 0 n n ∧ H[r]? = some (.room ds) ∧ chars ds 0 (size t) = some t ∧ (size t : Int) ≤ u
/-- `nx` is the address of `w`. -/
def At (H : Heap) (nx w : V) : Prop := (∃ c, nx = .p c ∧ H[c]? = some w) ∨ ∃ c u n bf nx' b, nx = .pf c "rest" ∧ H[c]? = some (xcell (.tied w) u n bf nx' b)
/-- `v` is the list `cs`. -/
inductive Chs (H : Heap) : List Char → V → Prop
  | plain {t} : Chs H t (chv t .nil)
  | last {a k u n bf b t} : H[a]? = some (xcell k u n bf .nil b) → t ≠ [] → Fits H t u n bf b → Chs H (way b t) (chv t (.p a))
  | more {a k u n bf b t nx w rest} : H[a]? = some (xcell k u n bf nx b) → t ≠ [] → Fits H t u n bf b → At H nx w → Chs H rest w → Chs H (way b t ++ rest) (chv t (.p a))
theorem Chs.is {H : Heap} {cs v} (h : Chs H cs v) : ∃ t x, v = chv t x := by cases h <;> exact ⟨_, _, rfl⟩
theorem step_chv {t x v} (s : Step (chv t x) v) : v = chv t x := by
  generalize e : chv t x = w at s
  cases s with
  | same => rfl
  | used => rename_i k _ _ _ _ _ _ _; cases k <;> simp [chv, xcell, Kind.name] at e
  | room => cases e
theorem step_x {k u n bf nx b v} (s : Step (xcell k u n bf nx b) v) : ∃ u', u ≤ u' ∧ v = xcell k u' n bf nx b := by
  generalize e : xcell k u n bf nx b = w at s
  cases s with
  | same => exact ⟨u, Int.le_refl _, e.symm⟩
  | used h => obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := xcell_inj e; exact ⟨_, h, rfl⟩
  | room => cases e
theorem step_room {ds v} (s : Step (.room ds) v) : ∃ es, v = .room (ds ++ es) := by
  generalize e : V.room ds = w at s
  cases s with
  | same => exact ⟨[], by rw [List.append_nil, e]⟩
  | used => cases e
  | room => cases e; exact ⟨_, rfl⟩
theorem Fits.grow {H H' : Heap} (g : Grow H H') {t u u' n bf b} (hu : u ≤ u') : Fits H t u n bf b → Fits H' t u' n bf b := by
  rintro (h | ⟨hb, r, ds, h1, h2, h3, h4⟩)
  · exact .inl h
  · obtain ⟨v, e, s⟩ := g.cells _ _ h2
    obtain ⟨es, rfl⟩ := step_room s
    exact .inr ⟨hb, r, _, h1, e, chars_app h3, Int.le_trans h4 hu⟩
/-- Who holds a list still holds the same one after any call. -/
theorem Chs.grow {H H' : Heap} (g : Grow H H') {cs v} (h : Chs H cs v) : Chs H' cs v := by
  induction h with
  | plain => exact .plain
  | last h t f =>
    obtain ⟨_, e, s⟩ := g.cells _ _ h; obtain ⟨u', hu, rfl⟩ := step_x s
    exact .last e t (f.grow g hu)
  | more h t f a r ih =>
    obtain ⟨_, e, s⟩ := g.cells _ _ h; obtain ⟨u', hu, rfl⟩ := step_x s
    refine .more e t (f.grow g hu) ?_ ih
    obtain ⟨_, _, rfl⟩ := r.is
    rcases a with ⟨c, e1, h1⟩ | ⟨c, _, _, _, _, _, e1, h1⟩
    · obtain ⟨_, e2, s2⟩ := g.cells _ _ h1; rw [step_chv s2] at e2; exact .inl ⟨c, e1, e2⟩
    · obtain ⟨_, e2, s2⟩ := g.cells _ _ h1; obtain ⟨u2, _, rfl⟩ := step_x s2; exact .inr ⟨c, _, _, _, _, _, e1, e2⟩
theorem At.grow {H H' : Heap} (g : Grow H H') {nx t x} : At H nx (chv t x) → At H' nx (chv t x)
  | .inl ⟨c, e1, h1⟩ => by obtain ⟨_, e2, s2⟩ := g.cells _ _ h1; rw [step_chv s2] at e2; exact .inl ⟨c, e1, e2⟩
  | .inr ⟨c, _, _, _, _, _, e1, h1⟩ => by obtain ⟨_, e2, s2⟩ := g.cells _ _ h1; obtain ⟨u2, _, rfl⟩ := step_x s2; exact .inr ⟨c, _, _, _, _, _, e1, e2⟩
theorem Chs.size_le {H : Heap} {cs t x} (l : Chs H cs (chv t x)) : size t ≤ size cs := by
  have w : ∀ b t, size (way b t) = size t := fun b t => by cases b <;> simp [way, size, List.sum_reverse]
  generalize e : chv t x = v at l
  cases l with
  | plain => cases e; exact Nat.le_refl _
  | last => cases e; rw [w]; exact Nat.le_refl _
  | more => cases e; rw [size_append, w]; omega
end Leanto.Backend.Go.Rt
