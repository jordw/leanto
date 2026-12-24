/-!
# The Go runtime's list of characters is Lean's, though it writes where other lists look

`ConsChar` (chars.go) puts a character after the text of a list that is read backwards, in bytes that other lists may share. What
makes that right: a room's text only grows at its end, a list has a beginning of it, and who writes has first claimed the bytes
after all that is in use (`CompareAndSwap`). So no list's characters change (`Grows`, `cons_ok`).

`Heap` has the text in use of every room. A text is its characters here, and `size` how many bytes they are. Taken for granted:
`unsafe.String` of bytes that don't change is their string; `CompareAndSwap` is one step, that one of several wins; `EncodeRune`,
`DecodeRuneInString` and `DecodeLastRuneInString` write and read a character of valid UTF-8.
-/
namespace RuntimeGo.Chars

abbrev Text := List Char
/-- What is in use of each room, `used` bytes. -/
abbrev Heap := List Text
def size (s : Text) : Nat := (s.map Char.utf8Size).sum

/- source: Leanto/Backend/Go/rt/chars.go
type Chars struct {
	s string
	x *ext
}
-/
/-- `s`: a text of its own, or the first `n` characters of what a room has. -/
inductive Src where
  | own (s : Text)
  | room (r n : Nat)
/-- `x`: nil; or an `ext`, with `back` and `next`. -/
inductive C where
  | plain (s : Text)
  | ext (s : Src) (back : Bool) (next : Option C)

def Src.text (H : Heap) : Src → Text | .own s => s | .room r n => ((H[r]?).getD []).take n
/-- The characters of a list, in order. -/
def C.val (H : Heap) : C → List Char
  | .plain s => s
  | .ext s back next => (if back then (s.text H).reverse else s.text H) ++ (match next with | some l => l.val H | none => [])
def Src.Ok (H : Heap) : Src → Prop | .own s => s ≠ [] | .room r n => 0 < n ∧ ∃ t, H[r]? = some t ∧ n ≤ t.length
/-- Only the zero value is empty; what is in a room is read backwards. -/
def C.Ok (H : Heap) : C → Prop
  | .plain _ => True
  | .ext s back next => s.Ok H ∧ (back = false → ∃ t, s = .own t) ∧ (match next with | some l => l.Ok H ∧ l.val H ≠ [] | none => True)
theorem ok_plain {H s} : C.Ok H (.plain s) := by rw [C.Ok]; trivial
theorem val_ext {H s back next} : C.val H (.ext s back next) =
    (if back then (s.text H).reverse else s.text H) ++ (match next with | some l => l.val H | none => []) := by
  cases next <;> rw [C.val]
theorem ok_ext {H s back next} : C.Ok H (.ext s back next) ↔
    s.Ok H ∧ (back = false → ∃ t, s = .own t) ∧ (match next with | some l => l.Ok H ∧ l.val H ≠ [] | none => True) := by
  cases next <;> rw [C.Ok]
theorem Src.text_ne {H : Heap} {s : Src} (h : s.Ok H) : s.text H ≠ [] := by
  cases s with
  | own s => exact h
  | room r n =>
    obtain ⟨h0, t, ht, hn⟩ := h
    simp only [Src.text, ht, Option.getD_some]
    intro e; have := congrArg List.length e; rw [List.length_take, List.length_nil] at this; omega

/-! ## Rooms grow -/

/-- `H'` has all that `H` has: more rooms, and more at the ends of the rooms. -/
def Grows (H H' : Heap) : Prop := ∀ (r : Nat) (t : Text), H[r]? = some t → ∃ more, H'[r]? = some (t ++ more)
theorem Grows.refl (H) : Grows H H := fun _ t h => ⟨[], by simpa using h⟩
theorem Grows.trans {H H' H''} (h : Grows H H') (h' : Grows H' H'') : Grows H H'' := fun r t e =>
  let ⟨a, e⟩ := h r t e; let ⟨b, e⟩ := h' r _ e; ⟨a ++ b, by rw [e, List.append_assoc]⟩
theorem Grows.src {H H'} (h : Grows H H') {s : Src} (ok : s.Ok H) : s.Ok H' ∧ s.text H' = s.text H := by
  cases s with
  | own s => exact ⟨ok, rfl⟩
  | room r n =>
    obtain ⟨h0, t, ht, hn⟩ := ok
    obtain ⟨more, e⟩ := h r t ht
    refine ⟨⟨h0, _, e, by simp; omega⟩, ?_⟩
    simp only [Src.text, ht, e, Option.getD_some]; exact List.take_append_of_le_length hn
/-- So a list that was there is what it was. -/
theorem Grows.list {H H'} (h : Grows H H') : ∀ {l : C}, l.Ok H → l.Ok H' ∧ l.val H' = l.val H
  | .plain _, _ => ⟨ok_plain, by simp only [C.val]⟩
  | .ext s back none, ok => by
    obtain ⟨a, b, _⟩ := ok_ext.1 ok
    exact ⟨ok_ext.2 ⟨(h.src a).1, b, trivial⟩, by simp only [C.val, (h.src a).2]⟩
  | .ext s back (some l), ok => by
    obtain ⟨a, b, c, d⟩ := ok_ext.1 ok
    obtain ⟨e, f⟩ := h.list c
    exact ⟨ok_ext.2 ⟨(h.src a).1, b, e, by rw [f]; exact d⟩, by simp only [C.val, (h.src a).2, f]⟩

/-! ## What the functions do -/

theorem size_pos (c : Char) : 0 < c.utf8Size := Char.utf8Size_pos c
theorem size_append (a b : Text) : size (a ++ b) = size a + size b := by simp [size]
/-- A beginning that has as many bytes as the whole is the whole. -/
theorem whole {t : Text} {n : Nat} (h : size (t.take n) = size t) : t.take n = t := by
  have e := List.take_append_drop n t
  have : size (t.drop n) = 0 := by have := congrArg size e; rw [size_append] at this; omega
  cases hd : t.drop n with
  | nil => rw [hd] at e; simpa using e
  | cons c r => rw [hd] at this; simp [size] at this; have := size_pos c; omega

/- source: Leanto/Backend/Go/rt/chars.go
// IsEmpty reports whether l has no elements.
func (l Chars) IsEmpty() bool { return l.s == "" }
-/
def C.text (H : Heap) : C → Text | .plain s => s | .ext s _ _ => s.text H
def isEmpty (H : Heap) (l : C) : Bool := (l.text H).isEmpty
theorem isEmpty_ok {H l} (h : C.Ok H l) : isEmpty H l = (l.val H).isEmpty := by
  cases l with
  | plain s => simp only [isEmpty, C.text, C.val]
  | ext s back next =>
    have := Src.text_ne (ok_ext.1 h).1
    cases e : s.text H with
    | nil => exact (this e).elim
    | cons c r => cases back <;> simp [isEmpty, C.text, val_ext, e]

/- source: Leanto/Backend/Go/rt/chars.go
func (l Chars) head() rune {
	if l.x != nil && l.x.back {
		if c := l.s[len(l.s)-1]; c < utf8.RuneSelf {
			return rune(c)
		}
		c, _ := utf8.DecodeLastRuneInString(l.s)
		return c
	}
	c, _ := utf8.DecodeRuneInString(l.s)
	return c
}
-/
/-- `none`: the panic of an index out of range. -/
def head (H : Heap) : C → Option Char
  | .plain s => s.head?
  | .ext s true _ => (s.text H).getLast?
  | .ext s false _ => (s.text H).head?
/- source: Leanto/Backend/Go/rt/chars.go
func (l Chars) tail() Chars {
	if l.x != nil && l.x.back {
		n := 1
		if l.s[len(l.s)-1] >= utf8.RuneSelf {
			_, n = utf8.DecodeLastRuneInString(l.s)
		}
		l.s = l.s[:len(l.s)-n]
	} else {
		_, n := utf8.DecodeRuneInString(l.s)
		l.s = l.s[n:]
	}
	if l.s != "" {
		return l
	}
	if l.x == nil || l.x.next == nil {
		return Chars{}
	}
	return *l.x.next
}
-/
def Src.init : Src → Src | .own s => .own s.dropLast | .room r n => .room r (n - 1)
def tail (H : Heap) : C → C
  | .plain s => .plain (s.drop 1)
  | .ext s back next =>
    let s' : Src := if back then s.init else .own ((s.text H).drop 1)
    if s'.text H ≠ [] then .ext s' back next else match next with | some l => l | none => .plain []
theorem init_text {H s} (h : Src.Ok H s) : s.init.text H = (s.text H).dropLast := by
  cases s with
  | own s => rfl
  | room r n =>
    obtain ⟨h0, t, ht, hn⟩ := h
    simp only [Src.init, Src.text, ht, Option.getD_some, List.dropLast_eq_take, List.take_take, List.length_take]
    congr 1; omega
theorem uncons {H l c cs} (h : C.Ok H l) (hv : l.val H = c :: cs) : head H l = some c ∧ (tail H l).Ok H ∧ (tail H l).val H = cs := by
  cases l with
  | plain s => simp only [C.val] at hv; subst hv; exact ⟨rfl, ok_plain, by simp [tail, C.val]⟩
  | ext s back next =>
    rw [val_ext] at hv
    obtain ⟨hs, hb, hn⟩ := ok_ext.1 h
    clear h
    have hne := Src.text_ne hs
    -- what is left when the text is over
    have over : ∀ (rest : List Char), (match (generalizing := false) next with | some l => l.val H | none => []) = rest →
        (match (generalizing := false) next with | some l => l | none => C.plain []).Ok H ∧ (match (generalizing := false) next with | some l => l | none => C.plain []).val H = rest := by
      clear hv; rintro _ rfl; cases next with
      | none => exact ⟨ok_plain, by simp only [C.val]⟩
      | some l => exact ⟨hn.1, rfl⟩
    cases back with
    | true =>
      obtain ⟨t, x, ht⟩ : ∃ t x, s.text H = t ++ [x] := ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
      simp only [ht, ite_true, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hv
      obtain ⟨rfl, rfl⟩ := List.cons.inj hv
      have hi : s.init.text H = t := by rw [init_text hs, ht]; simp
      refine ⟨by simp [head, ht], ?_⟩
      simp only [tail, ite_true, hi]
      split
      · rename_i h
        refine ⟨ok_ext.2 ⟨?_, nofun, hn⟩, by simp [val_ext, hi]⟩
        cases s with
        | own s => exact fun e => h (by rw [← hi]; exact e)
        | room r n =>
          obtain ⟨h0, u, hu, hl⟩ := hs
          refine ⟨?_, u, hu, by omega⟩
          rcases Nat.eq_zero_or_pos (n - 1) with e | e
          · exact (h (by rw [← hi]; simp [Src.init, Src.text, e])).elim
          · exact e
      · rename_i h; have h : t = [] := by simpa using h
        subst h; exact over _ (by simp)
    | false =>
      obtain ⟨t, rfl⟩ := hb rfl
      cases t with
      | nil => exact (hne rfl).elim
      | cons x t =>
        simp only [Src.text, Bool.false_eq_true, ite_false, List.cons_append] at hv
        obtain ⟨rfl, rfl⟩ := List.cons.inj hv
        refine ⟨rfl, ?_⟩
        simp only [tail, Src.text, Bool.false_eq_true, ite_false, List.drop_succ_cons, List.drop_zero]
        split
        · rename_i h; exact ⟨ok_ext.2 ⟨h, fun _ => ⟨t, rfl⟩, hn⟩, by simp [val_ext, Src.text]⟩
        · rename_i h; have h : t = [] := by simpa using h
          subst h; exact over _ (by simp)

/-! ## `ConsChar` -/

/- source: Leanto/Backend/Go/rt/chars.go
func ConsChar(c rune, l Chars) Chars {
	if x := l.x; x != nil && x.back {
		// l ends where the bytes in use end, unless it is a tail or was grown already
		if at := len(l.s); at+utf8.UTFMax <= x.size && x.used.CompareAndSwap(int64(at), int64(at+utf8.RuneLen(c))) {
			b := unsafe.Slice((*byte)(x.buf), x.size)
			l.s = text(b[:at+utf8.EncodeRune(b[at:], c)])
			return l
		}
	}
	return consNew(c, l)
}
-/
/- source: Leanto/Backend/Go/rt/chars.go
	if l.s == "" && c < utf8.RuneSelf {
		return Chars{s: ascii[c : c+1]} // a list of one character needs no room
	}
	r := new(room)
	b := r.small[:]
	r.back = true
	at := 0
	switch {
	case l.x != nil && l.x.back && len(l.s) <= copied:
		if size := 4 * len(l.s); size > len(b) {
			b = make([]byte, size)
		}
		at = copy(b, l.s)
		r.next = l.x.next
	case l.x == nil && len(l.s) <= copied:
-/
/-- `short`: the text is short enough to be copied; a text of one byte's character is a new list's. -/
def consNew (short : Bool) (H : Heap) (c : Char) (l : C) : Heap × C :=
  let new (t : Text) (next : Option C) : Heap × C := (H ++ [t ++ [c]], .ext (.room H.length (t.length + 1)) true next)
  if l.text H = [] ∧ c.toNat < 128 then (H, .plain [c]) else
  match l, short with
  | .ext s true next, true => new (s.text H) next
  | .plain s, true => new s.reverse none
  | l, _ => new [] (if l.text H = [] then none else some l)
/-- `fits`: there is room for one more. `CompareAndSwap` wins only if what is in use is as many bytes as `l`'s text. -/
def cons (fits short : Bool) (H : Heap) (c : Char) (l : C) : Heap × C :=
  match l with
  | .ext (.room r n) true next =>
    let used := (H[r]?).getD []
    if fits ∧ size used = size (used.take n) then (H.set r (used.take n ++ [c]), .ext (.room r (n + 1)) true next) else consNew short H c l
  | l => consNew short H c l

theorem new_room (H : Heap) (t : Text) : Grows H (H ++ [t]) := fun r u h =>
  ⟨[], by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; simpa using h⟩
theorem consNew_ok (short) {H c l} (h : C.Ok H l) :
    Grows H (consNew short H c l).1 ∧ (consNew short H c l).2.Ok (consNew short H c l).1 ∧ (consNew short H c l).2.val (consNew short H c l).1 = c :: l.val H := by
  -- a new room that has `t`, then `c`, and `next` after it
  have new : ∀ (t : Text) (next : Option C), (match next with | some l => C.Ok H l ∧ l.val H ≠ [] | none => True) →
      t.reverse ++ (match next with | some l => l.val H | none => []) = l.val H →
      Grows H (H ++ [t ++ [c]]) ∧ (C.ext (.room H.length (t.length + 1)) true next).Ok (H ++ [t ++ [c]]) ∧
        (C.ext (.room H.length (t.length + 1)) true next).val (H ++ [t ++ [c]]) = c :: l.val H := by
    intro t next hn hv
    have g := new_room H (t ++ [c])
    have e : (Src.room H.length (t.length + 1)).text (H ++ [t ++ [c]]) = t ++ [c] := by
      simp [Src.text, List.take_of_length_le]
    refine ⟨g, ok_ext.2 ⟨⟨by omega, t ++ [c], by simp, by simp⟩, nofun, ?_⟩, ?_⟩
    · cases next with
      | none => trivial
      | some l' => obtain ⟨a, b⟩ := g.list hn.1; exact ⟨a, by rw [b]; exact hn.2⟩
    · rw [← hv]
      cases next with
      | none => simp only [C.val, e]; simp
      | some l' => simp only [C.val, e, (g.list hn.1).2]; simp
  have empty : l.text H = [] → l.val H = [] := fun e => by
    have := isEmpty_ok h; rw [isEmpty, e] at this; simpa using this.symm
  unfold consNew
  split
  · rename_i e; exact ⟨.refl _, ok_plain, by rw [empty e.1]; simp only [C.val]⟩
  · split
    · obtain ⟨a, b, d⟩ := ok_ext.1 h
      exact new _ _ d (by simp [val_ext])
    · exact new _ _ trivial (by simp [C.val])
    · split
      · rename_i e; exact new [] none trivial (by rw [empty e]; rfl)
      · rename_i e
        refine new [] (some l) ⟨h, fun e' => ?_⟩ (by simp)
        have := isEmpty_ok h; rw [isEmpty, e'] at this; exact e (by simpa using this)
/-- Whatever `CompareAndSwap` answers, the list is `c`, then `l`; and every list that there was is what it was (`Grows.list`). -/
theorem cons_ok (fits short) {H c l} (h : C.Ok H l) :
    Grows H (cons fits short H c l).1 ∧ (cons fits short H c l).2.Ok (cons fits short H c l).1 ∧
      (cons fits short H c l).2.val (cons fits short H c l).1 = c :: l.val H := by
  unfold cons; split
  · rename_i r n next
    obtain ⟨⟨h0, t, ht, hn⟩, _, hx⟩ := ok_ext.1 h
    simp only [ht, Option.getD_some]
    split
    · rename_i hw
      have e := whole hw.2.symm
      have hl : t.length = n := by have := congrArg List.length e; simp at this; omega
      rw [e]
      have hr : r < H.length := (List.getElem?_eq_some_iff.1 ht).1
      have g : Grows H (H.set r (t ++ [c])) := by
        intro q u hu
        by_cases hq : r = q
        · subst hq; rw [ht] at hu; cases hu; exact ⟨[c], by simp [hr]⟩
        · exact ⟨[], by rw [List.getElem?_set_ne hq]; simpa using hu⟩
      have ex : (Src.room r (n + 1)).text (H.set r (t ++ [c])) = t ++ [c] := by
        simp [Src.text, hr, List.take_of_length_le, hl]
      have el : (Src.room r n).text H = t := by simp only [Src.text, ht, Option.getD_some, e]
      refine ⟨g, ok_ext.2 ⟨⟨by omega, t ++ [c], by simp [hr], by simp; omega⟩, nofun, ?_⟩, ?_⟩
      · cases next with
        | none => trivial
        | some l' => obtain ⟨a, b⟩ := g.list hx.1; exact ⟨a, by rw [b]; exact hx.2⟩
      · cases next with
        | none => simp only [C.val, ex, el]; simp
        | some l' => simp only [C.val, ex, el, (g.list hx.1).2]; simp
    · exact consNew_ok short h
  · exact consNew_ok short h

/-! ## Reversing, and strings -/

/- source: Leanto/Backend/Go/rt/chars.go
	b := make([]byte, 0, l.bytes())
	for k := &l; k != nil; {
		if k.x == nil || !k.x.back {
			b = append(b, k.s...)
		} else {
-/
/-- The bytes that the loop of `StrOfChars` adds, from `l` on. -/
def bytesOf (H : Heap) : C → Text
  | .plain s => s
  | .ext s false next => s.text H ++ (match next with | some l => bytesOf H l | none => [])
  | .ext s true next => (s.text H).reverse ++ (match next with | some l => bytesOf H l | none => [])
/- source: Leanto/Backend/Go/rt/chars.go
func StrOfChars(l Chars) string {
	if l.x == nil || l.x.next == nil && !l.x.back {
		return l.s
	}
-/
def strOf (H : Heap) (l : C) : Text :=
  match l with
  | .plain s => s
  | .ext s false none => s.text H
  | l => bytesOf H l
theorem bytesOf_ok (H) : ∀ l : C, bytesOf H l = l.val H
  | .plain _ => by simp only [bytesOf, C.val]
  | .ext _ false none | .ext _ true none => by simp [bytesOf, C.val]
  | .ext _ false (some l) | .ext _ true (some l) => by simp [bytesOf, C.val, bytesOf_ok H l]
theorem strOf_ok (H l) : strOf H l = C.val H l := by
  unfold strOf; split
  · simp only [C.val]
  · simp [C.val]
  · exact bytesOf_ok H _

/- source: Leanto/Backend/Go/rt/chars.go
func ReverseChars(l Chars) Chars {
	if l.s == "" {
		return l
	}
	if l.x == nil {
		return Chars{s: l.s, x: noRoom}
	}
	if l.x.next != nil {
		return Chars{s: StrOfChars(l), x: noRoom}
	}
	if l.x.back {
		return Chars{s: l.s}
	}
	return Chars{s: l.s, x: noRoom}
}
-/
def reverse (H : Heap) (l : C) : C :=
  if l.text H = [] then l else
  match l with
  | .plain s => .ext (.own s) true none
  | .ext _ _ (some _) => .ext (.own (strOf H l)) true none
  | .ext s true none => .plain (s.text H)
  | .ext s false none => .ext (.own (s.text H)) true none
/- source: Leanto/Backend/Go/rt/chars.go
func ReverseCharsOnto(l, rest Chars) Chars {
	if l.s == "" {
		return rest
	}
	l = ReverseChars(l)
	if rest.s != "" {
		t := &tied{rest: rest}
		t.back, t.next = l.x != nil, &t.rest
		t.used.Store(-1)
		l.x = &t.ext
	}
	return l
}
-/
def reverseOnto (H : Heap) (l rest : C) : C :=
  if l.text H = [] then rest else
  let l := reverse H l
  if rest.text H = [] then l else
  .ext (.own (l.text H)) (match l with | .plain _ => false | _ => true) (some rest)

theorem val_nil {H l} (h : C.Ok H l) : l.text H = [] ↔ l.val H = [] := by
  have := isEmpty_ok h; rw [isEmpty, Bool.eq_iff_iff] at this; simpa using this
/-- What `reverse` gives is one text, read one way or the other. -/
theorem reverse_form {H l} (h : C.Ok H l) (ne : l.val H ≠ []) :
    reverse H l = .plain (l.val H).reverse ∨ reverse H l = .ext (.own (l.val H)) true none := by
  have ht : l.text H ≠ [] := fun e => ne ((val_nil h).1 e)
  unfold reverse; rw [ite_eq_right ht]
  split
  · exact .inr (by simp only [C.val])
  · exact .inr (by rw [strOf_ok])
  · exact .inl (by simp [C.val])
  · exact .inr (by simp [C.val])
theorem reverse_ok {H l} (h : C.Ok H l) : (reverse H l).Ok H ∧ (reverse H l).val H = (l.val H).reverse := by
  by_cases ne : l.val H = []
  · have : reverse H l = l := by unfold reverse; rw [ite_eq_left ((val_nil h).2 ne)]
    rw [this, ne]; exact ⟨h, rfl⟩
  · rcases reverse_form h ne with e | e <;> rw [e]
    · exact ⟨ok_plain, by simp only [C.val]⟩
    · exact ⟨ok_ext.2 ⟨ne, nofun, trivial⟩, by simp [C.val, Src.text]⟩
theorem reverseOnto_ok {H l rest} (h : C.Ok H l) (hr : C.Ok H rest) :
    (reverseOnto H l rest).Ok H ∧ (reverseOnto H l rest).val H = (l.val H).reverse ++ rest.val H := by
  unfold reverseOnto
  by_cases ne : l.val H = []
  · rw [ite_eq_left ((val_nil h).2 ne), ne]; exact ⟨hr, rfl⟩
  · rw [ite_eq_right fun e => ne ((val_nil h).1 e)]
    by_cases nr : rest.val H = []
    · rw [ite_eq_left ((val_nil hr).2 nr), nr, List.append_nil]; exact reverse_ok h
    · rw [ite_eq_right fun e => nr ((val_nil hr).1 e)]
      rcases reverse_form h ne with e | e <;> simp only [e]
      · exact ⟨ok_ext.2 ⟨by simpa [Src.Ok, C.text] using ne, fun _ => ⟨_, rfl⟩, hr, nr⟩, by simp [C.val, Src.text, C.text]⟩
      · exact ⟨ok_ext.2 ⟨by simpa [Src.Ok, C.text, Src.text] using ne, nofun, hr, nr⟩, by simp [C.val, Src.text, C.text]⟩

/- source: Leanto/Backend/Go/rt/chars.go
func CharsOf(cs ...rune) Chars { return Chars{s: string(cs)} }

// StrChars is the characters of s.
func StrChars(s string) Chars { return Chars{s: s} }
-/
theorem of_ok (H : Heap) (s : Text) : (C.plain s).Ok H ∧ (C.plain s).val H = s := ⟨ok_plain, by simp only [C.val]⟩

end RuntimeGo.Chars
