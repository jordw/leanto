import Leanto.Backend.Go.GoRtChars
/-!
# Putting a character in front of a list

`ConsChar` of chars.go writes the character after the text, where that is the last of what is in use, and `consNew` makes a text with
room for more. Either way `Grow` says that no list that there was has changed.
-/
namespace Leanto.Backend.Go.Rt
open RuntimeGo HostGo
open Check.Read (X)
attribute [local congr] c_bind c_map

theorem at_consChar : rt.find? (·.name == "ConsChar") = some (go_rt_function "ConsChar") := by rfl
theorem at_consNew : rt.find? (·.name == "consNew") = some (go_rt_function "consNew") := by rfl
theorem no_cons : rt.find? (·.name == "utf8.EncodeRune") = none ∧ rt.find? (·.name == "utf8.RuneLen") = none ∧ rt.find? (·.name == "unsafe.Slice") = none ∧ rt.find? (·.name == "unsafe.SliceData") = none ∧ rt.find? (·.name == "unsafe.Pointer") = none
    ∧ rt.find? (·.name == "new room") = none ∧ rt.find? (·.name == "new Chars") = none ∧ rt.find? (·.name == "min") = none := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
def ascii : List Char := (List.range 128).map Char.ofNat
set_option maxRecDepth 100000 in
theorem const_ascii : ∃ s : String, rtConsts.lookup "ascii" = some (.str s) ∧ s.toList = ascii := ⟨_, rfl, by decide⟩
attribute [local irreducible] rt rtConsts words
set_option maxRecDepth 4000
variable {h : Nat → List V → Option V} {more : Nat → Nat} {alone : Bool} {H : Heap}

theorem size_le {c : Char} : c.utf8Size ≤ 4 := Char.utf8Size_le_four c
theorem write_one {H : Heap} {r m : Nat} {ds} {c : Char} (h : H[r]? = some (.room ds)) (hb : Below ds m) : write H r m [c] = some (H.set r (.room (ds ++ [(m, c)]))) :=
  write_is h fun d hd => .inl (hb d hd)
theorem below_snoc {ds : List (Nat × Char)} {m : Nat} {c : Char} (h : Below ds m) : Below (ds ++ [(m, c)]) (m + c.utf8Size) := fun d hd => by
  rcases List.mem_append.1 hd with hd | hd
  · have := h d hd; omega
  · simp at hd; subst hd; exact Nat.le_refl _

/-! ## In bytes that there are -/

/-- What memory is after a character was written there. -/
def grown (H : Heap) (a r : Nat) (k : Kind) (m n : Nat) (nx : V) (ds : List (Nat × Char)) (c : Char) : Heap :=
  (H.set a (xcell k ((m + c.utf8Size : Nat) : Int) n (.bs r 0 n n) nx true)).set r (.room (ds ++ [(m, c)]))
theorem grown_grow {a r : Nat} {k : Kind} {m n : Nat} {nx : V} {ds : List (Nat × Char)} {c : Char} (n0 : n ≠ 0) (hn : n < 9223372036854775808) (e : H[a]? = some (xcell k (m : Int) n (.bs r 0 n n) nx true)) (er : H[r]? = some (.room ds)) (hb : Below ds m) :
    Grow H (grown H a r k m n nx ds c) := by
  have ar : a ≠ r := by rintro rfl; rw [e] at er; cases k <;> cases er
  have ga : (grown H a r k m n nx ds c)[a]? = some (xcell k ((m + c.utf8Size : Nat) : Int) n (.bs r 0 n n) nx true) := kept (at_set e) ar.symm
  have gr : (grown H a r k m n nx ds c)[r]? = some (.room (ds ++ [(m, c)])) := at_set (kept er ar)
  have go : ∀ i, i ≠ a → i ≠ r → (grown H a r k m n nx ds c)[i]? = H[i]? := fun i h1 h2 => by unfold grown; rw [List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]
  refine ⟨fun i v hv => ?_, fun w => ⟨?_, fun i v hv cv => ?_, fun i i' k1 k2 u1 u2 n1 n2 r1 m1 m2 nx1 nx2 b1 b2 h1 h2 x y => ?_⟩⟩
  · by_cases ia : i = a
    · subst ia; rw [e] at hv; cases hv; exact ⟨_, ga, .used (by omega)⟩
    · by_cases ir : i = r
      · subst ir; rw [er] at hv; cases hv; exact ⟨_, gr, .room⟩
      · exact ⟨v, by rw [go i ia ir]; exact hv, .same⟩
  · rw [go 0 (fun z => ?_) (fun z => ?_)]
    · exact w.none
    · subst z; have := w.none; rw [e] at this; exact n0 (xcell_inj (Option.some.inj this)).2.2.1
    · subst z; have := w.none; rw [er] at this; cases this
  · by_cases ia : i = a
    · subst ia; rw [ga] at hv; cases hv; exact ⟨k, _, n, r, _, nx, true, rfl, gr, below_snoc hb, hn⟩
    · by_cases ir : i = r
      · subst ir; rw [gr] at hv; cases hv; cases cv
      · rw [go i ia ir] at hv
        obtain ⟨k1, u1, n1, r1, ds1, nx1, b1, e1, e2, e3⟩ := w.own i v hv cv
        have r1a : r1 ≠ a := by rintro rfl; rw [e] at e2; cases k <;> cases e2
        have r1r : r1 ≠ r := by
          rintro rfl; subst e1
          have n1' : n1 ≠ 0 := fun z => by rw [calm_x.2 z] at cv; cases cv
          exact ia (w.one i a _ _ _ _ _ _ _ _ _ _ _ _ _ n1' n0 hv e)
        exact ⟨k1, u1, n1, r1, ds1, nx1, b1, e1, by rw [go r1 r1a r1r]; exact e2, e3⟩
  · -- the same cells are what they were, but for `used`
    have back : ∀ {i : Nat} {k1 : Kind} {u1 : Int} {n1 r1 m1 : Nat} {nx1 : V} {b1 : Bool}, n1 ≠ 0 → (grown H a r k m n nx ds c)[i]? = some (xcell k1 u1 n1 (.bs r1 0 m1 m1) nx1 b1) → ∃ u, H[i]? = some (xcell k1 u n1 (.bs r1 0 m1 m1) nx1 b1) := by
      intro i k1 u1 n1 r1 m1 nx1 b1 hn hi
      by_cases ia : i = a
      · subst ia; rw [ga] at hi; obtain ⟨rfl, _, rfl, hh, rfl, rfl⟩ := xcell_inj (Option.some.inj hi); cases hh; exact ⟨_, e⟩
      · by_cases ir : i = r
        · subst ir; rw [gr] at hi; cases k1 <;> cases hi
        · rw [go i ia ir] at hi; exact ⟨_, hi⟩
    obtain ⟨_, x⟩ := back h1 x; obtain ⟨_, y⟩ := back h2 y
    exact w.one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 x y
/-- `ConsChar`, where the text is the last of what is in use, and nothing came between. -/
theorem consChar_fast {c : Char} {t : List Char} {a r n k nx ds} (n0 : size t + 4 ≤ n) (hn : n < 9223372036854775808) (e : H[a]? = some (xcell k (size t : Int) n (.bs r 0 n n) nx true)) (er : H[r]? = some (.room ds)) (hb : Below ds (size t))
    (hc : chars ds 0 (size t) = some t) : ∀ j, 200 ≤ j → call j ⟨rt, rtConsts, h, more, true⟩ H "ConsChar" [.i "rune" c.toNat, .o "Chars" [("s", .s t), ("x", .p a)]] =
      some ([.o "Chars" [("s", .s (t ++ [c])), ("x", .p a)]], grown H a r k (size t) n nx ds c) := by
  intro j hj
  obtain ⟨j, rfl⟩ := up hj
  have ar : a ≠ r := by rintro rfl; rw [e] at er; cases k <;> cases er
  have p := Char.utf8Size_pos c
  have q := size_le (c := c)
  obtain ⟨f1, f2, _, f4⟩ := x_fields e
  have w1 : wrap "int" ((size t : Int) + 4) = (size t : Int) + 4 := wrap_int (by omega) (by omega)
  have w2 : wrap "int" ((size t : Int) + c.utf8Size) = (size t : Int) + c.utf8Size := wrap_int (by omega) (by omega)
  have w3 : wrap "int64" (size t : Int) = size t := wrap_64 (by omega) (by omega)
  have w4 : wrap "int64" ((size t : Int) + c.utf8Size) = (size t : Int) + c.utf8Size := wrap_64 (by omega) (by omega)
  have l1 : (size t : Int) + 4 ≤ n := by omega
  have cr := chr_rune (c := c)
  -- after `used` has changed
  have cas : ∀ T fs, H[a]? = some (.o T fs) → List.lookup "used" fs = some (.i "int64" (size t)) ∧ (setField "used" (.i "int64" ((size t : Int) + c.utf8Size)) fs).map (fun fs => H.set a (.o T fs)) = some (H.set a (xcell k ((size t + c.utf8Size : Nat) : Int) n (.bs r 0 n n) nx true)) := fun T fs h => by
    rw [e] at h; cases k <;> cases h <;> exact ⟨rfl, rfl⟩
  obtain ⟨T, fs, eT⟩ : ∃ T fs, H[a]? = some (.o T fs) := by cases k <;> exact ⟨_, _, e⟩
  obtain ⟨lk, st⟩ := cas T fs eT
  obtain ⟨fs', st1, st2⟩ := Option.map_eq_some_iff.1 st
  obtain ⟨g1, g2, _, g4⟩ := x_fields (at_set (w := xcell k ((size t + c.utf8Size : Nat) : Int) n (.bs r 0 n n) nx true) e)
  rw [← st2] at g1 g2 g4
  have wr := write_one (H := H.set a (.o T fs')) (r := r) (c := c) (by rw [st2]; exact kept er ar) hb
  have G : (H.set a (.o T fs')).set r (.room (ds ++ [(size t, c)])) = grown H a r k (size t) n nx ds c := by rw [st2]; rfl
  rw [G] at wr
  have gr : (grown H a r k (size t) n nx ds c)[r]? = some (.room (ds ++ [(size t, c)])) := at_set (kept er ar)
  have tx := chars_snoc hb.none hc (c := c)
  have en : ∀ M : Mod, memory M (H.set a (.o T fs')) "utf8.EncodeRune" [.bs r (size t) (n - size t) (n - size t), .i "rune" c.toNat] = some ([.i "int" c.utf8Size], grown H a r k (size t) n nx ds c) := fun M => by
    simp [memory, cr, show c.utf8Size ≤ n - size t by omega, wr, int]
  have rl : ∀ (M : Mod) H, builtin M H "utf8.RuneLen" [.i "rune" c.toNat] = some ([.i "int" c.utf8Size], H) := fun M H => by simp [builtin, cr, int]
  have ln : ∀ (M : Mod) H, builtin M H "len" [.s t] = some ([.i "int" (size t)], H) := fun M H => by simp [builtin, int]
  have us : ∀ (M : Mod) H, memory M H "unsafe.Slice" [.bs r 0 n n, .i "int" n] = some ([.bs r 0 n n], H) := fun M H => by simp [memory, nat?]
  have s1 : slice (.bs r 0 n n) (size t) n = some (.bs r (size t) (n - size t) (n - size t)) := by simp [slice]; omega
  have s2 : slice (.bs r 0 n n) 0 (size t + c.utf8Size) = some (.bs r 0 (size t + c.utf8Size) n) := by simp [slice]; omega
  have nt : nat? (.i "int" ((size t : Int) + c.utf8Size)) = some (size t + c.utf8Size) := by simp [nat?]; omega
  have bt : ∀ M : Mod, builtin M (grown H a r k (size t) n nx ds c) "text" [.bs r 0 (size t + c.utf8Size) n] = some ([.s (t ++ [c])], grown H a r k (size t) n nx ds c) := fun M => by simp [builtin, gr, tx]
  have cv : convert "*byte" (.bs r 0 n n) = some (.bs r 0 n n) := by simp [convert]
  have cv1 : ∀ x, convert "int64" (.i "int" x) = some (.i "int64" (wrap "int64" x)) := fun _ => rfl
  rw [call_is at_consChar rfl]
  steps [ev_used, no_list, no_text, no_mem, no_cons, not_const, field_o, length, isAt, f1, f2, f4, w1, w2, w3, w4, l1, eT, lk, st1, g1, g2, g4, en, rl, ln, us, s1, s2, nt, bt, cv, cv1, show nat? (.i "int" (size t : Int)) = some (size t) by simp [nat?], show nat? (.lit 0) = some 0 by rfl]
/-- … and where it isn't, or something did. -/
theorem consChar_slow {c : Char} {t : List Char} {x w : V} {H' : Heap} {K : Nat} (hz : size t < 1152921504606846976) (new : ∀ j, K ≤ j → call j ⟨rt, rtConsts, h, more, alone⟩ H "consNew" [.i "rune" c.toNat, .o "Chars" [("s", .s t), ("x", x)]] = some ([w], H'))
    (hx : x = .nil ∨ ∃ a k u n bf nx b, x = .p a ∧ H[a]? = some (xcell k u n bf nx b) ∧ n < 9223372036854775808 ∧ (b = true → size t + 4 ≤ n → ¬ (u = size t ∧ alone = true))) (hw : ∃ t x, w = chv t x) :
    ∀ j, K + 200 ≤ j → call j ⟨rt, rtConsts, h, more, alone⟩ H "ConsChar" [.i "rune" c.toNat, .o "Chars" [("s", .s t), ("x", x)]] = some ([w], H') := by
  intro j hj
  obtain ⟨j, rfl⟩ := up (show 200 ≤ j by omega)
  have new := fun i => new (j + i) (by omega)
  obtain ⟨t2, x2, rfl⟩ := hw
  have p := Char.utf8Size_pos c
  have q := size_le (c := c)
  have w1 : wrap "int" ((size t : Int) + 4) = (size t : Int) + 4 := wrap_int (by omega) (by omega)
  have w2 : wrap "int" ((size t : Int) + c.utf8Size) = (size t : Int) + c.utf8Size := wrap_int (by omega) (by omega)
  have w3 : wrap "int64" (size t : Int) = size t := wrap_64 (by omega) (by omega)
  have cr := chr_rune (c := c)
  have cv1 : ∀ x, convert "int64" (.i "int" x) = some (.i "int64" (wrap "int64" x)) := fun _ => rfl
  rw [call_is at_consChar rfl]
  rcases hx with rfl | ⟨a, k, u, n, bf, nx, b, rfl, e, hn, no⟩
  · texts [at_consNew, new]
  · obtain ⟨f1, f2, _, f4⟩ := x_fields e
    cases b
    · texts [f4, at_consNew, new]
    · by_cases l1 : (size t : Int) + 4 ≤ n
      · have no := no rfl (by omega)
        obtain ⟨T, fs, eT, lk⟩ : ∃ T fs, H[a]? = some (.o T fs) ∧ List.lookup "used" fs = some (.i "int64" u) := by cases k <;> exact ⟨_, _, e, rfl⟩
        texts [no_cons, f1, f4, l1, builtin, w1, w2, w3, cr, cv1, eT, lk, no, at_consNew, new]
      · texts [no_cons, f1, f4, l1, builtin, w1, at_consNew, new]

/-! ## In new bytes -/

/-- New cells of which one, `a`, has room for more, in the bytes of another new one. -/
theorem grow_new {T : Heap} {a R N m : Nat} {k : Kind} {nx : V} {ds : List (Nat × Char)} (n0 : N ≠ 0) (hN : N < 9223372036854775808) (hR : H.length ≤ R) (e : (H ++ T)[a]? = some (xcell k (m : Int) N (.bs R 0 N N) nx true)) (er : (H ++ T)[R]? = some (.room ds)) (hb : Below ds m)
    (old : ∀ (i : Nat) (v : V), (H ++ T)[i]? = some v → calm v = false → i = a ∨ H[i]? = some v) : Grow H (H ++ T) := by
  refine ⟨fun i v hv => ⟨v, at_app hv, .same⟩, fun w => ⟨at_app w.none, fun i v hv cv => ?_, fun i i' k1 k2 u1 u2 n1 n2 r1 m1 m2 nx1 nx2 b1 b2 h1 h2 x y => ?_⟩⟩
  · rcases old i v hv cv with rfl | h
    · rw [e] at hv; cases hv; exact ⟨k, m, N, R, ds, nx, true, rfl, er, hb, hN⟩
    · obtain ⟨k1, u1, n1, r1, ds1, nx1, b1, e1, e2, e3⟩ := w.own i v h cv
      exact ⟨k1, u1, n1, r1, ds1, nx1, b1, e1, at_app e2, e3⟩
  · -- an old one has old bytes
    have low : ∀ {i : Nat} {k1 : Kind} {u1 : Int} {n1 r1 m1 : Nat} {nx1 : V} {b1 : Bool}, n1 ≠ 0 → H[i]? = some (xcell k1 u1 n1 (.bs r1 0 m1 m1) nx1 b1) → r1 < H.length := by
      intro i k1 u1 n1 r1 m1 nx1 b1 hn hi
      obtain ⟨_, _, _, r2, ds2, _, _, e1, e2, _⟩ := w.own i _ hi (nc hn)
      obtain ⟨_, _, _, hh, _, _⟩ := xcell_inj e1; cases hh
      exact (List.getElem?_eq_some_iff.1 e2).1
    have new : ∀ {i : Nat} {k1 : Kind} {u1 : Int} {n1 r1 m1 : Nat} {nx1 : V} {b1 : Bool}, i = a → (H ++ T)[i]? = some (xcell k1 u1 n1 (.bs r1 0 m1 m1) nx1 b1) → r1 = R := by
      intro i k1 u1 n1 r1 m1 nx1 b1 hi h
      subst hi; rw [e] at h; obtain ⟨_, _, _, hh, _, _⟩ := xcell_inj (Option.some.inj h); cases hh; rfl
    rcases old i _ x (nc h1) with ia | hx <;> rcases old i' _ y (nc h2) with ia' | hy
    · rw [ia, ia']
    · have := new ia x; have := low h2 hy; omega
    · have := new ia' y; have := low h1 hx; omega
    · exact w.one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hx hy

/-- `consNew` up to where the character is written, and from there. -/
def headOf : List G := (go_rt_function "consNew").body.take 6
def tailOf : List G := (go_rt_function "consNew").body.drop 6
theorem write_last {G : Heap} {a R N m : Nat} {ds : List (Nat × Char)} {T : List Char} {c : Char} {sm nx l bf0 : V} {u0 : Int} {n0 : Nat} (ea : G[a]? = some (xcell (.room sm) u0 n0 bf0 nx true)) (er : G[R]? = some (.room ds)) (hc : chars ds 0 m = some T)
    (hb : Below ds m) (hm : m + 4 ≤ N) (hN : N < 9223372036854775808) : ∀ j, 150 ≤ j →
    stmts j ⟨rt, rtConsts, h, more, alone⟩ G [("at", .i "int" m), ("b", .bs R 0 N N), ("r", .p a), ("c", .i "rune" c.toNat), ("l", l)] tailOf =
      some (.ret [.o "Chars" [("s", .s (T ++ [c])), ("x", .p a)]] ((G.set R (.room (ds ++ [(m, c)]))).set a (xcell (.room sm) ((m + c.utf8Size : Nat) : Int) N (.bs R 0 N N) nx true))) := by
  intro j hj
  obtain ⟨j, rfl⟩ := up hj
  have ar : R ≠ a := by rintro rfl; rw [ea] at er; cases er
  have p := Char.utf8Size_pos c
  have q := size_le (c := c)
  have cr := chr_rune (c := c)
  have w2 : wrap "int" ((m : Int) + c.utf8Size) = (m : Int) + c.utf8Size := wrap_int (by omega) (by omega)
  have w4 : wrap "int64" ((m : Int) + c.utf8Size) = (m : Int) + c.utf8Size := wrap_64 (by omega) (by omega)
  have wr := write_one (r := R) (c := c) er hb
  have ga : (G.set R (.room (ds ++ [(m, c)])))[a]? = some (xcell (.room sm) u0 n0 bf0 nx true) := kept ea ar
  have gr : (G.set R (.room (ds ++ [(m, c)])))[R]? = some (.room (ds ++ [(m, c)])) := at_set er
  generalize G.set R (.room (ds ++ [(m, c)])) = G1 at *
  have gs : ∀ w, (G1.set a w)[a]? = some w := fun w => at_set ga
  have gt : ∀ w, (G1.set a w)[R]? = some (.room (ds ++ [(m, c)])) := fun w => kept gr ar.symm
  have tx := chars_snoc hb.none hc (c := c)
  have en : ∀ M : Mod, memory M G "utf8.EncodeRune" [.bs R m (N - m) (N - m), .i "rune" c.toNat] = some ([.i "int" c.utf8Size], G1) := fun M => by
    simp [memory, cr, show c.utf8Size ≤ N - m by omega, wr, int]
  have ln : ∀ (M : Mod) H, builtin M H "len" [.bs R 0 N N] = some ([.i "int" N], H) := fun M H => by simp [builtin, int]
  have sd : ∀ (M : Mod) H, builtin M H "unsafe.SliceData" [.bs R 0 N N] = some ([.bs R 0 N N], H) := fun M H => by simp [builtin]
  have pt : ∀ (M : Mod) H, memory M H "unsafe.Pointer" [.bs R 0 N N] = some ([.bs R 0 N N], H) := fun M H => by simp [memory, convert]
  have s1 : slice (.bs R 0 N N) m N = some (.bs R m (N - m) (N - m)) := by simp [slice]; omega
  have s2 : slice (.bs R 0 N N) 0 (m + c.utf8Size) = some (.bs R 0 (m + c.utf8Size) N) := by simp [slice]; omega
  have nt : nat? (.i "int" ((m : Int) + c.utf8Size)) = some (m + c.utf8Size) := by simp [nat?]; omega
  have bt : ∀ (M : Mod) w, builtin M (G1.set a w) "text" [.bs R 0 (m + c.utf8Size) N] = some ([.s (T ++ [c])], G1.set a w) := fun M w => by simp [builtin, gt, tx]
  have cv1 : ∀ x, convert "int64" (.i "int" x) = some (.i "int64" (wrap "int64" x)) := fun _ => rfl
  have mk : ∀ {H : Heap} t, make "Chars" [("s", .s t), ("x", .p a)] H = some (.o "Chars" [("s", .s t), ("x", .p a)], H) := fun _ => rfl
  simp only [xcell, Kind.name, Kind.pre, List.cons_append, List.nil_append] at ga
  simp only [tailOf, List.drop]
  runs [ev_used, no_list, no_text, no_mem, no_cons, not_const, length, isAt, w2, w4, ga, gs, en, ln, sd, pt, s1, s2, nt, bt, cv1, mk, List.set_set, show nat? (.i "int" (m : Int)) = some m by simp [nat?], show nat? (.lit 0) = some 0 by rfl, xcell, Kind.name, Kind.pre]
/-- The loop that copies a short text from its end to its start: `s` is what is left, `d` is done. -/
def turnB : List G := match go_rt_function "consNew" with | ⟨_, _, _, [_, _, _, _, _, .ifS _ _ _ [.ifS _ _ [_, .forS _ _ _ b] _], _, _, _, _]⟩ => b | _ => []
theorem turn_loop {G : Heap} {R N : Nat} {t : List Char} {l1 l2 l3 : V} (hN : N < 9223372036854775808) (ht : size t ≤ N) (hR : R < G.length) : ∀ (s d : List Char) ds, t = d ++ s → chars ds (size s) (size t) = some d.reverse → (∀ e ∈ ds, size s ≤ e.1) → Below ds (size t) →
    ∃ ds', chars ds' 0 (size t) = some t.reverse ∧ Below ds' (size t) ∧ ∀ j, s.length + 80 ≤ j →
    loop j ⟨rt, rtConsts, h, more, alone⟩ (G.set R (.room ds)) [("s", .s s), ("at", .i "int" (size d)), ("b", .bs R 0 N N), ("r", l1), ("c", l2), ("l", .o "Chars" [("s", .s t), ("x", l3)])] (.bin "!=" (.id "s") (.str "")) [] turnB =
      some (.next [("s", .s []), ("at", .i "int" (size t)), ("b", .bs R 0 N N), ("r", l1), ("c", l2), ("l", .o "Chars" [("s", .s t), ("x", l3)])] (G.set R (.room ds')))
  | [], d, ds, e, hc, hk, hb => by
    rw [List.append_nil] at e; subst e
    refine ⟨ds, by rwa [size_nil] at hc, hb, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ := up (show 80 ≤ j by omega)
    rw [loop]; texts []
  | c :: s, d, ds, e, hc, hk, hb => by
    have p := Char.utf8Size_pos c
    have z : size t = size d + c.utf8Size + size s := by rw [e, size_append, size_cons]; omega
    rw [size_cons] at hc hk
    have none_ : ds.lookup (size s) = none := lookup_none fun x hx e' => by have := hk x hx; omega
    have zd : size (d ++ [c]) = size d + c.utf8Size := by rw [size_append, size_cons, size_nil, Nat.add_zero]
    obtain ⟨ds', h1, h2, ih⟩ := turn_loop (l1 := l1) (l2 := l2) (l3 := l3) hN ht hR s (d ++ [c]) (ds ++ [(size s, c)]) (by rw [e]; simp)
      (by rw [List.reverse_append]; exact chars_front none_ (by rw [Nat.add_comm]; exact hc))
      (fun x hx => by rcases List.mem_append.1 hx with hx | hx
                      · have := hk x hx; omega
                      · simp at hx; subst hx; exact Nat.le_refl _)
      (fun x hx => by rcases List.mem_append.1 hx with hx | hx
                      · exact hb x hx
                      · simp at hx; subst hx; simp only; omega)
    refine ⟨ds', h1, h2, fun j hj => ?_⟩
    rw [List.length_cons] at hj
    obtain ⟨j, rfl⟩ := up (show 80 ≤ j by omega)
    have cn : c.utf8Size ≤ N - size s := by omega
    have s1 : slice (.bs R 0 N N) (size s) N = some (.bs R (size s) (N - size s) (N - size s)) := by simp [slice]; omega
    have w1 : wrap "int" ((size t : Int) - size d) = ((size t - size d : Nat) : Int) := by rw [wrap_int (by omega) (by omega)]; omega
    have w2 : wrap "int" (((size t - size d : Nat) : Int) - c.utf8Size) = (size s : Int) := by rw [wrap_int (by omega) (by omega)]; omega
    have w3 : wrap "int" ((size d : Int) + c.utf8Size) = (size (d ++ [c]) : Int) := by rw [zd, wrap_int (by omega) (by omega)]; omega
    have g : (G.set R (.room ds))[R]? = some (.room ds) := by rw [List.getElem?_set_self hR]
    have z1 : size [c] = c.utf8Size := by rw [size_cons, size_nil, Nat.add_zero]
    have wr := write_is (t := [c]) (i := size s) g fun x hx => .inr (by have := hk x hx; rw [z1, Nat.add_comm]; exact this)
    rw [List.set_set] at wr
    simp only [lay] at wr
    have cp : ∀ M : Mod, memory M (G.set R (.room ds)) "copy" [.bs R (size s) (N - size s) (N - size s), .s [c]] = some ([.i "int" c.utf8Size], G.set R (.room (ds ++ [(size s, c)]))) := fun M => by
      simp only [memory, String.reduceEq, ite_false, ite_true]
      rw [z1, ite_eq_left cn, wr, Option.map_some, int]
    have s2 := slice_first (s := s) (c := c)
    have s3 := slice_tail (c := c) (cs := s)
    rw [← ih (j + 79) (by omega), loop]
    simp only [turnB]
    texts [no_cons, builtin, rune, w1, w2, w3, cp, s1, s2, s3]
theorem ascii_slice {c : Char} (hc : c.toNat < 128) : slice (.s ascii) c.toNat (c.toNat + 1) = some (.s [c]) := by
  have ones : ∀ n k, k ≤ n → n ≤ 128 → size (((List.range n).map Char.ofNat).take k) = k := by
    intro n k hk hn
    have : ∀ l : List Nat, (∀ x ∈ l, x < 128) → size (l.map Char.ofNat) = l.length := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        intro hl
        have hx := hl x List.mem_cons_self
        have v : x.isValidChar := .inl (by omega)
        rw [List.map_cons, size_cons, ih fun y hy => hl y (List.mem_cons_of_mem _ hy), size_one.2 (by rw [show (Char.ofNat x).toNat = x by rw [Char.ofNat, dif_pos v]; rfl]; exact hx), List.length_cons]; omega
    rw [← List.map_take, this _ fun x hx => by have := List.mem_range.1 (List.mem_of_mem_take hx); omega]
    simp; omega
  have hl : ascii.length = 128 := by simp [ascii]
  have e : ascii = ascii.take c.toNat ++ (c :: ascii.drop (c.toNat + 1)) := by
    conv => lhs; rw [← List.take_append_drop c.toNat ascii]
    rw [List.drop_eq_getElem_cons (by omega)]; congr 2
    simp [ascii, Char.ofNat_toNat]
  have z : size (ascii.take c.toNat) = c.toNat := ones 128 _ (by omega) (Nat.le_refl _)
  have c1 : cutAt (c.toNat + 1) ascii = some (ascii.take c.toNat ++ [c], ascii.drop (c.toNat + 1)) := by
    have := cut_app (ascii.take c.toNat ++ [c]) (ascii.drop (c.toNat + 1))
    rw [size_append, size_cons, size_nil, z, size_one.2 hc] at this
    rw [List.append_assoc] at this; rw [← this]; congr 1
  have c2 := cut_app (ascii.take c.toNat) [c]
  rw [z] at c2
  unfold slice; simp only [c1, c2, Option.bind_some, Nat.le_succ, ite_true]; rfl

/-- What `consNew` leaves: a room of its own, `T` in it and then the character, and after it what `P` says. -/
def Made (h : Nat → List V → Option V) (more : Nat → Nat) (alone : Bool) (H : Heap) (c : Char) (l : V) (T : List Char) (P : Heap → V → Prop) : Prop :=
  ∃ (new : Heap) (R N : Nat) (ds : List (Nat × Char)) (sm nx : V), H.length ≤ R ∧ size T + 4 ≤ N ∧ N < 9223372036854775808 ∧ (H ++ new)[H.length + 1]? = some (xcell (.room sm) ((size T + c.utf8Size : Nat) : Int) N (.bs R 0 N N) nx true) ∧ (H ++ new)[R]? = some (.room (ds ++ [(size T, c)])) ∧
    chars ds 0 (size T) = some T ∧ Below ds (size T) ∧ (∀ (i : Nat) (v : V), new[i]? = some v → calm v = false → i = 1) ∧ P (H ++ new) nx ∧
    ∃ K, ∀ n, K ≤ n → call n ⟨rt, rtConsts, h, more, alone⟩ H "consNew" [.i "rune" c.toNat, l] = some ([.o "Chars" [("s", .s (T ++ [c])), ("x", .p (H.length + 1))]], H ++ new)
/-- The cell of a new room. -/
def fresh (L : Nat) (nx : V) (b : Bool) : V := .o "room" [("small", .bs L 0 32 32), ("used", .i "int64" 0), ("size", .i "int" 0), ("buf", .nil), ("next", nx), ("back", .b b)]
theorem new_room {M : Mod} : builtin M H "new room" [] = some ([.p (H.length + 1)], H ++ [.room [], fresh H.length .nil false]) := by
  simp [builtin, news, List.lookup, zero, fresh]
theorem new_chars {M : Mod} : builtin M H "new Chars" [] = some ([.p H.length], H ++ [.o "Chars" [("s", .s []), ("x", .nil)]]) := by
  simp [builtin, news, List.lookup, zero]
theorem small_is {T : Heap} {nx b} : field (H ++ .room [] :: .o "room" [("small", .bs H.length 0 32 32), ("used", .i "int64" 0), ("size", .i "int" 0), ("buf", .nil), ("next", nx), ("back", .b b)] :: T) (.p (H.length + 1)) "small" = some (.bs H.length 0 32 32) := by
  simp [field, load, get1, List.lookup]
theorem next_is {T : Heap} {a sm u n bf nx b : V} : field (H ++ a :: .o "room" [("small", sm), ("used", u), ("size", n), ("buf", bf), ("next", nx), ("back", b)] :: T) (.p (H.length + 1)) "next" = some nx := by
  simp [field, load, get1, List.lookup]
theorem all32 {a : Nat} : slice (.bs a 0 32 32) 0 32 = some (.bs a 0 32 32) := by simp [slice]
theorem len_s {M : Mod} {cs : List Char} : builtin M H "len" [.s cs] = some ([.i "int" (size cs)], H) := by simp [builtin, int]
theorem len_bs {M : Mod} {a n m : Nat} : builtin M H "len" [.bs a 0 n m] = some ([.i "int" n], H) := by simp [builtin, int]
theorem copy_is {M : Mod} {G : Heap} {R N : Nat} {t : List Char} (g : G[R]? = some (.room [])) (ht : size t ≤ N) : memory M G "copy" [.bs R 0 N N, .s t] = some ([.i "int" (size t)], G.set R (.room (lay 0 t))) := by
  simp [memory, ht, write_is (t := t) (i := 0) g nofun, int]
theorem make_is {M : Mod} {n : Int} {m : Nat} (e : n = m) : builtin M H "make []byte" [.i "int" n] = some ([.bs H.length 0 m m], H ++ [.room []]) := by subst e; simp [builtin]
theorem consNew_body : (go_rt_function "consNew").body = headOf ++ tailOf := rfl
theorem no_new {M : Mod} : memory M H "new room" [] = none ∧ memory M H "new Chars" [] = none := ⟨rfl, rfl⟩
macro "news_" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| texts [no_new, no_cons, const_copied, new_room, new_chars, small_is, next_is, all32, len_s, len_bs, get0, get1, get2, set0, set1, set2, fresh, $ts,*])
macro "start_" : tactic => `(tactic| (rw [call_is at_consNew rfl, consNew_body]; simp only [headOf, List.take, List.cons_append, List.nil_append]))
theorem one_only {a x : V} {L : List V} (ha : calm a = true) (hL : L.all calm = true) : ∀ (i : Nat) (v : V), (a :: x :: L)[i]? = some v → calm v = false → i = 1
  | 0, v, hi, cv => by cases hi; rw [ha] at cv; cases cv
  | 1, _, _, _ => rfl
  | i + 2, v, hi, cv => by rw [List.all_eq_true.1 hL v (List.mem_of_getElem? hi)] at cv; cases cv
/-- A short text that is read from its end is copied. -/
theorem new_copy {c : Char} {t : List Char} {a k u n bf nx} (t0 : t ≠ []) (hz : size t ≤ 64) (e : H[a]? = some (xcell k u n bf nx true)) (hx : nx = .nil ∨ (∃ q, nx = .p q) ∨ ∃ q, nx = .pf q "rest") :
    Made h more alone H c (.o "Chars" [("s", .s t), ("x", .p a)]) t fun _ x => x = nx := by
  have cl := chars_lay t 0 [] nofun
  rw [List.nil_append, Nat.zero_add] at cl
  have bl := lay_below t 0
  rw [Nat.zero_add] at bl
  have w4 : wrap "int" (4 * (size t : Int)) = 4 * size t := wrap_int (by omega) (by omega)
  have hz' : (size t : Int) ≤ 64 := by omega
  by_cases big : 32 < 4 * size t
  · have big' : (32 : Int) < 4 * size t := by omega
    refine ⟨[.room [], xcell (.room (.bs H.length 0 32 32)) ((size t + c.utf8Size : Nat) : Int) (4 * size t) (.bs (H.length + 2) 0 (4 * size t) (4 * size t)) nx true, .room (lay 0 t ++ [(size t, c)])], H.length + 2, 4 * size t, lay 0 t, .bs H.length 0 32 32, nx,
      by omega, by omega, by omega, get1, get2, cl, bl, one_only rfl rfl, rfl, 400, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    have wl := fun j (hj : 150 ≤ j) => write_last (h := h) (more := more) (alone := alone) (G := H ++ [.room [], fresh H.length nx true, .room (lay 0 t)]) (a := H.length + 1) (R := H.length + 2) (N := 4 * size t) (c := c)
      (l := .o "Chars" [("s", .s t), ("x", .p a)]) (sm := .bs H.length 0 32 32) (nx := nx) (bf0 := .nil) (u0 := 0) (n0 := 0) get1 get2 cl bl (by omega) (by omega) (n + j) (by omega)
    obtain ⟨_, _, _, f4⟩ := x_fields (H := H ++ [.room [], fresh H.length .nil true]) (at_app e)
    obtain ⟨_, _, f3, _⟩ := x_fields (H := H ++ [.room [], fresh H.length .nil true, .room (lay 0 t)]) (at_app e)
    have mk := make_is (H := H ++ [.room [], fresh H.length .nil true]) (M := ⟨rt, rtConsts, h, more, alone⟩) (n := 4 * size t) (m := 4 * size t) (by omega)
    have cp := copy_is (M := ⟨rt, rtConsts, h, more, alone⟩) (G := H ++ [.room [], fresh H.length .nil true, .room []]) (R := H.length + 2) (N := 4 * size t) (t := t) get2 (by omega)
    simp only [set1, set2, fresh, xcell, Kind.name, Kind.pre, List.cons_append, List.nil_append, List.append_assoc, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at wl f3 f4 mk cp
    start_
    rcases hx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> news_ [t0, f3, f4, w4, hz', big', mk, cp, wl, xcell, Kind.name, Kind.pre]
  · have big' : ¬ (32 : Int) < 4 * size t := by omega
    refine ⟨[.room (lay 0 t ++ [(size t, c)]), xcell (.room (.bs H.length 0 32 32)) ((size t + c.utf8Size : Nat) : Int) 32 (.bs H.length 0 32 32) nx true], H.length, 32, lay 0 t, .bs H.length 0 32 32, nx,
      by omega, by omega, by omega, get1, get0, cl, bl, one_only rfl rfl, rfl, 400, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    have wl := fun j (hj : 150 ≤ j) => write_last (h := h) (more := more) (alone := alone) (G := H ++ [.room (lay 0 t), fresh H.length nx true]) (a := H.length + 1) (R := H.length) (N := 32) (c := c)
      (l := .o "Chars" [("s", .s t), ("x", .p a)]) (sm := .bs H.length 0 32 32) (nx := nx) (bf0 := .nil) (u0 := 0) (n0 := 0) get1 get0 cl bl (by omega) (by omega) (n + j) (by omega)
    obtain ⟨_, _, _, f4⟩ := x_fields (H := H ++ [.room [], fresh H.length .nil true]) (at_app e)
    obtain ⟨_, _, f3, _⟩ := x_fields (H := H ++ [.room (lay 0 t), fresh H.length .nil true]) (at_app e)
    have cp := copy_is (M := ⟨rt, rtConsts, h, more, alone⟩) (G := H ++ [.room [], fresh H.length .nil true]) (R := H.length) (N := 32) (t := t) get0 (by omega)
    simp only [set0, set1, fresh, xcell, Kind.name, Kind.pre, List.cons_append, List.nil_append] at wl f3 f4 cp
    start_
    rcases hx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> news_ [t0, f3, f4, w4, hz', big', cp, wl, xcell, Kind.name, Kind.pre]
/-- A short text that isn't is copied from its end to its start. -/
theorem new_turn {c : Char} {t : List Char} (hc : t = [] → 128 ≤ c.toNat) (hz : size t ≤ 64) :
    Made h more alone H c (.o "Chars" [("s", .s t), ("x", .nil)]) t.reverse fun _ x => x = .nil := by
  have zr : size t.reverse = size t := size_way (b := true)
  have w4 : wrap "int" (4 * (size t : Int)) = 4 * size t := wrap_int (by omega) (by omega)
  have hz' : (size t : Int) ≤ 64 := by omega
  have q0 : ¬ t = [] ∨ (¬ (c.toNat : Int) < 128 ∧ ¬ c.toNat < 128) := by
    by_cases e : t = []
    · have := hc e; exact .inr (by omega)
    · exact .inl e
  by_cases big : 32 < 4 * size t
  · have big' : (32 : Int) < 4 * size t := by omega
    obtain ⟨ds, cl, bl, lp⟩ := turn_loop (h := h) (more := more) (alone := alone) (G := H ++ [.room [], fresh H.length .nil true, .room []]) (R := H.length + 2) (N := 4 * size t) (l1 := .p (H.length + 1)) (l2 := .i "rune" c.toNat) (l3 := .nil) (t := t)
      (by omega) (by omega) (by simp) t [] [] rfl chars_nil nofun nofun
    rw [← zr] at cl bl
    refine ⟨[.room [], xcell (.room (.bs H.length 0 32 32)) ((size t.reverse + c.utf8Size : Nat) : Int) (4 * size t) (.bs (H.length + 2) 0 (4 * size t) (4 * size t)) .nil true, .room (ds ++ [(size t.reverse, c)])], H.length + 2, 4 * size t, ds, .bs H.length 0 32 32, .nil,
      by omega, by omega, by omega, get1, get2, cl, bl, one_only rfl rfl, rfl, t.length + 400, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up (show 400 ≤ n by omega)
    have wl := fun j (hj : 150 ≤ j) => write_last (h := h) (more := more) (alone := alone) (G := H ++ [.room [], fresh H.length .nil true, .room ds]) (a := H.length + 1) (R := H.length + 2) (N := 4 * size t) (c := c)
      (l := .o "Chars" [("s", .s t), ("x", .nil)]) (sm := .bs H.length 0 32 32) (nx := .nil) (bf0 := .nil) (u0 := 0) (n0 := 0) get1 get2 cl bl (by omega) (by omega) (n + j) (by omega)
    have lp := fun j (hj : 150 ≤ j) => lp (n + j) (by omega)
    have mk := make_is (H := H ++ [.room [], fresh H.length .nil true]) (M := ⟨rt, rtConsts, h, more, alone⟩) (n := 4 * size t) (m := 4 * size t) (by omega)
    simp only [zr, size_nil, turnB, Int.natCast_zero, set1, set2, fresh, xcell, Kind.name, Kind.pre, List.cons_append, List.nil_append, List.append_assoc, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at wl mk lp
    start_
    rcases q0 with q0 | q0
    · news_ [q0, w4, hz', big', mk, lp, wl, xcell, Kind.name, Kind.pre, zr]
    · news_ [q0, w4, hz', big', mk, lp, wl, xcell, Kind.name, Kind.pre, zr]
      exact fun h1 h2 => absurd h2 h1
  · have big' : ¬ (32 : Int) < 4 * size t := by omega
    obtain ⟨ds, cl, bl, lp⟩ := turn_loop (h := h) (more := more) (alone := alone) (G := H ++ [.room [], fresh H.length .nil true]) (R := H.length) (N := 32) (l1 := .p (H.length + 1)) (l2 := .i "rune" c.toNat) (l3 := .nil) (t := t)
      (by omega) (by omega) (by simp) t [] [] rfl chars_nil nofun nofun
    rw [← zr] at cl bl
    refine ⟨[.room (ds ++ [(size t.reverse, c)]), xcell (.room (.bs H.length 0 32 32)) ((size t.reverse + c.utf8Size : Nat) : Int) 32 (.bs H.length 0 32 32) .nil true], H.length, 32, ds, .bs H.length 0 32 32, .nil,
      by omega, by omega, by omega, get1, get0, cl, bl, one_only rfl rfl, rfl, t.length + 400, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up (show 400 ≤ n by omega)
    have wl := fun j (hj : 150 ≤ j) => write_last (h := h) (more := more) (alone := alone) (G := H ++ [.room ds, fresh H.length .nil true]) (a := H.length + 1) (R := H.length) (N := 32) (c := c)
      (l := .o "Chars" [("s", .s t), ("x", .nil)]) (sm := .bs H.length 0 32 32) (nx := .nil) (bf0 := .nil) (u0 := 0) (n0 := 0) get1 get0 cl bl (by omega) (by omega) (n + j) (by omega)
    have lp := fun j (hj : 150 ≤ j) => lp (n + j) (by omega)
    simp only [zr, size_nil, turnB, Int.natCast_zero, Int.cast_ofNat_Int, set0, set1, fresh, xcell, Kind.name, Kind.pre, List.cons_append, List.nil_append] at wl lp
    start_
    rcases q0 with q0 | q0
    · news_ [q0, w4, hz', big', lp, wl, xcell, Kind.name, Kind.pre, zr]
    · news_ [q0, w4, hz', big', lp, wl, xcell, Kind.name, Kind.pre, zr]
      exact fun h1 h2 => absurd h2 h1
/-- What is linked to. -/
def Linked (l : V) (G : Heap) (nx : V) : Prop := ∃ q, nx = .p q ∧ G[q]? = some l
/-- A long text, or one that nothing can be written after, is linked to. -/
theorem new_link {c : Char} {t : List Char} {x : V} (t0 : t ≠ []) (hx : x = .nil ∧ 64 < size t ∨ ∃ a k u n bf nx b, x = .p a ∧ H[a]? = some (xcell k u n bf nx b) ∧ (b = true → 64 < size t)) (hz : size t < 1152921504606846976) :
    Made h more alone H c (.o "Chars" [("s", .s t), ("x", x)]) [] (Linked (.o "Chars" [("s", .s t), ("x", x)])) := by
  have w4 : wrap "int" (4 * (size t : Int)) = 4 * size t := wrap_int (by omega) (by omega)
  have b0 : Below [] (size []) := nofun
  have small : (∀ n, 400 ≤ n → call n ⟨rt, rtConsts, h, more, alone⟩ H "consNew" [.i "rune" c.toNat, .o "Chars" [("s", .s t), ("x", x)]] = some ([.o "Chars" [("s", .s [c]), ("x", .p (H.length + 1))]],
      H ++ [.room [(0, c)], xcell (.room (.bs H.length 0 32 32)) (c.utf8Size : Nat) 32 (.bs H.length 0 32 32) (.p (H.length + 2)) true, .o "Chars" [("s", .s t), ("x", x)]])) → Made h more alone H c (.o "Chars" [("s", .s t), ("x", x)]) [] (Linked (.o "Chars" [("s", .s t), ("x", x)])) := fun f =>
    ⟨_, H.length, 32, [], .bs H.length 0 32 32, .p (H.length + 2), by omega, by rw [size_nil]; omega, by omega, by rw [size_nil, Nat.zero_add]; exact get1, get0, chars_nil, b0, one_only rfl rfl, ⟨_, rfl, get2⟩, 400, f⟩
  have wl := fun n j (hj : 150 ≤ j) => write_last (h := h) (more := more) (alone := alone) (G := H ++ [.room [], fresh H.length (.p (H.length + 2)) true, .o "Chars" [("s", .s t), ("x", x)]]) (a := H.length + 1) (R := H.length) (N := 32) (c := c) (m := 0) (T := [])
      (l := .o "Chars" [("s", .s t), ("x", x)]) (sm := .bs H.length 0 32 32) (nx := .p (H.length + 2)) (bf0 := .nil) (u0 := 0) (n0 := 0) get1 get0 chars_nil nofun (by omega) (by omega) (n + j) (by omega)
  have nk := new_chars (H := H ++ [.room [], fresh H.length .nil true]) (M := ⟨rt, rtConsts, h, more, alone⟩)
  simp only [Nat.zero_add, Int.natCast_zero, Int.cast_ofNat_Int, set0, set1, fresh, xcell, Kind.name, Kind.pre, List.cons_append, List.nil_append, List.append_assoc, List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd] at wl nk
  rcases hx with ⟨rfl, hl⟩ | ⟨a, k, u, n, bf, nx, b, rfl, e, hb⟩
  · have hz' : ¬ (size t : Int) ≤ 64 := by omega
    refine small fun n hn => ?_
    obtain ⟨n, rfl⟩ := up hn
    have wl := wl n
    start_
    news_ [t0, hz', nk, wl, xcell, Kind.name, Kind.pre]
  · obtain ⟨_, _, _, f4⟩ := x_fields (H := H ++ [.room [], fresh H.length .nil true]) (at_app e)
    simp only [fresh] at f4
    cases b
    · refine small fun n hn => ?_
      obtain ⟨n, rfl⟩ := up hn
      have wl := wl n
      start_
      news_ [t0, f4, nk, wl, xcell, Kind.name, Kind.pre]
    · have hz' : ¬ (size t : Int) ≤ 64 := by have := hb rfl; omega
      have hN : min (4 * (size t : Int)) 4096 = (min (4 * size t) 4096 : Nat) := by omega
      have h1 : 4 ≤ min (4 * size t) 4096 := by have := hb rfl; omega
      have h2 : min (4 * size t) 4096 < 9223372036854775808 := by omega
      have mn : ∀ G, memory ⟨rt, rtConsts, h, more, alone⟩ G "min" [.i "int" (4 * (size t : Int)), .lit 4096] = some ([.i "int" (min (4 * size t) 4096 : Nat)], G) := fun G => by simp only [memory, String.reduceEq, ite_false, ite_true, hN]
      generalize min (4 * size t) 4096 = N at h1 h2 mn
      refine ⟨[.room [], xcell (.room (.bs H.length 0 32 32)) ((size [] + c.utf8Size : Nat) : Int) N (.bs (H.length + 2) 0 N N) (.p (H.length + 3)) true, .room [(0, c)], .o "Chars" [("s", .s t), ("x", .p a)]], H.length + 2, N, [], .bs H.length 0 32 32, .p (H.length + 3),
        by omega, by rw [size_nil]; omega, h2, get1, get2, chars_nil, b0, one_only rfl rfl, ⟨_, rfl, by simp [List.getElem?_append_right]⟩, 400, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ := up hn
      have wl := fun j (hj : 150 ≤ j) => write_last (h := h) (more := more) (alone := alone) (G := H ++ [.room [], fresh H.length (.p (H.length + 3)) true, .room [], .o "Chars" [("s", .s t), ("x", .p a)]]) (a := H.length + 1) (R := H.length + 2) (N := N) (c := c) (m := 0) (T := [])
        (l := .o "Chars" [("s", .s t), ("x", .p a)]) (sm := .bs H.length 0 32 32) (nx := .p (H.length + 3)) (bf0 := .nil) (u0 := 0) (n0 := 0) get1 get2 chars_nil nofun (by omega) h2 (n + j) (by omega)
      have mk := make_is (H := H ++ [.room [], fresh H.length .nil true]) (M := ⟨rt, rtConsts, h, more, alone⟩) (n := (N : Int)) (m := N) rfl
      have nk := new_chars (H := H ++ [.room [], fresh H.length .nil true, .room []]) (M := ⟨rt, rtConsts, h, more, alone⟩)
      have g3 : ∀ {t u v w : V}, (H ++ [t, u, v, w])[H.length + 3]? = some w := by simp [List.getElem?_append_right]
      have s3 : ∀ {t u v w z : V}, (H ++ [t, u, v, w]).set (H.length + 3) z = H ++ [t, u, v, z] := by simp [List.set_append_right]
      simp only [size_nil, Nat.zero_add, Int.natCast_zero, set1, set2, fresh, xcell, Kind.name, Kind.pre, List.cons_append, List.nil_append, List.append_assoc, List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd] at wl mk nk
      start_
      news_ [t0, f4, w4, hz', mn, mk, nk, wl, g3, s3, xcell, Kind.name, Kind.pre, size_nil]
/-- A list of one character of a byte needs no room. -/
theorem new_one {c : Char} (hc : c.toNat < 128) : ∀ n, 60 ≤ n → call n ⟨rt, rtConsts, h, more, alone⟩ H "consNew" [.i "rune" c.toNat, .o "Chars" [("s", .s []), ("x", .nil)]] = some ([.o "Chars" [("s", .s [c]), ("x", .nil)]], H) := by
  intro n hn
  obtain ⟨n, rfl⟩ := up hn
  obtain ⟨s, a1, a2⟩ := const_ascii
  have as := ascii_slice hc
  rw [call_is at_consNew rfl]
  texts [a1, a2, hc, as, show (c.toNat : Int) < 128 by omega, show 0 ≤ (c.toNat : Int) + 1 by omega, show ((c.toNat : Int) + 1).toNat = c.toNat + 1 by omega, show wrap "rune" ((c.toNat : Int) + 1) = (c.toNat : Int) + 1 from wrap_r (by omega) (by omega)]

/-! ## `ConsChar` -/

/-- What `f` returns is the list `cs`, and all lists that there were are what they were. -/
def Gets (M : Mod) (H : Heap) (f : String) (us : List V) (cs : List Char) : Prop := ∃ H' w, Grow H H' ∧ Chs H' cs w ∧ ∃ K, ∀ n, K ≤ n → call n M H f us = some ([w], H')
theorem made_is {c : Char} {l : V} {T rest : List Char} {P : Heap → V → Prop} (m : Made h more alone H c l T P)
    (hP : ∀ G nx, Grow H G → P G nx → (nx = .nil ∧ rest = []) ∨ ∃ w, At G nx w ∧ Chs G rest w) : Gets ⟨rt, rtConsts, h, more, alone⟩ H "consNew" [.i "rune" c.toNat, l] (c :: (T.reverse ++ rest)) := by
  obtain ⟨new, R, N, ds, sm, nx, hR, hs, hN, e, er, hc, hb, only, p, K, f⟩ := m
  have q := size_le (c := c)
  have g : Grow H (H ++ new) := grow_new (by omega) hN hR e er (below_snoc hb) fun i v hv cv => by
    by_cases l : i < H.length
    · rw [List.getElem?_append_left l] at hv; exact .inr hv
    · rw [List.getElem?_append_right (by omega)] at hv; have := only _ v hv cv; exact .inl (by omega)
  have z : size (T ++ [c]) = size T + c.utf8Size := by rw [size_append, size_cons, size_nil, Nat.add_zero]
  have ft : Fits (H ++ new) (T ++ [c]) ((size T + c.utf8Size : Nat) : Int) N (.bs R 0 N N) true := .inr ⟨rfl, R, _, rfl, er, by rw [z]; exact chars_snoc hb.none hc, by rw [z]; exact Int.le_refl _⟩
  have wy : way true (T ++ [c]) = c :: T.reverse := by simp [way]
  refine ⟨_, chv (T ++ [c]) (.p (H.length + 1)), g, ?_, K, f⟩
  rw [← List.cons_append, ← wy]
  rcases hP _ _ g p with ⟨rfl, rfl⟩ | ⟨w, a, r⟩
  · rw [List.append_nil]; exact .last e (by simp) ft
  · exact .more e (by simp) ft a r
theorem consNew_is {c : Char} {cs : List Char} {v : V} (l : Chs H cs v) (hz : size cs < 1152921504606846976) : Gets ⟨rt, rtConsts, h, more, alone⟩ H "consNew" [.i "rune" c.toNat, v] (c :: cs) := by
  have link : ∀ t x, v = chv t x → t ≠ [] → (x = .nil ∧ 64 < size t ∨ ∃ a k u n bf nx b, x = .p a ∧ H[a]? = some (xcell k u n bf nx b) ∧ (b = true → 64 < size t)) → Gets ⟨rt, rtConsts, h, more, alone⟩ H "consNew" [.i "rune" c.toNat, v] (c :: cs) := by
    intro t x e t0 hx; subst e
    exact made_is (new_link t0 hx (by have := l.size_le; omega)) fun G nx g ⟨q, e, a⟩ => .inr ⟨_, .inl ⟨q, e, a⟩, l.grow g⟩
  have l' := l
  cases l with
  | plain =>
    by_cases s1 : cs = [] ∧ c.toNat < 128
    · obtain ⟨rfl, hc⟩ := s1
      exact ⟨H, _, .refl, .plain, 60, new_one hc⟩
    · by_cases s2 : size cs ≤ 64
      · have := made_is (rest := []) (new_turn (h := h) (more := more) (alone := alone) (H := H) (c := c) (t := cs) (fun e => Nat.le_of_not_lt fun h => s1 ⟨e, h⟩) s2) fun G nx _ e => .inl ⟨e, rfl⟩
        rwa [List.reverse_reverse, List.append_nil] at this
      · refine link _ _ rfl (fun e => s2 (by rw [e]; exact Nat.zero_le _)) (.inl ⟨rfl, by omega⟩)
  | last e t0 f =>
    rename_i a k u n bf b t
    by_cases s2 : b = true ∧ size t ≤ 64
    · obtain ⟨rfl, s2⟩ := s2
      have := made_is (rest := []) (new_copy (h := h) (more := more) (alone := alone) (c := c) t0 s2 e (.inl rfl)) fun G nx _ e => .inl ⟨e, rfl⟩
      rwa [List.append_nil] at this
    · exact link _ _ rfl t0 (.inr ⟨_, _, _, _, _, _, _, rfl, e, fun h => Nat.lt_of_not_le fun h' => s2 ⟨h, h'⟩⟩)
  | more e t0 f a r =>
    rename_i a' k u n bf b t nx w rest
    by_cases s2 : b = true ∧ size t ≤ 64
    · obtain ⟨rfl, s2⟩ := s2
      exact made_is (new_copy (h := h) (more := more) (alone := alone) (c := c) t0 s2 e (.inr a.load.2)) fun G nx' g e' => by
        obtain ⟨t2, x2, rfl⟩ := r.is
        exact .inr ⟨_, e' ▸ a.grow g, r.grow g⟩
    · exact link _ _ rfl t0 (.inr ⟨_, _, _, _, _, _, _, rfl, e, fun h => Nat.lt_of_not_le fun h' => s2 ⟨h, h'⟩⟩)
theorem ConsChar_is {c : Char} {cs : List Char} {v : V} (w : WF H) (l : Chs H cs v) (hz : size cs < 1152921504606846976) : Gets ⟨rt, rtConsts, h, more, alone⟩ H "ConsChar" [.i "rune" c.toNat, v] (c :: cs) := by
  have slow : ∀ t x, v = chv t x → (x = .nil ∨ ∃ a k u n bf nx b, x = .p a ∧ H[a]? = some (xcell k u n bf nx b) ∧ n < 9223372036854775808 ∧ (b = true → size t + 4 ≤ n → ¬ (u = size t ∧ alone = true))) → Gets ⟨rt, rtConsts, h, more, alone⟩ H "ConsChar" [.i "rune" c.toNat, v] (c :: cs) := by
    intro t x e hx; subst e
    obtain ⟨H', w', g, l', K, f⟩ := consNew_is (h := h) (more := more) (alone := alone) (c := c) l hz
    exact ⟨H', w', g, l', K + 200, consChar_slow (by have := l.size_le; omega) f hx l'.is⟩
  -- what is known of the cell that `v` has
  have big : ∀ {a : Nat} {k : Kind} {u : Int} {n : Nat} {bf nx : V} {b : Bool}, H[a]? = some (xcell k u n bf nx b) → n < 9223372036854775808 := by
    intro a k u n bf nx b e
    by_cases n0 : n = 0
    · omega
    · obtain ⟨_, _, _, _, _, _, _, e1, _, _, hn⟩ := w.own _ _ e (nc n0)
      obtain ⟨_, _, rfl, _⟩ := xcell_inj e1; exact hn
  have fast : ∀ {a : Nat} {k : Kind} {u : Int} {n : Nat} {bf nx : V} {b : Bool} {t : List Char}, H[a]? = some (xcell k u n bf nx b) → Fits H t u n bf b → b = true ∧ size t + 4 ≤ n ∧ u = size t ∧ alone = true → ∃ H', Grow H H' ∧ (∃ u' n' bf', H'[a]? = some (xcell k u' n' bf' nx true) ∧ Fits H' (t ++ [c]) u' n' bf' true) ∧
      ∃ K, ∀ j, K ≤ j → call j ⟨rt, rtConsts, h, more, alone⟩ H "ConsChar" [.i "rune" c.toNat, chv t (.p a)] = some ([chv (t ++ [c]) (.p a)], H') := by
    intro a k u n bf nx b t e f ⟨hb, hs, hu, ha⟩
    subst hb hu ha
    rcases f with f | ⟨_, r, ds, rfl, er, hc, _⟩
    · omega
    obtain ⟨_, u', _, r', ds', _, _, e1, e2, bl, _⟩ := w.own _ _ e (nc (by omega))
    obtain ⟨_, hu, rfl, hh, _, _⟩ := xcell_inj e1
    cases hh
    rw [er] at e2; cases e2
    have hu : u' = size t := by omega
    subst hu
    have ar : a ≠ r := by rintro rfl; rw [e] at er; cases k <;> cases er
    have z : size (t ++ [c]) = size t + c.utf8Size := by rw [size_append, size_cons, size_nil, Nat.add_zero]
    refine ⟨_, grown_grow (by omega) (big e) e er bl, ⟨_, _, _, kept (at_set e) ar.symm, .inr ⟨rfl, r, _, rfl, at_set (kept er ar), ?_, ?_⟩⟩, 200, consChar_fast hs (big e) e er bl hc⟩
    · rw [z]; exact chars_snoc bl.none hc
    · rw [z]; exact Int.le_refl _
  have wy : ∀ t, way true (t ++ [c]) = c :: way true t := fun t => by simp [way]
  have l' := l
  cases l with
  | plain => exact slow _ _ rfl (.inl rfl)
  | last e t0 f =>
    rename_i a k u n bf b t
    by_cases s : b = true ∧ size t + 4 ≤ n ∧ u = size t ∧ alone = true
    · obtain ⟨H', g, ⟨u', n', bf', e', f'⟩, K, r⟩ := fast e f s
      obtain ⟨rfl, _⟩ := s
      refine ⟨H', _, g, ?_, K, r⟩
      rw [← wy]; exact .last e' (by simp) f'
    · exact slow _ _ rfl (.inr ⟨_, _, _, _, _, _, _, rfl, e, big e, fun h1 h2 h3 => s ⟨h1, h2, h3⟩⟩)
  | more e t0 f a r =>
    rename_i a' k u n bf b t nx w' rest
    by_cases s : b = true ∧ size t + 4 ≤ n ∧ u = size t ∧ alone = true
    · obtain ⟨H', g, ⟨u', n', bf', e', f'⟩, K, r'⟩ := fast e f s
      obtain ⟨rfl, _⟩ := s
      obtain ⟨t2, x2, rfl⟩ := r.is
      refine ⟨H', _, g, ?_, K, r'⟩
      rw [← List.cons_append, ← wy]; exact .more e' (by simp) f' (a.grow g) (r.grow g)
    · exact slow _ _ rfl (.inr ⟨_, _, _, _, _, _, _, rfl, e, big e, fun h1 h2 h3 => s ⟨h1, h2, h3⟩⟩)
end Leanto.Backend.Go.Rt
