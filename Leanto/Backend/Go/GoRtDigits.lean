import Leanto.Backend.Go.GoRtInt
/-!
# Numbers read from their digits, as num.go does it

`conv` puts a big number in a cell of its own, and changes no other than the table of powers of ten.
-/
namespace Leanto.Backend.Go.Rt
open RuntimeGo HostGo Leanto.Verification
open RuntimeGo.Digits (value half half_ok setString_digits decimal_some)
open Check.Read (X)
attribute [local congr] c_bind c_map

theorem at_conv : rt.find? (·.name == "conv") = some (go_rt_function "conv") := by rfl
theorem at_bigOfDigits : rt.find? (·.name == "bigOfDigits") = some (go_rt_function "bigOfDigits") := by rfl
theorem at_natFromString : rt.find? (·.name == "NatFromString") = some (go_rt_function "NatFromString") := by rfl
theorem at_intFromString : rt.find? (·.name == "IntFromString") = some (go_rt_function "IntFromString") := by rfl
theorem not_here : rt.find? (·.name == "new big.Int") = none ∧ rt.find? (·.name == "big.NewInt") = none ∧ rt.find? (·.name == "len") = none := by refine ⟨?_, ?_, ?_⟩ <;> rfl
attribute [local irreducible] rt rtConsts words
set_option maxRecDepth 4000
variable {h : Nat → List V → Option V} {more : Nat → Nat} {alone : Bool}
theorem new_big : news.lookup "new big.Int" = some "big.Int" := by rfl
theorem zero_big {H : Heap} : zero "big.Int" H = some (.big 0 false, H) := by rfl
macro "digs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| runs [st_for, not_here, not_const, const_split, new_big, zero_big, get0, get1, get2, set0, set1, set2, bigM, memory, nat?, length, int, $ts,*])

/-! ## Digits, and how many -/

theorem digit_size {c : Char} (hc : c.isDigit) : c.utf8Size = 1 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
  have : c.val ≤ 0x7f := by have := hc.2; exact UInt32.le_trans this (by decide)
  simp [Char.utf8Size, this]
theorem size_digits : ∀ {d : List Char}, (∀ c ∈ d, c.isDigit) → size d = d.length
  | [], _ => rfl
  | c :: d, hd => by
    have := size_digits (d := d) fun c hc => hd c (List.mem_cons_of_mem _ hc)
    have e := digit_size (hd c List.mem_cons_self)
    simp only [size, List.map_cons, List.sum_cons, List.length_cons] at this ⊢; omega
theorem cut_digits : ∀ {d : List Char} {n : Nat}, (∀ c ∈ d, c.isDigit) → n ≤ d.length → cutAt n d = some (d.take n, d.drop n)
  | d, 0, _, _ => by rw [cutAt]; simp
  | [], n + 1, _, hn => by simp at hn
  | c :: d, n + 1, hd, hn => by
    have e := digit_size (hd c List.mem_cons_self)
    have := cut_digits (d := d) (n := n) (fun c hc => hd c (List.mem_cons_of_mem _ hc)) (by simpa using hn)
    rw [cutAt, e, ite_eq_left (by omega), show n + 1 - 1 = n by omega, this]; rfl
theorem slice_to {d : List Char} {n : Nat} (hd : ∀ c ∈ d, c.isDigit) (hn : n ≤ d.length) : slice (.s d) 0 n = some (.s (d.take n)) := by
  unfold slice; simp only [cut_digits hd hn, Option.bind_some, Nat.zero_le, ite_true]; rw [cutAt]; rfl
theorem slice_from {d : List Char} {n : Nat} (hd : ∀ c ∈ d, c.isDigit) (hn : n ≤ d.length) : slice (.s d) n d.length = some (.s (d.drop n)) := by
  unfold slice; simp only [cut_digits hd (Nat.le_refl _), Option.bind_some, hn, ite_true, List.take_length, cut_digits hd hn]; rfl

/-! ## The loop -/

def loopQ : X := .bin "<" (.bin "*" (.int 2) (.id "k")) (.id "n")
def loopB : List G := [.set [.id "k"] [.bin "*" (.id "k") (.int 2)]]
theorem half_loop {H : Heap} {s r : Env} : ∀ (m l k : Nat), l - k ≤ m → 0 < k → l < 1152921504606846976 → k ≤ l → ∀ n, m + 30 ≤ n →
    loop n (rtMod h more alone) H (("k", .i "int" k) :: ("n", .i "int" l) :: r) loopQ [] loopB = some (.next (("k", .i "int" (half l k)) :: ("n", .i "int" l) :: r) H)
  | m, l, k, hm, h0, hl, hk, n, hn => by
    obtain ⟨n, rfl⟩ := up (show 30 ≤ n by omega)
    have w : wrap "int" (2 * (k : Int)) = 2 * k := wrap_int (by omega) (by omega)
    have w' : wrap "int" ((k : Int) * 2) = 2 * k := by rw [Int.mul_comm]; exact w
    rw [half]
    by_cases c : 2 * k < l
    · match m with
      | 0 => omega
      | m + 1 =>
        have ih := half_loop (H := H) (r := r) (s := s) m l (2 * k) (by omega) (by omega) hl (by omega) (n + 29) (by omega)
        have c' : 2 * (k : Int) < l := by omega
        rw [ite_eq_left ⟨h0, c⟩, ← ih, loop]
        simp only [loopQ, loopB]
        digs [w, w', c']
    · have c' : ¬ 2 * (k : Int) < l := by omega
      rw [ite_eq_right (fun u => c u.2), loop]
      simp only [loopQ, loopB]
      digs [w, w', c']

/-! ## `conv` -/

/-- Only the cell `p`, of those there were, may have changed. -/
def Keep (p : Nat) (H H' : Heap) : Prop := H.length ≤ H'.length ∧ (∀ i, i < H.length → i ≠ p → H'[i]? = H[i]?) ∧ ∀ (i : Nat) (v : V), H'[i]? = some v → calm v = false → H[i]? = some v
theorem Keep.trans {p H H' H''} (a : Keep p H H') (b : Keep p H' H'') : Keep p H H'' :=
  ⟨Nat.le_trans a.1 b.1, fun i hi hp => (b.2.1 i (Nat.lt_of_lt_of_le hi a.1) hp).trans (a.2.1 i hi hp), fun i v e c => a.2.2 i v (b.2.2 i v e c) c⟩
theorem calm_set {H : Heap} {a : Nat} {w} (cw : calm w = true) : ∀ (i : Nat) (v : V), (H.set a w)[i]? = some v → calm v = false → H[i]? = some v := fun i v e c => by
  rw [List.getElem?_set] at e
  split at e
  · split at e
    · cases e; rw [cw] at c; cases c
    · cases e
  · exact e
theorem calm_app {H T : Heap} (cT : T.all calm = true) : ∀ (i : Nat) (v : V), (H ++ T)[i]? = some v → calm v = false → H[i]? = some v := fun i v e c => by
  by_cases l : i < H.length
  · rwa [List.getElem?_append_left l] at e
  · rw [List.getElem?_append_right (by omega)] at e
    have := List.all_eq_true.1 cT v (List.mem_of_getElem? e); rw [c] at this; cases this
/-- What the table in `p` has are the addresses of powers of ten. -/
def Pow (H : Heap) (p : Nat) (kvs : List (Int × V)) : Prop := ∀ k v, kvs.lookup k = some v → ∃ b w, v = .p b ∧ b ≠ p ∧ H[b]? = some (.big (10 ^ k.toNat) w)
/-- What `conv` does with the digits `d`. -/
def Conv (h : Nat → List V → Option V) (more : Nat → Nat) (alone : Bool) (H : Heap) (p : Nat) (kvs : List (Int × V)) (d : List Char) : Prop :=
  ∃ H' a kvs', H'[p]? = some (.map kvs') ∧ Pow H' p kvs' ∧ Keep p H H' ∧ H.length ≤ a ∧ H'[a]? = some (.big (value d) false) ∧
    (∀ k v, kvs'.lookup k = some v → v ≠ .p a) ∧ (∀ k v, kvs'.lookup k = some v → kvs.lookup k = some v ∨ ∃ b, H.length ≤ b ∧ v = .p b) ∧
    ∃ K, ∀ n, K ≤ n → call n (rtMod h more alone) H "conv" [.p p, .s d] = some ([.p a, .b true], H')
theorem conv_short {H : Heap} {p kvs} {d : List Char} (hp : H[p]? = some (.map kvs)) (hk : Pow H p kvs) (hd : ∀ c ∈ d, c.isDigit) (h0 : d ≠ []) (hl : d.length ≤ 1024) :
    Conv h more alone H p kvs d := by
  have lt := (List.getElem?_eq_some_iff.1 hp).1
  refine ⟨H ++ [.big (value d) false], H.length, kvs, by rw [List.getElem?_append_left lt]; exact hp, fun k v e => ?_, ⟨by simp, fun i hi _ => List.getElem?_append_left hi, calm_app rfl⟩, Nat.le_refl _, get0,
    fun k v e u => ?_, fun k v e => .inl e, 60, fun n hn => ?_⟩
  · obtain ⟨b, w, rfl, hb, e⟩ := hk k v e
    exact ⟨b, w, rfl, hb, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e⟩
  · obtain ⟨b, w, rfl, hb, e⟩ := hk k v e
    cases u; have := (List.getElem?_eq_some_iff.1 e).1; omega
  · obtain ⟨n, rfl⟩ := up hn
    have hs : signed d = some (value d : Int) := setString_digits (List.all_eq_true.2 hd) h0
    have hz := size_digits hd
    have c : (d.length : Int) ≤ 1024 := by omega
    rw [call_is at_conv rfl]
    digs [builtin, hs, hz, c]
theorem value_split {d : List Char} {k : Nat} (hk : k ≤ d.length) : (value (d.take (d.length - k)) : Int) * 10 ^ k + value (d.drop (d.length - k)) = value d := by
  have hl : (d.drop (d.length - k)).length = k := by simp; omega
  conv => rhs; rw [← List.take_append_drop (d.length - k) d]
  show _ = ((Nat.ofDigitChars 10 (d.take (d.length - k) ++ d.drop (d.length - k)) 0 : Nat) : Int)
  rw [Nat.ofDigitChars_append, Nat.ofDigitChars_eq_ofDigitChars_zero (l := d.drop (d.length - k)), hl, Nat.mul_comm]
  push_cast; rfl
theorem kept {H : Heap} {a b : Nat} {v w} (e : H[a]? = some v) (ne : b ≠ a) : (H.set b w)[a]? = some v := by rw [List.getElem?_set_ne ne]; exact e
/-- `conv` of more digits than Go reads by itself: both halves, and the power that is in the table. -/
theorem conv_found {H H1 H2 : Heap} {p a1 a2 b k K1 K2 : Nat} {kvs2 : List (Int × V)} {d : List Char} {w}
    (hd : ∀ c ∈ d, c.isDigit) (hl : ¬ d.length ≤ 1024) (hz : d.length < 1152921504606846976) (ek : half d.length 1024 = k) (k1 : k < d.length)
    (c1 : ∀ n, K1 ≤ n → call n (rtMod h more alone) H "conv" [.p p, .s (d.take (d.length - k))] = some ([.p a1, .b true], H1))
    (c2 : ∀ n, K2 ≤ n → call n (rtMod h more alone) H1 "conv" [.p p, .s (d.drop (d.length - k))] = some ([.p a2, .b true], H2))
    (hp : H2[p]? = some (.map kvs2)) (e1 : H2[a1]? = some (.big (value (d.take (d.length - k))) false)) (e2 : H2[a2]? = some (.big (value (d.drop (d.length - k))) false))
    (ef : kvs2.lookup (k : Int) = some (.p b)) (eb : H2[b]? = some (.big (10 ^ k) w)) (n21 : a1 ≠ a2) :
    ∃ K, ∀ n, K ≤ n → call n (rtMod h more alone) H "conv" [.p p, .s d] = some ([.p a1, .b true], H2.set a1 (.big (value d) false)) := by
  refine ⟨K1 + K2 + d.length + 100, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up (show 100 ≤ n by omega)
  have c1 : ∀ j, call (n + j) ⟨rt, rtConsts, h, more, alone⟩ H "conv" [.p p, .s (d.take (d.length - k))] = some ([.p a1, .b true], H1) := fun j => c1 _ (by omega)
  have c2 : ∀ j, call (n + j) ⟨rt, rtConsts, h, more, alone⟩ H1 "conv" [.p p, .s (d.drop (d.length - k))] = some ([.p a2, .b true], H2) := fun j => c2 _ (by omega)
  have lp := fun (H : Heap) r j (hj : 30 ≤ j) => half_loop (h := h) (more := more) (alone := alone) (H := H) (r := r) (s := []) d.length d.length 1024 (by omega) (by omega) hz (by omega) (n + j) (by omega)
  simp only [ek, rtMod, loopQ, loopB, Int.cast_ofNat_Int] at lp
  have hs := size_digits hd
  have c : ¬ (d.length : Int) ≤ 1024 := by omega
  have w1 : wrap "int" ((d.length : Int) - k) = ((d.length - k : Nat) : Int) := by rw [wrap_int (by omega) (by omega)]; omega
  have s1 := slice_to hd (show d.length - k ≤ d.length by omega)
  have s2 := slice_from hd (show d.length - k ≤ d.length by omega)
  have g1 := at_set (w := .big ((value (d.take (d.length - k)) : Int) * 10 ^ k) false) e1
  have g2 := kept (w := .big ((value (d.take (d.length - k)) : Int) * 10 ^ k) false) e2 n21
  have v := value_split (k := k) (d := d) (by omega)
  rw [call_is at_conv rfl]
  generalize d.length - k = m at *
  digs [builtin, at_conv, hs, c, lp, w1, s1, s2, c1, c2, hp, ef, e1, e2, eb, g1, g2, v]
/-- … and where the power is made. -/
theorem conv_made {H H1 H2 : Heap} {p a1 a2 k K1 K2 : Nat} {kvs2 : List (Int × V)} {d : List Char}
    (hd : ∀ c ∈ d, c.isDigit) (hl : ¬ d.length ≤ 1024) (hz : d.length < 1152921504606846976) (ek : half d.length 1024 = k) (k1 : k < d.length)
    (c1 : ∀ n, K1 ≤ n → call n (rtMod h more alone) H "conv" [.p p, .s (d.take (d.length - k))] = some ([.p a1, .b true], H1))
    (c2 : ∀ n, K2 ≤ n → call n (rtMod h more alone) H1 "conv" [.p p, .s (d.drop (d.length - k))] = some ([.p a2, .b true], H2))
    (hp : H2[p]? = some (.map kvs2)) (e1 : H2[a1]? = some (.big (value (d.take (d.length - k))) false)) (e2 : H2[a2]? = some (.big (value (d.drop (d.length - k))) false))
    (ef : kvs2.lookup (k : Int) = none) (n21 : a1 ≠ a2) :
    ∃ K, ∀ n, K ≤ n → call n (rtMod h more alone) H "conv" [.p p, .s d] =
      some ([.p a1, .b true], ((H2 ++ [V.big (10 ^ k) false, V.big 10 false, V.big k false]).set p (V.map ((k, .p H2.length) :: kvs2))).set a1 (.big (value d) false)) := by
  refine ⟨K1 + K2 + d.length + 100, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up (show 100 ≤ n by omega)
  have c1 : ∀ j, call (n + j) ⟨rt, rtConsts, h, more, alone⟩ H "conv" [.p p, .s (d.take (d.length - k))] = some ([.p a1, .b true], H1) := fun j => c1 _ (by omega)
  have c2 : ∀ j, call (n + j) ⟨rt, rtConsts, h, more, alone⟩ H1 "conv" [.p p, .s (d.drop (d.length - k))] = some ([.p a2, .b true], H2) := fun j => c2 _ (by omega)
  have lp := fun (H : Heap) r j (hj : 30 ≤ j) => half_loop (h := h) (more := more) (alone := alone) (H := H) (r := r) (s := []) d.length d.length 1024 (by omega) (by omega) hz (by omega) (n + j) (by omega)
  simp only [ek, rtMod, loopQ, loopB, Int.cast_ofNat_Int] at lp
  have hs := size_digits hd
  have c : ¬ (d.length : Int) ≤ 1024 := by omega
  have w1 : wrap "int" ((d.length : Int) - k) = ((d.length - k : Nat) : Int) := by rw [wrap_int (by omega) (by omega)]; omega
  have w2 : wrap "int64" (k : Int) = k := wrap_64 (by omega) (by omega)
  have s1 := slice_to hd (show d.length - k ≤ d.length by omega)
  have s2 := slice_from hd (show d.length - k ≤ d.length by omega)
  have lt := fun {a v} (e : H2[a]? = some v) => (List.getElem?_eq_some_iff.1 e).1
  have l1 := lt e1; have l2 := lt e2; have l3 := lt hp
  have np1 : p ≠ a1 := by rintro rfl; rw [hp] at e1; cases e1
  have np2 : p ≠ a2 := by rintro rfl; rw [hp] at e2; cases e2
  have v := value_split (k := k) (d := d) (by omega)
  -- the memory after the power is made, and what is in it
  have q0 : (H2 ++ [V.big (10 ^ k) false, V.big 10 false, V.big (k : Int) false])[p]? = some (.map kvs2) := by rw [List.getElem?_append_left l3]; exact hp
  generalize hG : (H2 ++ [V.big (10 ^ k) false, V.big 10 false, V.big (k : Int) false]).set p (V.map (((k : Int), .p H2.length) :: kvs2)) = G
  have g0 : G[H2.length]? = some (.big (10 ^ k) false) := by rw [← hG]; exact kept get0 (by omega)
  have g1 : G[a1]? = some (.big (value (d.take (d.length - k))) false) := by rw [← hG]; exact kept (by rw [List.getElem?_append_left l1]; exact e1) np1
  have g2 : G[a2]? = some (.big (value (d.drop (d.length - k))) false) := by rw [← hG]; exact kept (by rw [List.getElem?_append_left l2]; exact e2) np2
  have g3 := at_set (w := .big ((value (d.take (d.length - k)) : Int) * 10 ^ k) false) g1
  have g4 := kept (w := .big ((value (d.take (d.length - k)) : Int) * 10 ^ k) false) g2 n21
  rw [call_is at_conv rfl]
  generalize d.length - k = m at *
  digs [builtin, at_conv, hs, c, lp, w1, w2, s1, s2, c1, c2, hp, ef, q0, hG, g0, g1, g2, g3, g4, v, convert]
theorem split_conv : ∀ (L : Nat) {H : Heap} {p kvs} {d : List Char}, d.length ≤ L → H[p]? = some (.map kvs) → Pow H p kvs → (∀ c ∈ d, c.isDigit) → d ≠ [] → d.length < 1152921504606846976 →
    Conv h more alone H p kvs d
  | 0, _, _, _, d, hL, _, _, _, h0, _ => absurd (List.length_eq_zero_iff.1 (by omega)) h0
  | L + 1, H, p, kvs, d, hL, hp, hk, hd, h0, hz => by
    by_cases hl : d.length ≤ 1024
    · exact conv_short hp hk hd h0 hl
    obtain ⟨k0, k1⟩ := half_ok d.length 1024 (by omega) (by omega)
    generalize ek : half d.length 1024 = k at k0 k1
    have ne : ∀ {m}, 0 < m → m < d.length → d.take m ≠ [] ∧ d.drop m ≠ [] := fun a b => ⟨fun e => by have := congrArg List.length e; simp only [List.length_take, List.length_nil] at this; omega,
      fun e => by have := congrArg List.length e; simp only [List.length_drop, List.length_nil] at this; omega⟩
    obtain ⟨H1, a1, kvs1, p1, o1, q1, l1, e1, n1, f1, K1, c1⟩ := split_conv L (H := H) (p := p) (kvs := kvs) (d := d.take (d.length - k)) (by simp; omega) hp hk
      (fun c hc => hd c (List.mem_of_mem_take hc)) (ne (by omega) (by omega)).1 (by simp; omega)
    obtain ⟨H2, a2, kvs2, p2, o2, q2, l2, e2, n2, f2, K2, c2⟩ := split_conv L (H := H1) (p := p) (kvs := kvs1) (d := d.drop (d.length - k)) (by simp; omega) p1 o1
      (fun c hc => hd c (List.mem_of_mem_drop hc)) (ne (by omega) (by omega)).2 (by simp; omega)
    have lt : a1 < H1.length := (List.getElem?_eq_some_iff.1 e1).1
    have np : a1 ≠ p := by rintro rfl; rw [p1] at e1; cases e1
    have e1' := (q2.2.1 a1 lt np).trans e1
    have n21 : a1 ≠ a2 := by omega
    have old : ∀ k v, kvs2.lookup k = some v → v ≠ .p a1 := fun k v e u => by
      rcases f2 k v e with e | ⟨b, lb, rfl⟩
      · exact n1 k v e u
      · cases u; omega
    have fresh : ∀ k v, kvs2.lookup k = some v → kvs.lookup k = some v ∨ ∃ b, H.length ≤ b ∧ v = .p b := fun k v e => by
      rcases f2 k v e with e | ⟨b, lb, rfl⟩
      · exact f1 k v e
      · exact .inr ⟨b, Nat.le_trans q1.1 lb, rfl⟩
    have keep := q1.trans q2
    cases ef : kvs2.lookup (k : Int) with
    | some u =>
      obtain ⟨b, w, rfl, nb, eb⟩ := o2 _ _ ef
      simp only [Int.toNat_natCast] at eb
      obtain ⟨K, hK⟩ := conv_found (h := h) (more := more) (alone := alone) hd hl hz ek k1 c1 c2 p2 e1' e2 ef eb n21
      refine ⟨_, a1, kvs2, kept p2 np, fun k v e => ?_, ⟨by simpa using keep.1, fun i hi hp => ?_, fun i v e c => keep.2.2 i v (calm_set rfl i v e c) c⟩, l1, at_set e1', old, fresh, K, hK⟩
      · obtain ⟨b, w, rfl, nb, eb⟩ := o2 k v e
        exact ⟨b, w, rfl, nb, kept eb fun u => old _ _ e (by rw [u])⟩
      · rw [List.getElem?_set_ne (by omega)]; exact keep.2.1 i hi hp
    | none =>
      obtain ⟨K, hK⟩ := conv_made (h := h) (more := more) (alone := alone) hd hl hz ek k1 c1 c2 p2 e1' e2 ef n21
      have lp : p < H2.length := (List.getElem?_eq_some_iff.1 p2).1
      have la : a1 < H2.length := (List.getElem?_eq_some_iff.1 e1').1
      refine ⟨_, a1, _, kept (at_set (v := .map kvs2) (by rw [List.getElem?_append_left lp]; exact p2)) np, fun k' v e => ?_, ⟨by have := keep.1; simp; omega, fun i hi hp => ?_, fun i v e c => keep.2.2 i v (calm_app rfl i v (calm_set rfl i v (calm_set rfl i v e c) c) c) c⟩, l1,
        at_set (v := .big (value (d.take (d.length - k))) false) (kept (by rw [List.getElem?_append_left la]; exact e1') np.symm), fun k' v e => ?_, fun k' v e => ?_, K, hK⟩
      · rw [List.lookup_cons] at e
        split at e
        · rename_i u; cases e
          refine ⟨_, false, rfl, by omega, kept (kept ?_ (by omega)) (by omega)⟩
          rw [eq_of_beq u, Int.toNat_natCast]; exact get0
        · obtain ⟨b, w, rfl, nb, eb⟩ := o2 k' v e
          exact ⟨b, w, rfl, nb, kept (kept (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 eb).1]; exact eb) nb.symm) fun u => old _ _ e (by rw [u])⟩
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_append_left (by have := keep.1; omega)]; exact keep.2.1 i hi hp
      · rw [List.lookup_cons] at e; split at e
        · cases e; intro u; cases u; omega
        · exact old _ _ e
      · rw [List.lookup_cons] at e; split at e
        · cases e; exact .inr ⟨_, keep.1, rfl⟩
        · exact fresh _ _ e

/-! ## The functions that call it -/

theorem conv_is {H : Heap} {p : Nat} {d : List Char} (hp : H[p]? = some (.map [])) (hd : ∀ c ∈ d, c.isDigit) (h0 : d ≠ []) (hz : d.length < 1152921504606846976) :
    ∃ H' a, Keep p H H' ∧ H.length ≤ a ∧ H'[a]? = some (.big (value d) false) ∧ ∃ K, ∀ n, K ≤ n → call n (rtMod h more alone) H "conv" [.p p, .s d] = some ([.p a, .b true], H') :=
  let ⟨H', a, _, _, _, k, l, e, _, _, c⟩ := split_conv d.length (Nat.le_refl _) hp (by intro k v e; cases e) hd h0 hz
  ⟨H', a, k, l, e, c⟩
theorem keep_new {p : Nat} {H H' : Heap} {v} (k : Keep H.length (H ++ [v]) H') : ∀ i, i < H.length → H'[i]? = H[i]? := fun i hi => by
  rw [k.2.1 i (by simp; omega) (by omega), List.getElem?_append_left hi]
theorem ext_of {H H' : Heap} (l : H.length ≤ H'.length) (k : ∀ i, i < H.length → H'[i]? = H[i]?) (q : ∀ (i : Nat) (v : V), H'[i]? = some v → calm v = false → H[i]? = some v) : Ext H H' := by
  refine ⟨H'.drop H.length, List.ext_getElem? fun i => ?_, List.all_eq_true.2 fun v hv => ?_⟩
  · by_cases c : i < H.length
    · rw [k i c, List.getElem?_append_left c]
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega
  · obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 hv
    rw [List.getElem?_drop] at e
    cases c : calm v
    · have := (List.getElem?_eq_some_iff.1 (q _ _ e c)).1; omega
    · rfl
theorem ext_set {H H' : Heap} {a : Nat} {w} (x : Ext H H') (l : H.length ≤ a) (cw : calm w = true) : Ext H (H'.set a w) := by
  obtain ⟨T, rfl, c⟩ := x
  refine ext_of (by simp) (fun i hi => by rw [List.getElem?_set_ne (by omega), List.getElem?_append_left hi]) fun i v e n => calm_app c i v (calm_set cw i v e n) n
/-- What `bigOfDigits` does with `s`, which is the number `i`. -/
def Digits (h : Nat → List V → Option V) (more : Nat → Nat) (alone : Bool) (H : Heap) (s : List Char) (i : Int) : Prop :=
  ∃ H' a, Ext H H' ∧ H.length ≤ a ∧ H'[a]? = some (.big i false) ∧ ∃ K, ∀ n, K ≤ n → call n (rtMod h more alone) H "bigOfDigits" [.s s] = some ([.p a, .b true], H')
theorem byte_first {H : Heap} {c : Char} {d : List Char} (hc : c.val.toNat ≤ 127) : index H (.s (c :: d)) (.lit 0) = some (.i "byte" c.val.toNat) := by
  have en : String.utf8EncodeChar c = [c.val.toUInt8] := by unfold String.utf8EncodeChar; simp only []; rw [ite_eq_left hc]; rfl
  have t : c.val.toUInt8.toNat = c.val.toNat := by simp only [UInt32.toNat_toUInt8]; omega
  simp [index, nat?, cutAt, en, ← t]
theorem byte_minus {H : Heap} {c : Char} {d : List Char} (hc : c.isDigit) : ∃ b : Int, index H (.s (c :: d)) (.lit 0) = some (.i "byte" b) ∧ ¬ b = 45 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h1 : 48 ≤ c.val.toNat := by have := hc.1; exact this
  have h2 : c.val.toNat ≤ 57 := by have := hc.2; exact this
  exact ⟨_, byte_first (by omega), by omega⟩
theorem digits_is {H : Heap} {d : List Char} (hd : ∀ c ∈ d, c.isDigit) (h0 : d ≠ []) (hz : d.length < 1152921504606846976) : Digits h more alone H d (value d) := by
  have hs := size_digits hd
  by_cases c : (d.length : Int) ≤ 1024
  · refine ⟨_, H.length, ⟨[.big (value d) false], rfl, rfl⟩, Nat.le_refl _, get0, 60, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    have e : signed d = some (value d : Int) := setString_digits (List.all_eq_true.2 hd) h0
    rw [call_is at_bigOfDigits rfl]
    digs [builtin, hs, c, e]
  · obtain ⟨H', a, k, l, e, K, r⟩ := conv_is (h := h) (more := more) (alone := alone) (H := H ++ [V.map []]) (p := H.length) (d := d) get0 hd h0 hz
    refine ⟨H', a, ext_of (by have := k.1; simp at this; omega) (keep_new (p := 0) k) (fun i v e c => calm_app rfl i v (k.2.2 i v e c) c), by simp at l; omega, e, K + 60, fun n hn => ?_⟩
    obtain ⟨n, rfl, hm⟩ := fuel hn
    have r : ∀ j, call (n + j) ⟨rt, rtConsts, h, more, alone⟩ (H ++ [V.map []]) "conv" [.p H.length, .s d] = some ([.p a, .b true], H') := fun j => r _ (hm j)
    have mk : make "map" [] H = some (.p H.length, H ++ [V.map []]) := by rfl
    match d, h0 with
    | x :: d, _ =>
      obtain ⟨b, e1, e2⟩ := byte_minus (H := H) (d := d) (hd x List.mem_cons_self)
      have c' : ¬ (d.length : Int) + 1 ≤ 1024 := by simpa using c
      rw [call_is at_bigOfDigits rfl]
      digs [builtin, hs, c', at_conv, r, mk, e1, e2]
theorem digits_minus {H : Heap} {d : List Char} (hd : ∀ c ∈ d, c.isDigit) (h0 : d ≠ []) (hz : d.length < 1152921504606846975) : Digits h more alone H ('-' :: d) (-(value d : Int)) := by
  have hs : size ('-' :: d) = d.length + 1 := by have := size_digits hd; simp only [size, List.map_cons, List.sum_cons] at this ⊢; rw [this]; rw [show '-'.utf8Size = 1 by decide]; omega
  by_cases c : (d.length : Int) + 1 ≤ 1024
  · refine ⟨_, H.length, ⟨[.big (-(value d : Int)) false], rfl, rfl⟩, Nat.le_refl _, get0, 60, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    have e : signed ('-' :: d) = some (-(value d : Int)) := by simp only [signed, decimal]; rw [ite_eq_left ⟨h0, List.all_eq_true.2 hd⟩]; rfl
    rw [call_is at_bigOfDigits rfl]
    digs [builtin, hs, c, e]
  · obtain ⟨H', a, x, l, e, K, r⟩ := digits_is (h := h) (more := more) (alone := alone) (H := H) hd h0 (by omega)
    have ha := (List.getElem?_eq_some_iff.1 e).1
    refine ⟨H'.set a (.big (-(value d : Int)) false), a, ?_, l, at_set e, K + 60, fun n hn => ?_⟩
    · exact ext_set x l rfl
    obtain ⟨n, rfl, hm⟩ := fuel hn
    have r : ∀ j, call (n + j) ⟨rt, rtConsts, h, more, alone⟩ H "bigOfDigits" [.s d] = some ([.p a, .b true], H') := fun j => r _ (hm j)
    have i0 : index H (.s ('-' :: d)) (.lit 0) = some (.i "byte" 45) := byte_first (c := '-') (by decide)
    have s1 : slice (.s ('-' :: d)) 1 (d.length + 1) = some (.s d) := by
      have z : cutAt (d.length + 1) ('-' :: d) = some ('-' :: d, []) := by
        rw [cutAt, show '-'.utf8Size = 1 by decide, ite_eq_left (by omega), show d.length + 1 - 1 = d.length by omega, cut_digits hd (Nat.le_refl _)]; simp
      have o : cutAt 1 ('-' :: d) = some (['-'], d) := by rw [cutAt, show '-'.utf8Size = 1 by decide, ite_eq_left (by omega), show 0 + 1 - 1 = 0 by omega, cutAt]; rfl
      unfold slice; simp only [z, o, Option.bind_some]; rw [ite_eq_left (by omega)]; rfl
    rw [call_is at_bigOfDigits rfl]
    digs [builtin, hs, c, at_bigOfDigits, r, i0, s1, e, isAt]
theorem natFromString_is {H : Heap} {s : List Char} {m : Nat} (hs : decimal s = some m) (hz : s.length < 1152921504606846976) : Gives (rtMod h more alone) H "NatFromString" [.s s] (natV (natOwned m)) := by
  obtain ⟨a, b, rfl⟩ := decimal_some hs
  obtain ⟨H', c, x, l, e, K, r⟩ := digits_is (h := h) (more := more) (alone := alone) (H := H) (List.all_eq_true.1 b) a hz
  refine ⟨H'.set c (usedN (value s)), ?_, K + 100, fun n hn => ?_⟩
  · exact ext_set x l rfl
  obtain ⟨n, rfl, hm⟩ := fuel hn
  have r : ∀ j, call (n + j) ⟨rt, rtConsts, h, more, alone⟩ H "bigOfDigits" [.s s] = some ([.p c, .b true], H') := fun j => r _ (hm j)
  have o := fun j (hj : 50 ≤ j) => owned (h := h) (more := more) (alone := alone) (n := n + j) (Int.natCast_nonneg (value s)) e (by omega)
  have p : ¬ (value s : Int).sign < 0 := by have := Int.sign_nonneg_iff.2 (Int.natCast_nonneg (value s)); omega
  rw [call_is at_natFromString rfl]
  digs [at_bigOfDigits, at_natOwned, r, e, o, p, typed_nat]
theorem intFromString_is {H : Heap} {s : List Char} {i : Int} (hs : signed s = some i) (hz : s.length < 1152921504606846976) : Gives (rtMod h more alone) H "IntFromString" [.s s] (intV (intOwned i)) := by
  have dg : Digits h more alone H s i := by
    unfold signed at hs; split at hs
    · obtain ⟨m, hs', rfl⟩ := Option.map_eq_some_iff.1 hs
      obtain ⟨a, b, rfl⟩ := decimal_some hs'
      exact digits_minus (List.all_eq_true.1 b) a (by simp at hz; omega)
    · obtain ⟨m, hs', rfl⟩ := Option.map_eq_some_iff.1 hs
      obtain ⟨a, b, rfl⟩ := decimal_some hs'
      exact digits_is (List.all_eq_true.1 b) a hz
  obtain ⟨H', c, x, l, e, K, r⟩ := dg
  refine ⟨H'.set c (usedI i), ?_, K + 100, fun n hn => ?_⟩
  · exact ext_set x l rfl
  obtain ⟨n, rfl, hm⟩ := fuel hn
  have r : ∀ j, call (n + j) ⟨rt, rtConsts, h, more, alone⟩ H "bigOfDigits" [.s s] = some ([.p c, .b true], H') := fun j => r _ (hm j)
  have o := fun j (hj : 60 ≤ j) => intOwned_is (h := h) (more := more) (alone := alone) (n := n + j) e (by omega)
  rw [call_is at_intFromString rfl]
  digs [at_bigOfDigits, at_intOwned, r, e, o, typed_int]
end Leanto.Backend.Go.Rt
