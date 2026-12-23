import Leanto.Backend.Rust.RustRtDigits
/-!
# Reading a number's digits, from the text of num.rs
-/
namespace Leanto.Backend.Rust.Rt
open Correctness.Runtime Correctness.Runtime.Rust Correctness.Runtime.RustNumber Leanto.Verification
set_option maxRecDepth 8000
variable {n : Nat} {al : Nat → V → Bool}

/-- With all the fuel from some on. -/
def Soon (p : Nat → Prop) : Prop := ∃ k, ∀ n, k ≤ n → p n
theorem Soon.of {p : Nat → Prop} (c : Nat) (h : ∀ n, p (n + c)) : Soon p := ⟨c, fun n hn => by have := h (n - c); rwa [show n - c + c = n by omega] at this⟩
theorem Soon.next {p q : Nat → Prop} (h : Soon p) (c : Nat) (f : ∀ n, (∀ m, n ≤ m → p m) → q (n + c)) : Soon q := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + c, fun n hn => ?_⟩
  have := f (n - c) (fun m hm => hk m (by omega))
  rwa [show n - c + c = n by omega] at this
theorem Soon.and {p q : Nat → Prop} (h : Soon p) (h' : Soon q) : Soon fun n => p n ∧ q n := by
  obtain ⟨k, hk⟩ := h; obtain ⟨l, hl⟩ := h'
  exact ⟨max k l, fun n hn => ⟨hk n (by omega), hl n (by omega)⟩⟩

/-! ## Digits -/

def Digits (cs : List Char) : Prop := cs.all Char.isDigit = true
theorem digit_byte {c : Char} (h : c.isDigit = true) : (String.utf8EncodeChar c).map (·.toNat) = [c.toNat] := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc : c.val.toNat ≤ 57 := h.2
  have : c.val.toNat < 128 := by omega
  unfold String.utf8EncodeChar
  simp only [show c.val.toNat ≤ 127 by omega, ite_true, List.map_cons, List.map_nil]
  show [(UInt8.ofNat c.val.toNat).toNat] = [c.val.toNat]
  congr 1; exact Nat.mod_eq_of_lt (by omega)
theorem bytes_digits {cs : List Char} (h : Digits cs) : bytes cs = cs.map Char.toNat := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [Digits, List.all_cons, Bool.and_eq_true] at h
    have := ih h.2
    unfold bytes at *; simp only [List.flatMap_cons, List.map_cons, this, digit_byte h.1]; rfl
theorem bytes_length {cs : List Char} (h : Digits cs) : (bytes cs).length = cs.length := by rw [bytes_digits h]; simp
theorem of_decimal {cs : List Char} {m : Nat} (h : decimal cs = .some m) : cs ≠ [] ∧ Digits cs := by
  unfold decimal at h; split at h
  · assumption
  · cases h
theorem to_decimal {cs : List Char} (h : cs ≠ []) (h' : Digits cs) : decimal cs = .some (RustNumber.value cs) := by
  unfold decimal; rw [ite_eq_left ⟨h, h'⟩]
theorem Digits.take {cs k} (h : Digits cs) : Digits (cs.take k) := List.all_eq_true.2 fun c hc => List.all_eq_true.1 h c (List.mem_of_mem_take hc)
theorem Digits.drop {cs k} (h : Digits cs) : Digits (cs.drop k) := List.all_eq_true.2 fun c hc => List.all_eq_true.1 h c (List.mem_of_mem_drop hc)

/-- The powers, as the function has them. -/
def powsV (ps : List Nat) : V := .vec (ps.map bigU)
theorem lt64 {k : Nat} (h : 1000 * 2 ^ k < 2 ^ 64) : k < 64 := by
  refine Nat.lt_of_not_le fun g => ?_
  have := Nat.pow_le_pow_right (n := 2) (by decide) g; omega
theorem wrap_z {k : Nat} (h : k < 2 ^ 64) : wrap "usize" (k : Int) = k := by simp [wrap, low, size]; omega
theorem shl_is {k : Nat} (h : 1000 * 2 ^ k < 2 ^ 64) : binop "<<" (.i "usize" 1000) (.i "usize" k) = .some (.i "usize" ((1000 * 2 ^ k : Nat) : Int)) := by
  have := lt64 h
  have e : (1000 : Int) * 2 ^ k = ((1000 * 2 ^ k : Nat) : Int) := by simp
  simp only [binop, ite_true, Int.toNat_natCast, e, wrap_z h]
  rw [ite_eq_left (by omega)]
theorem shl_lit {k : Nat} (h : 1000 * 2 ^ k < 2 ^ 64) : binop "<<" (.i "usize" 1000) (.lit k) = .some (.i "usize" ((1000 * 2 ^ k : Nat) : Int)) := by
  have := lt64 h
  have e : (1000 : Int) * 2 ^ k = ((1000 * 2 ^ k : Nat) : Int) := by simp
  simp only [binop, ite_true, Int.toNat_natCast, e, wrap_z h]
  rw [ite_eq_left (by omega)]
theorem z_lt {a b : Nat} : binop "<" (.i "usize" a) (.i "usize" b) = .some (.b (decide (a < b))) := by simp [binop, like, compare]
theorem z_gt {a b : Nat} : binop ">" (.i "usize" a) (.i "usize" b) = .some (.b (decide (b < a))) := by simp [binop, like, compare]
theorem z_le {a b : Nat} : binop "<=" (.i "usize" a) (.i "usize" b) = .some (.b (decide (a ≤ b))) := by simp [binop, like, compare]
theorem z_minus {a b : Nat} (h : b ≤ a) (h' : a < 2 ^ 64) : binop "-" (.i "usize" a) (.i "usize" b) = .some (.i "usize" ((a - b : Nat) : Int)) := by
  have f : fits "usize" ((a - b : Nat) : Int) = true := by rw [fits_z]; simp; omega
  simp [binop, like, num, show (a : Int) - b = ((a - b : Nat) : Int) by omega, f]
theorem z_minus1 {a : Nat} (h : 1 ≤ a) (h' : a < 2 ^ 64) : binop "-" (.i "usize" a) (.lit 1) = .some (.i "usize" ((a - 1 : Nat) : Int)) := by
  have f : fits "usize" ((a - 1 : Nat) : Int) = true := by rw [fits_z]; simp; omega
  have g : fits "usize" 1 = true := rfl
  simp [binop, like, num, show (a : Int) - 1 = ((a - 1 : Nat) : Int) by omega, f, g]
theorem lit_plus {a : Nat} : binop "+" (.lit a) (.lit 1) = .some (.lit ((a + 1 : Nat) : Int)) := by simp [binop, like]
theorem shl_lt {k b : Nat} : binop "<" (.i "usize" (1000 * 2 ^ k)) (.i "usize" b) = .some (.b (decide (1000 * 2 ^ k < b))) := by
  rw [← z_lt]; simp
theorem b_mul {a b : Int} : binop "*" (.big "BigUint" a) (.big "BigUint" b) = .some (.big "BigUint" (a * b)) := by simp [binop, like]
theorem b_plus {a b : Int} : binop "+" (.big "BigUint" a) (.big "BigUint" b) = .some (.big "BigUint" (a + b)) := by simp [binop, like]
theorem num_1 : num "usize" 1 = .some (.i "usize" 1) := rfl
theorem num_1000 : num "usize" 1000 = .some (.i "usize" 1000) := rfl
theorem z_gt1000 {a : Nat} : binop ">" (.i "usize" a) (.i "usize" 1000) = .some (.b (decide (1000 < a))) := z_gt (b := 1000)
theorem z_le1000 {a : Nat} : binop "<=" (.i "usize" a) (.i "usize" 1000) = .some (.b (decide (a ≤ 1000))) := z_le (b := 1000)
theorem s_len {M : Mod} {cs : List Char} (h : Digits cs) : meth (n + 1) M (.s cs) "len" "" [] = .some (.i "usize" cs.length) := by
  rw [m_s (by decide)]; simp [higher, method, bytes_length h, usize]
theorem v_len {M : Mod} {ps : List Nat} : meth (n + 1) M (powsV ps) "len" "" [] = .some (.i "usize" ps.length) := by
  rw [powsV, m_vec (by decide)]; simp [higher, method, usize]
theorem ask_s {m ty es cs ρ} : ask n (rtMod al) m ty es (.s cs) ρ = (evs n (rtMod al) ρ es).bind fun (vs, ρ) => out (meth n (rtMod al) (.s cs) m ty vs) ρ := rfl
theorem ask_pows {m ty es ps ρ} : ask n (rtMod al) m ty es (powsV ps) ρ = (evs n (rtMod al) ρ es).bind fun (vs, ρ) => out (meth n (rtMod al) (powsV ps) m ty vs) ρ := rfl

macro "digits" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| ints [num_1000, z_gt1000, z_le1000, $ts,*])
/-! ## `parse_decimal` -/

def growQ : E := .bin "<" (.bin "<<" (.path "DIGITS_DIRECT") (.method (.path "pows") "len" "" [])) (.method (.path "d") "len" "" [])
def growB : E := .block [.letE (.bind "last") (.un "&" (.index (.path "pows") (.bin "-" (.method (.path "pows") "len" "" []) (.int 1 "")))),
  .letE (.bind "next") (.bin "*" (.path "last") (.path "last")), .method (.path "pows") "push" "" [.path "next"]] Option.none
def growEnv (d : List Char) (ps : List Nat) : Env := [("pows", powsV ps), ("d", .s d)]
theorem growQ_is {d : List Char} {ps : List Nat} (hd : Digits d) (h : 1000 * 2 ^ ps.length < 2 ^ 64) :
    ev (n + 12) (rtMod al) (growEnv d ps) growQ = .some (.v (.b (decide (1000 * 2 ^ ps.length < d.length))) (growEnv d ps)) := by
  unfold growQ growEnv
  digits [ask_s, ask_pows, s_len hd, v_len, usize, bytes_length hd, shl_is h, shl_lt]
theorem growB_is {d : List Char} {ps : List Nat} (h0 : 0 < ps.length) (h : ps.length < 2 ^ 64) :
    ev (n + 20) (rtMod al) (growEnv d ps) growB = .some (.v .unit (growEnv d (ps ++ [ps.getLastD 0 * ps.getLastD 0]))) := by
  unfold growB growEnv
  have e : ps[ps.length - 1]? = .some (ps.getLastD 0) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have at_ : ∀ {ρ : Env} {n}, ρ.lookup "pows" = .some (.vec (ps.map bigU)) → ev (n + 6) (rtMod al) ρ (.index (.path "pows") (.bin "-" (.method (.path "pows") "len" "" []) (.int 1 ""))) = out ((nat? (.i "usize" ((ps.length - 1 : Nat) : Int))).bind ((ps.map bigU)[·]?)) ρ := by
    intro ρ n hp
    rw [ev_index (v := .vec (ps.map bigU)) (xs := ps.map bigU) (by simp) (by rw [ev_path, hp]) (by simp [load, whole, typeOf])]
    digits [hp, z_minus1 h0 h, usize]
  digits [at_, ask_pows, v_len, z_minus1 h0 h, powsV, usize, nat?, List.getElem?_map, e, b_mul, big_mul, like, num_1, store, put, assign, change, changing]
theorem grow_is {d : List Char} (hd : Digits d) (hl : d.length < 2 ^ 63) (ps : List Nat) (h0 : 0 < ps.length) (h : 1000 * 2 ^ ps.length < 2 ^ 64) :
    Soon fun n => loop n (rtMod al) (growEnv d ps) growQ growB = .some (.v .unit (growEnv d (grow d.length ps))) := by
  fun_induction grow d.length ps with
  | case1 ps h' last ih =>
    rw [Nat.shiftLeft_eq] at h'
    have h' : 1000 * 2 ^ ps.length < d.length := h'
    refine (ih (by simp) (by simp [Nat.pow_succ]; omega)).next 21 fun n hn => ?_
    rw [loop1, growQ_is hd h, next_v, decide_eq_true h', branch_true, growB_is h0 (by have := lt64 h; omega), next_v]
    exact hn _ (by omega)
  | case2 ps h' =>
    rw [Nat.shiftLeft_eq] at h'
    have h' : ¬ 1000 * 2 ^ ps.length < d.length := h'
    refine .of 21 fun n => ?_
    rw [loop1, growQ_is hd h, next_v, decide_eq_false h', branch_false]
theorem s_BigU10 : app (n + 1) (rtMod al) (.fn "BigUint::from") [.i "u32" 10] = .some (.big "BigUint" 10) := s_BigU (k := 10)
theorem num_10 : num "u32" 10 = .some (.i "u32" 10) := rfl
theorem wrap_1000 : wrap "u32" 1000 = 1000 := rfl
set_option exponentiation.threshold 2000 in
theorem pow_1000 : meth (n + 1) (rtMod al) (.big "BigUint" 10) "pow" "" [.i "u32" 1000] = .some (bigU (10 ^ DIRECT)) := by
  rw [m_big (by decide)]; simp only [higher, method, bigU, DIRECT]
  simp

/-! `go`: the largest half -/
def halfQ : E := .bin "<" (.bin "<<" (.path "DIGITS_DIRECT") (.bin "+" (.path "k") (.int 1 ""))) (.method (.path "d") "len" "" [])
def halfB : E := .block [.set (.path "k") (.bin "+" (.path "k") (.int 1 ""))] Option.none
def halfEnv (d : List Char) (ps : List Nat) (k : Nat) : Env := [("k", .lit k), ("pows", powsV ps), ("d", .s d)]
theorem halfQ_is {d : List Char} {ps : List Nat} {k : Nat} (hd : Digits d) (h : 1000 * 2 ^ (k + 1) < 2 ^ 64) :
    ev (n + 12) (rtMod al) (halfEnv d ps k) halfQ = .some (.v (.b (decide (1000 * 2 ^ (k + 1) < d.length))) (halfEnv d ps k)) := by
  unfold halfQ halfEnv
  have a : binop "+" (.lit k) (.lit 1) = .some (.lit ((k + 1 : Nat) : Int)) := lit_plus
  have b := shl_lit h
  have c := shl_lt (k := k + 1) (b := d.length)
  simp at b c
  digits [ask_s, usize, bytes_length hd, a, b, c]
theorem halfB_is {d : List Char} {ps : List Nat} {k : Nat} :
    ev (n + 20) (rtMod al) (halfEnv d ps k) halfB = .some (.v .unit (halfEnv d ps (k + 1))) := by
  unfold halfB halfEnv
  have a : binop "+" (.lit k) (.lit 1) = .some (.lit ((k + 1 : Nat) : Int)) := lit_plus
  have s : ∀ {n}, ev (n + 10) (rtMod al) [("k", .lit k), ("pows", powsV ps), ("d", .s d)] (.set (.path "k") (.bin "+" (.path "k") (.int 1 ""))) = .some (.v .unit [("k", .lit ((k + 1 : Nat) : Int)), ("pows", powsV ps), ("d", .s d)]) := by
    intro n
    rw [ev_set (x := "k") (p := []) (w := .lit ((k + 1 : Nat) : Int)) (ρ' := [("k", .lit k), ("pows", powsV ps), ("d", .s d)]) (by simp [place, spot, List.lookup]) (by simp) (by digits [a])]
    simp [store, List.lookup, put, assign]
  digits [s]
theorem half_is {d : List Char} (hd : Digits d) (hl : d.length < 2 ^ 63) (ps : List Nat) (k : Nat) (h : 1000 * 2 ^ (k + 1) < 2 ^ 64) :
    Soon fun n => loop n (rtMod al) (halfEnv d ps k) halfQ halfB = .some (.v .unit (halfEnv d ps (half d.length k))) := by
  fun_induction half d.length k with
  | case1 k h' ih =>
    rw [Nat.shiftLeft_eq] at h'
    have h' : 1000 * 2 ^ (k + 1) < d.length := h'
    refine (ih (by rw [Nat.pow_succ]; omega)).next 21 fun n hn => ?_
    rw [loop1, halfQ_is hd h, next_v, decide_eq_true h', branch_true, halfB_is, next_v]
    exact hn _ (by omega)
  | case2 k h' =>
    rw [Nat.shiftLeft_eq] at h'
    have h' : ¬ 1000 * 2 ^ (k + 1) < d.length := h'
    refine .of 21 fun n => ?_
    rw [loop1, halfQ_is hd h, next_v, decide_eq_false h', branch_false]
/-! `go` itself -/
theorem s_parse {cs : List Char} (h : cs ≠ []) (h' : Digits cs) : app (n + 1) (rtMod al) (.fn "BigUint::parse_bytes") [.s cs, .lit 10] = .some (.some (bigU (RustNumber.value cs))) := by
  rw [app_static (by decide) rfl]; simp [static, to_decimal h h', bigU]
theorem digit_small {cs : List Char} (h : Digits cs) : ∀ c ∈ cs, c.toNat < 128 := fun c hc => by
  have := List.all_eq_true.1 h c hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  have : c.val.toNat ≤ 57 := this.2
  show c.val.toNat < 128; omega
theorem s_split {M : Mod} {cs : List Char} {k : Nat} (h : Digits cs) (hk : k ≤ cs.length) : meth (n + 1) M (.s cs) "split_at" "" [.i "usize" k] = .some (.tup [.s (cs.take k), .s (cs.drop k)]) := by
  have a : cs.all (·.toNat < 128) = true := List.all_eq_true.2 fun c hc => by simpa using digit_small h c hc
  rw [m_s (by decide)]; simp only [higher, method]
  simp [a, hk]
theorem go_direct {d : List Char} {ps : List Nat} (hd : Digits d) (h0 : d ≠ []) (h : d.length ≤ 1000) :
    call (n + 40) (rtMod al) "go" [.s d, powsV ps] = .some (bigU (RustNumber.value d)) := by
  start_ "go"
  digits [ask_s, usize, bytes_length hd, h, s_parse h0 hd]
theorem go_step {d : List Char} {ps : List Nat} {k hi p lo : Nat} (hd : Digits d) (hl : d.length < 2 ^ 63) (h : ¬ d.length ≤ 1000) (hk : 1000 * 2 ^ k < d.length) (e : ps[k]? = .some p)
    (h1 : ∀ m, n ≤ m → loop m (rtMod al) (halfEnv d ps 0) halfQ halfB = .some (.v .unit (halfEnv d ps k)))
    (h2 : ∀ m, n ≤ m → call m (rtMod al) "go" [.s (d.take (d.length - 1000 * 2 ^ k)), powsV ps] = .some (bigU hi))
    (h3 : ∀ m, n ≤ m → call m (rtMod al) "go" [.s (d.drop (d.length - 1000 * 2 ^ k)), powsV ps] = .some (bigU lo)) :
    call (n + 60) (rtMod al) "go" [.s d, powsV ps] = .some (bigU (hi * p + lo)) := by
  have app_go : ∀ {m : Nat} {v}, app (m + 1) (rtMod al) (.fn "go") [v, powsV ps] = call m (rtMod al) "go" [v, powsV ps] := app_call (by decide) rfl
  have at_ : ∀ {ρ : Env} {n}, ρ.lookup "pows" = .some (powsV ps) → ρ.lookup "k" = .some (.lit k) → ev (n + 6) (rtMod al) ρ (.index (.path "pows") (.path "k")) = .some (.v (bigU p) ρ) := by
    intro ρ n hp hk
    rw [ev_index (v := powsV ps) (xs := ps.map bigU) (by simp) (by rw [ev_path, hp]) (by simp [load, whole, typeOf, powsV])]
    digits [hk, nat?, e]
  have a := shl_lit (k := k) (by omega)
  have b := z_minus (a := d.length) (b := 1000 * 2 ^ k) (by omega) (by omega)
  have c : (∀ x ∈ d, x.toNat < 128) = True := eq_true (digit_small hd)
  have c' : d.length - 1000 * 2 ^ k ≤ d.length := Nat.sub_le _ _
  simp at a b
  start_ "go"
  unfold halfEnv halfQ halfB at h1
  simp only [Int.ofNat_zero] at h1
  digits [ask_s, usize, bytes_length hd, h, ev_while, h1, app_go, h2, h3, at_, b_mul, b_plus, a, b, c, c', bigU]
theorem go_is {ps : List Nat} (hp : Pows ps) (d : List Char) (hd : Digits d) (h0 : d ≠ []) (hl : d.length < 2 ^ 63) (h : d.length ≤ DIRECT * 2 ^ ps.length) :
    Soon fun n => call n (rtMod al) "go" [.s d, powsV ps] = (RustNumber.go ps d).map bigU := by
  fun_induction RustNumber.go ps d with
  | case1 d h' => exact .of 40 fun n => go_direct hd h0 h'
  | case2 d h' k h1 at_ hi p lo e1 e2 e3 ih1 ih2 =>
    have hk : k < ps.length := by
      by_cases hk : k < ps.length
      · exact hk
      · rw [List.getElem?_eq_none (by omega)] at e2; cases e2
    have hat : at_ = d.length - 1000 * 2 ^ k := by simp only [at_, DIRECT, Nat.shiftLeft_eq]
    simp only [DIRECT] at *
    have := Nat.two_pow_pos k
    clear_value at_
    have l1 : (d.take at_).length = at_ := by rw [List.length_take]; omega
    have l2 : (d.drop at_).length = 1000 * 2 ^ k := by rw [List.length_drop]; omega
    have a1 := ih1 hd.take (by intro e; rw [e] at l1; simp at l1; omega) (by omega) (by omega)
    have a2 := ih2 hd.drop (by intro e; rw [e] at l2; simp at l2; omega) (by omega) (by omega)
    rw [e3] at a1; rw [e1] at a2
    subst hat
    exact ((half_is hd hl ps 0 (by omega)).and (a1.and a2)).next 60 fun n hn => go_step hd hl h' h1 e2 (fun m hm => (hn m hm).1) (fun m hm => (hn m hm).2.1) (fun m hm => (hn m hm).2.2)
  | case3 d h' k h1 at_ hn ih1 ih2 =>
    exfalso
    have g := go_ok hp d h
    rw [RustNumber.go, dite_eq_right h'] at g
    simp only [] at g
    split at g
    · rename_i e1 e2 e3; exact hn _ _ _ e1 e2 e3
    · cases g
set_option exponentiation.threshold 2000 in
theorem parse_step {d : List Char} {ps : List Nat} {r : Nat}
    (h1 : ∀ m, n ≤ m → loop m (rtMod al) (growEnv d [10 ^ DIRECT]) growQ growB = .some (.v .unit (growEnv d ps)))
    (h2 : ∀ m, n ≤ m → call m (rtMod al) "go" [.s d, powsV ps] = .some (bigU r)) :
    call (n + 40) (rtMod al) "parse_decimal" [.s d] = .some (bigU r) := by
  have app_go : ∀ {m : Nat} {v}, app (m + 1) (rtMod al) (.fn "go") [v, powsV ps] = call m (rtMod al) "go" [v, powsV ps] := app_call (by decide) rfl
  have fold : V.vec [bigU (10 ^ DIRECT)] = powsV [10 ^ DIRECT] := rfl
  start_ "parse_decimal"
  unfold growEnv growQ growB at h1
  simp only [← fold] at h1
  simp [bigU, DIRECT] at h1
  digits [ev_while, num_10, s_BigU10, wrap_1000, h1, app_go, h2]
theorem parse_is (d : List Char) (hd : Digits d) (h0 : d ≠ []) (hl : d.length < 2 ^ 63) :
    Soon fun n => call n (rtMod al) "parse_decimal" [.s d] = .some (bigU (RustNumber.value d)) := by
  have h : Pows [10 ^ DIRECT] := by
    refine ⟨by simp, fun k hk => ?_⟩
    have : k = 0 := by simpa using hk
    subst this; simp
  obtain ⟨a, b⟩ := grow_ok d.length _ h
  have g := go_is (al := al) a d hd h0 hl b
  rw [go_ok a d b] at g
  exact ((grow_is hd hl _ (by simp) (by simp)).and g).next 40 fun n hn => parse_step (fun m hm => (hn m hm).1) (fun m hm => (hn m hm).2)

/-! ## `parse` -/

theorem p_u64 {M : Mod} {cs : List Char} {m : Nat} (h : decimal cs = .some m) : meth (n + 1) M (.s cs) "parse" "u64" [] = .some (if m < 2 ^ 64 then .ok (.i "u64" m) else .err) := by
  rw [m_s (by decide)]; simp only [higher, method]; simp [parse, h]
  by_cases g : m < 18446744073709551616 <;> simp [g] <;> omega
theorem p_big {M : Mod} {cs : List Char} {m : Nat} (h : decimal cs = .some m) : meth (n + 1) M (.s cs) "parse" "BigUint" [] = .some (.ok (bigU m)) := by
  rw [m_s (by decide)]; simp only [higher, method]; simp [parse, h, bigU]
theorem digit_i {c : Char} (h : c.isDigit = true) : (48 : Int) ≤ c.toNat ∧ (c.toNat : Int) ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have a : 48 ≤ c.val.toNat := h.1
  have b : c.val.toNat ≤ 57 := h.2
  constructor <;> (show (_ : Int) ≤ _; simp only [Char.toNat]; omega)
theorem all_digits {ρ : Env} {cs : List Char} (h : Digits cs) :
    ∀ n, cs.length + 6 ≤ n → all n (rtMod al) (.clo ["b"] (.method (.path "b") "is_ascii_digit" "" []) ρ) (cs.map fun c => .i "u8" c.toNat) = .some (.b true) := by
  induction cs with
  | nil => intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rw [List.map_nil, all]
  | cons c cs ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp only [Digits, List.all_cons, Bool.and_eq_true] at h
    have t : app (m + 5) (rtMod al) (.clo ["b"] (.method (.path "b") "is_ascii_digit" "" []) ρ) [.i "u8" c.toNat] = .some (.b true) := by
      have := digit_i h.1
      steps [this.1, this.2]
    rw [List.map_cons, all, t]
    exact ih h.2 _ (by simp at hn; omega)
theorem nat_str (al) {cs : List Char} {m : Nat} (h : decimal cs = .some m) (hl : cs.length < 2 ^ 63) :
    Soon fun n => call n (rtMod al) "FromStr for Nat::from_str" [.s cs] = .some (.ok (natV (.ofBig m))) := by
  obtain ⟨h0, hd⟩ := of_decimal h
  have e : RustNumber.value cs = m := RustNumber.value_of h
  have g := parse_is (al := al) cs hd h0 hl
  rw [e] at g
  refine g.next (cs.length + 60) fun n hn => ?_
  have app_p : ∀ {k}, n ≤ k → app (k + 1) (rtMod al) (.fn "parse_decimal") [.s cs] = .some (bigU m) := fun {k} hk => (app_call (by decide) rfl).trans (hn k hk)
  have app_p : ∀ {k}, app (n + cs.length + (k + 1)) (rtMod al) (.fn "parse_decimal") [.s cs] = .some (bigU m) := fun {k} => app_p (k := n + cs.length + k) (by omega)
  have dig : ∀ {k ρ}, all (n + cs.length + (k + 6)) (rtMod al) (.clo ["b"] (.method (.path "b") "is_ascii_digit" "" []) ρ) (cs.map ((fun n : Nat => V.i "u8" n) ∘ Char.toNat)) = .some (.b true) := fun {k ρ} => all_digits hd _ (by omega)
  rw [show n + (cs.length + 60) = n + cs.length + 60 by omega]
  start_ "FromStr for Nat::from_str"
  by_cases h64 : m < 2 ^ 64
  · have h64' : (m : Int) < 18446744073709551616 := by omega
    digits [parse, h, h64, h64', N.ofBig, HostRust.bigUToU64, ask_s]
    rfl
  · have h64' : ¬ (m : Int) < 18446744073709551616 := by omega
    by_cases l : 1000 < cs.length
    · digits [parse, h, h64', ask_s, usize, bytes_length hd, bytes_digits hd, l, dig, app_p]
    · digits [parse, h, h64', ask_s, usize, bytes_length hd, l]
theorem m_nat_parse {cs : List Char} : meth (n + 1) (rtMod al) (.s cs) "parse" "Nat" [] = call n (rtMod al) "FromStr for Nat::from_str" [.s cs] := by rw [meth]; rfl
theorem m_int_parse {cs : List Char} : meth (n + 1) (rtMod al) (.s cs) "parse" "Int" [] = call n (rtMod al) "FromStr for Int::from_str" [.s cs] := by rw [meth]; rfl
theorem ok_expect {M : Mod} {v w : V} : meth (n + 1) M (.ok v) "expect" "" [w] = .some v := by rw [m_ok (by decide)]; simp [higher, method]
theorem lit_nat {cs : List Char} {m : Nat} (h : decimal cs = .some m) (hl : cs.length < 2 ^ 63) :
    Soon fun n => call n (rtMod al) "Nat::lit" [.s cs] = .some (natV (.ofBig m)) := by
  refine (nat_str al h hl).next 20 fun n hn => ?_
  start_ "Nat::lit"
  rw [ev_block, seq_end, ev_meth (.inl rfl), ev_meth (.inl rfl), ev_path]
  simp only [List.zip, List.zipWith, List.reverse_cons, List.reverse_nil, List.nil_append, List.lookup, beq_self_eq_true, next_v, ask_s, evs0, Option.bind_some, m_nat_parse, hn _ (Nat.le_add_right _ _), out_some]
  rw [ask_is (by simp), evs1, ev_str, also_v, evs0]
  simp only [Option.map_some, Option.bind_some, ok_expect, out_some]
  rfl

/-! With a sign. -/
theorem no_minus {cs : List Char} (h : ∀ ds, cs ≠ '-' :: ds) : strip '-' cs = .none := by
  cases cs with
  | nil => rfl
  | cons c cs => exact ite_eq_right fun e : c = '-' => h cs (by rw [e])
theorem minus_is {i : Int} : minus (bigZ i) = .some (bigZ (-i)) := rfl
theorem s_iof_big' (b : Int) : app (n + 31) (rtMod al) (.fn "Int::of_big") [.big "BigInt" b] = .some (intV (.ofBig b)) := s_iof_big b
theorem a_minus {cs : List Char} : strip '-' ('-' :: cs) = .some (.s cs) := rfl
theorem int_str (al) {cs : List Char} {i : Int} (h : signed cs = .some i) (hl : cs.length < 2 ^ 63) :
    Soon fun n => call n (rtMod al) "FromStr for Int::from_str" [.s cs] = .some (.ok (intV (.ofBig i))) := by
  obtain ⟨neg, ds, m, hm, e, hi, hs⟩ : ∃ (neg : Bool) (ds : List Char) (m : Nat), decimal ds = .some m ∧ ds.length ≤ cs.length ∧ i = (if neg then -(m : Int) else m) ∧
      (if neg then cs = '-' :: ds else cs = ds ∧ ∀ ds, cs ≠ '-' :: ds) := by
    unfold signed at h; split at h
    · rename_i ds
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨true, ds, m, hm, by simp, rfl, rfl⟩
    · rename_i hn
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨false, cs, m, hm, Nat.le_refl _, rfl, rfl, fun ds e => hn ds e⟩
  obtain ⟨h0, hd⟩ := of_decimal hm
  have g := parse_is (al := al) ds hd h0 (by omega)
  rw [RustNumber.value_of hm] at g
  refine g.next (cs.length + 60) fun n hn => ?_
  have app_p : ∀ {k}, app (n + cs.length + (k + 1)) (rtMod al) (.fn "parse_decimal") [.s ds] = .some (bigU m) := fun {k} => (app_call (by decide) rfl).trans (hn (n + cs.length + k) (by omega))
  have dig : ∀ {k ρ}, all (n + cs.length + (k + 6)) (rtMod al) (.clo ["b"] (.method (.path "b") "is_ascii_digit" "" []) ρ) (ds.map ((fun n : Nat => V.i "u8" n) ∘ Char.toNat)) = .some (.b true) := fun {k ρ} => all_digits hd _ (by omega)
  rw [show n + (cs.length + 60) = n + cs.length + 60 by omega]
  start_ "FromStr for Int::from_str"
  have c0 : Char.ofNat 45 = '-' := rfl
  by_cases h64 : HostRust.I64 i
  · digits [parse, h, h64, Z.ofBig, HostRust.bigToI64, ask_s]
    rfl
  · by_cases l : 1000 < ds.length
    · cases neg
      · obtain ⟨rfl, hs⟩ := hs
        subst hi
        simp only [Bool.false_eq_true, ite_false] at h h64
        have no := no_minus hs
        digits [no, parse, h, h64, ask_s, c0, s_iof_big', usize, bytes_length hd, bytes_digits hd, l, dig, app_p]
      · subst hs; subst hi
        simp only [ite_true] at h h64
        simp only [List.length_cons] at app_p dig
        digits [parse, h, h64, ask_s, c0, a_minus, minus_is, s_iof_big', usize, bytes_length hd, bytes_digits hd, l, dig, app_p]
    · cases neg
      · obtain ⟨rfl, hs⟩ := hs
        subst hi
        simp only [Bool.false_eq_true, ite_false] at h h64
        have no := no_minus hs
        digits [no, parse, h, h64, ask_s, c0, s_iof_big', usize, bytes_length hd, bytes_digits hd, l]
      · subst hs; subst hi
        simp only [ite_true] at h h64
        digits [parse, h, h64, ask_s, c0, a_minus, minus_is, s_iof_big', usize, bytes_length hd, bytes_digits hd, l]
theorem lit_int {cs : List Char} {i : Int} (h : signed cs = .some i) (hl : cs.length < 2 ^ 63) :
    Soon fun n => call n (rtMod al) "Int::lit" [.s cs] = .some (intV (.ofBig i)) := by
  refine (int_str al h hl).next 20 fun n hn => ?_
  start_ "Int::lit"
  rw [ev_block, seq_end, ev_meth (.inl rfl), ev_meth (.inl rfl), ev_path]
  simp only [List.zip, List.zipWith, List.reverse_cons, List.reverse_nil, List.nil_append, List.lookup, beq_self_eq_true, next_v, ask_s, evs0, Option.bind_some, m_int_parse, hn _ (Nat.le_add_right _ _), out_some]
  rw [ask_is (by simp), evs1, ev_str, also_v, evs0]
  simp only [Option.map_some, Option.bind_some, ok_expect, out_some]
  rfl
end Leanto.Backend.Rust.Rt
