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

/-! ## Numbers of the type `usize` -/

theorem wrap_z {k : Nat} (h : k < 2 ^ 64) : wrap "usize" (k : Int) = k := by simp [wrap, low, size]; omega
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
theorem num_1 : num "usize" 1 = .some (.i "usize" 1) := rfl
macro "digits" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| ints [$ts,*])

/-! ## `parse` -/

theorem ask_s {m ty es cs ρ} : ask n (rtMod al) m ty es (.s cs) ρ = (evs n (rtMod al) ρ es).bind fun (vs, ρ) => out (meth n (rtMod al) (.s cs) m ty vs) ρ := rfl
theorem p_u64 {M : Mod} {cs : List Char} {m : Nat} (h : decimal cs = .some m) : meth (n + 1) M (.s cs) "parse" "u64" [] = .some (if m < 2 ^ 64 then .ok (.i "u64" m) else .err) := by
  rw [m_s (by decide)]; simp only [higher, method]; simp [parse, h]
  by_cases g : m < 18446744073709551616 <;> simp [g] <;> omega
theorem p_big {M : Mod} {cs : List Char} {m : Nat} (h : decimal cs = .some m) : meth (n + 1) M (.s cs) "parse" "BigUint" [] = .some (.ok (bigU m)) := by
  rw [m_s (by decide)]; simp only [higher, method]; simp [parse, h, bigU]
theorem nat_str {cs : List Char} {m : Nat} (h : decimal cs = .some m) :
    call (n + 60) (rtMod al) "FromStr for Nat::from_str" [.s cs] = .some (.ok (natV (.ofBig m))) := by
  start_ "FromStr for Nat::from_str"
  by_cases h64 : m < 2 ^ 64
  · have h64' : (m : Int) < 18446744073709551616 := by omega
    digits [parse, h, h64, h64', N.ofBig, HostRust.bigUToU64, ask_s]
    rfl
  · have h64' : ¬ (m : Int) < 18446744073709551616 := by omega
    digits [parse, h, h64', ask_s]
theorem m_nat_parse {cs : List Char} : meth (n + 1) (rtMod al) (.s cs) "parse" "Nat" [] = call n (rtMod al) "FromStr for Nat::from_str" [.s cs] := by rw [meth]; rfl
theorem m_int_parse {cs : List Char} : meth (n + 1) (rtMod al) (.s cs) "parse" "Int" [] = call n (rtMod al) "FromStr for Int::from_str" [.s cs] := by rw [meth]; rfl
theorem ok_expect {M : Mod} {v w : V} : meth (n + 1) M (.ok v) "expect" "" [w] = .some v := by rw [m_ok (by decide)]; simp [higher, method]
theorem lit_nat {cs : List Char} {m : Nat} (h : decimal cs = .some m) :
    call (n + 90) (rtMod al) "Nat::lit" [.s cs] = .some (natV (.ofBig m)) := by
  start_ "Nat::lit"
  digits [ask_s, m_nat_parse, nat_str h, ok_expect]

/-! With a sign. -/
theorem s_iof_big' (b : Int) : app (n + 31) (rtMod al) (.fn "Int::of_big") [.big "BigInt" b] = .some (intV (.ofBig b)) := s_iof_big b
theorem int_str {cs : List Char} {i : Int} (h : signed cs = .some i) :
    call (n + 60) (rtMod al) "FromStr for Int::from_str" [.s cs] = .some (.ok (intV (.ofBig i))) := by
  start_ "FromStr for Int::from_str"
  by_cases h64 : HostRust.I64 i
  · digits [parse, h, h64, Z.ofBig, HostRust.bigToI64, ask_s]
    rfl
  · digits [parse, h, h64, ask_s, s_iof_big']
theorem lit_int {cs : List Char} {i : Int} (h : signed cs = .some i) :
    call (n + 90) (rtMod al) "Int::lit" [.s cs] = .some (intV (.ofBig i)) := by
  start_ "Int::lit"
  digits [ask_s, m_int_parse, int_str h, ok_expect]
end Leanto.Backend.Rust.Rt
