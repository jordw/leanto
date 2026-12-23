import Leanto.Backend.Rust.RustRtStep
/-!
# `Nat`, from the text of num.rs

Each function that was read gives what its copy in Rust.lean gives, which is proved there to be Lean's.
-/
namespace Leanto.Backend.Rust.Rt
open Correctness.Runtime.Rust
set_option maxRecDepth 8000

/-- How the runtime has a number. -/
def natV : N → V
  | .small n => .o "Nat" [("0", .o "N::Small" [("0", .i "u64" n)])]
  | .big n => .o "Nat" [("0", .o "N::Big" [("0", .big "BigUint" n)])]
def bigU (n : Nat) : V := .big "BigUint" n
variable {n : Nat} {al : Nat → V → Bool}
/-! Names that the files don't have: constructors, and Rust's own. -/
section
variable {v w : V}
theorem s_Nat : app (n + 1) (rtMod al) (.fn "Nat") [v] = .some (.o "Nat" [("0", v)]) := app_static (by decide) rfl
theorem s_Small {k} : app (n + 1) (rtMod al) (.fn "N::Small") [.i "u64" k] = .some (.o "N::Small" [("0", .i "u64" k)]) := app_static (by decide) rfl
theorem s_Small0 : app (n + 1) (rtMod al) (.fn "N::Small") [.lit 0] = .some (.o "N::Small" [("0", .i "u64" 0)]) := app_static (by decide) rfl
theorem s_Big : app (n + 1) (rtMod al) (.fn "N::Big") [v] = .some (.o "N::Big" [("0", v)]) := app_static (by decide) rfl
theorem s_Some : app (n + 1) (rtMod al) (.fn "Some") [v] = .some (.some v) := app_static (by decide) rfl
theorem s_Ok : app (n + 1) (rtMod al) (.fn "Ok") [v] = .some (.ok v) := app_static (by decide) rfl
theorem s_Arc : app (n + 1) (rtMod al) (.fn "Arc::new") [v] = .some v := app_static (by decide) rfl
theorem s_BigU {t} {k : Nat} : app (n + 1) (rtMod al) (.fn "BigUint::from") [.i t k] = .some (bigU k) := by
  rw [app_static (by decide) rfl]; simp [static, bigU]
end
theorem rtMod_consts : (rtMod al).consts = rtConsts := rfl
/-- Where a function of the files is. -/
macro "in_ " f:str : term => `(run_is (g := rust_rt_function $f) rfl rfl)
/-- Run the body of the function `f`. -/
macro "start_ " f:str : tactic => `(tactic| rw [call1, run_is (g := rust_rt_function $f) rfl rfl])
macro "nums" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| steps [rtMod_consts, rtConsts, HostRust.bigUToU64, s_Nat, s_Small, s_Small0, s_Big, s_Some, s_Ok, s_Arc, s_BigU, natV, bigU, $ts,*])

/-! What a number is, where only that it is one matters. -/
theorem typeOf_nat {a} : typeOf (natV a) = "Nat" := by cases a <;> rfl
theorem not_mut {a x p} : natV a = .mut x p → False := by cases a <;> (intro h; cases h)
theorem load_nat {ρ a} : load ρ (natV a) = .some (natV a) := by cases a <;> rfl
theorem ask_nat {m ty es a ρ} : ask n (rtMod al) m ty es (natV a) ρ = (evs n (rtMod al) ρ es).bind fun (vs, ρ) => out (meth n (rtMod al) (natV a) m ty vs) ρ := by cases a <;> rfl
theorem get_small {k} : get (natV (.small k)) ["0"] = .some (.o "N::Small" [("0", .i "u64" k)]) := by simp [natV, get, List.lookup]
theorem get_big {k} : get (natV (.big k)) ["0"] = .some (.o "N::Big" [("0", bigU k)]) := by simp [natV, get, List.lookup, bigU]

theorem of_big_is (b : Nat) : call (n + 30) (rtMod al) "Nat::of_big" [bigU b] = .some (natV (.ofBig b)) := by
  start_ "Nat::of_big"
  by_cases h : b < 2 ^ 64
  · have h' : (b : Int) < 18446744073709551616 := by omega
    nums [N.ofBig, h, h', fits_u]
  · have h' : ¬ (b : Int) < 18446744073709551616 := by omega
    nums [N.ofBig, h, h', fits_u]
theorem to_big_is (a : N) : call (n + 30) (rtMod al) "Nat::to_big" [natV a] = .some (bigU a.val) := by
  start_ "Nat::to_big"
  cases a <;> nums [N.val]
def optV (r : Option Nat) (t : String) : V := match r with | .some k => .some (.i t k) | Option.none => .none
theorem to_u64_is (a : N) : call (n + 30) (rtMod al) "Nat::to_u64" [natV a] = .some (optV a.toU64 "u64") := by
  start_ "Nat::to_u64"
  cases a <;> nums [N.toU64, optV]
theorem m_to_big (a : N) : meth (n + 31) (rtMod al) (natV a) "to_big" "" [] = .some (bigU a.val) := by
  rw [meth_own (f := rust_rt_function "Nat::to_big") (by decide) (by rw [typeOf_nat]; rfl)]; exact to_big_is a
theorem m_to_u64 (a : N) : meth (n + 31) (rtMod al) (natV a) "to_u64" "" [] = .some (optV a.toU64 "u64") := by
  rw [meth_own (f := rust_rt_function "Nat::to_u64") (by decide) (by rw [typeOf_nat]; rfl)]; exact to_u64_is a
theorem m_nat_clone (a : N) : meth (n + 1) (rtMod al) (natV a) "clone" "" [] = .some (natV a) := by cases a <;> exact meth_clone rfl (by decide)
theorem s_of_big (b : Nat) : app (n + 31) (rtMod al) (.fn "Nat::of_big") [bigU b] = .some (natV (.ofBig b)) := by
  rw [app_call (by decide) rfl]; exact of_big_is b
macro "nats" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| steps [rtMod_consts, rtConsts, s_Nat, s_Small, s_Small0, s_Some, s_Ok, s_Arc, s_BigU, typeOf_nat, ask_nat, load_nat, Int.natCast_inj, get_small, get_big, m_to_big, m_to_u64, m_nat_clone, s_of_big, $ts,*])

/-! ## Comparisons -/

def ordV : Ordering → V | .lt => .ord (-1) | .eq => .ord 0 | .gt => .ord 1
theorem order_nat (a b : Nat) : order a b = ordV (Ord.compare a b) := by
  rcases h : Ord.compare a b with _ | _ | _
  · have := Nat.compare_eq_lt.1 h; simp [order, ordV]; omega
  · have := Nat.compare_eq_eq.1 h; simp [order, ordV, this]
  · have := Nat.compare_eq_gt.1 h; simp only [order, ordV]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
theorem cmp_is (a b : N) : call (n + 30) (rtMod al) "Ord for Nat::cmp" [natV a, natV b] = .some (ordV (natCmp a b)) := by
  start_ "Ord for Nat::cmp"
  cases a <;> cases b <;> nats [natCmp, bigU, like, order_nat]
  all_goals rfl
theorem m_cmp (a b : N) : meth (n + 31) (rtMod al) (natV a) "cmp" "" [natV b] = .some (ordV (natCmp a b)) := by
  rw [meth_own (f := rust_rt_function "Ord for Nat::cmp") (by decide) (by rw [typeOf_nat]; rfl)]; exact cmp_is a b
theorem partial_is (a b : N) : call (n + 50) (rtMod al) "PartialOrd for Nat::partial_cmp" [natV a, natV b] = .some (.some (ordV (natCmp a b))) := by
  start_ "PartialOrd for Nat::partial_cmp"
  nats [m_cmp]
theorem eq_u64 (a : N) (k : Nat) : call (n + 30) (rtMod al) "PartialEq<u64> for Nat::eq" [natV a, .i "u64" k] = .some (.b (decide (a = .small k))) := by
  start_ "PartialEq<u64> for Nat::eq"
  cases a <;> nats [binop, like, same]
theorem eq_0 (a : N) : call (n + 30) (rtMod al) "PartialEq<u64> for Nat::eq" [natV a, .lit 0] = .some (.b (natIsZero a)) := by
  start_ "PartialEq<u64> for Nat::eq"
  cases a <;> nats [binop, like, same, natIsZero]

/-! ## Arithmetic -/

theorem comparing_nat (a b : N) {o} (h : o ≠ "==" ∧ o ≠ "!=") : comparing o (natV a) (natV b) = .some "PartialOrd for Nat::partial_cmp" := by
  unfold comparing; simp only [typeOf_nat, h.1, h.2, or_self, ite_false, true_or, ite_true]; rfl
theorem le_is (a b : N) : op (n + 52) (rtMod al) "<=" (natV a) (natV b) = .some (.b (decide (natCmp a b ≠ .gt))) := by
  rw [op_call (comparing_nat a b (by decide)), partial_is]
  cases natCmp a b <;> rfl
theorem is_0 (a : N) : op (n + 32) (rtMod al) "==" (natV a) (.lit 0) = .some (.b (natIsZero a)) := by
  rw [op_call (f := "PartialEq<u64> for Nat::eq") (by cases a <;> rfl), eq_0]; rfl
theorem fits_nat (k : Nat) : fits "u64" (k : Int) = decide (k < 2 ^ 64) := by rw [fits_u]; exact decide_eq_decide.2 (by omega)
/-! Numbers of num-bigint. -/
section
variable {M : Mod} (a b : Nat)
theorem big_add : op (n + 1) M "+" (bigU a) (bigU b) = .some (bigU (a + b)) := by rw [op_own rfl]; simp [binop, bigU, like]
theorem big_mul : op (n + 1) M "*" (bigU a) (bigU b) = .some (bigU (a * b)) := by rw [op_own rfl]; simp [binop, bigU, like]
theorem big_sub {a b} (h : b ≤ a) : op (n + 1) M "-" (bigU a) (bigU b) = .some (bigU (a - b)) := by rw [op_own rfl]; simp [binop, bigU, like]; omega
theorem big_div {a b} (h : b ≠ 0) : op (n + 1) M "/" (bigU a) (bigU b) = .some (bigU (a / b)) := by rw [op_own rfl]; simp [binop, bigU, like, h]
theorem big_rem {a b} (h : b ≠ 0) : op (n + 1) M "%" (bigU a) (bigU b) = .some (bigU (a % b)) := by rw [op_own rfl]; simp [binop, bigU, like, h, Int.tmod_eq_emod_of_nonneg]
/-! Of 64 bits. -/
theorem num_nat {k : Nat} (h : k < 2 ^ 64) : num "u64" (k : Int) = .some (.i "u64" k) := by rw [num, fits_nat, decide_eq_true h]; rfl
theorem u_sub {a b : Nat} (h : b ≤ a) (h' : a < 2 ^ 64) : binop "-" (.i "u64" a) (.i "u64" b) = .some (.i "u64" ((a - b : Nat) : Int)) := by
  rw [← num_nat (k := a - b) (by omega), show ((a - b : Nat) : Int) = a - b by omega]; simp [binop, like]
theorem u_div {a b : Nat} (h : b ≠ 0) (h' : a < 2 ^ 64) : binop "/" (.i "u64" a) (.i "u64" b) = .some (.i "u64" ((a / b : Nat) : Int)) := by
  have := Nat.div_le_self a b
  rw [← num_nat (k := a / b) (by omega)]; simp [binop, like, h]
theorem u_rem {a b : Nat} (h : b ≠ 0) (h' : a < 2 ^ 64) : binop "%" (.i "u64" a) (.i "u64" b) = .some (.i "u64" ((a % b : Nat) : Int)) := by
  have := Nat.mod_le a b
  rw [← num_nat (k := a % b) (by omega)]; simp [binop, like, h, Int.tmod_eq_emod_of_nonneg]
end
macro "arith" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| nats [big_add, big_mul, le_is, is_0, like, HostRust.bigUAdd, HostRust.bigUMul, HostRust.bigUSub, HostRust.bigUDiv, HostRust.bigURem, N.toBig, N.val, $ts,*])
theorem add_is (a b : N) : call (n + 90) (rtMod al) "nat_add" [natV a, natV b] = .some (natV (natAdd a b)) := by
  start_ "nat_add"
  cases a <;> cases b
  case small.small x y =>
    have f : fits "u64" ((x : Int) + y) = decide (x + y < 2 ^ 64) := by rw [← fits_nat]; rfl
    by_cases h : x + y < 2 ^ 64 <;> arith [natAdd, HostRust.u64CheckedAdd, h, f]
    simp [natV]
  all_goals arith [natAdd]
theorem mul_is (a b : N) : call (n + 90) (rtMod al) "nat_mul" [natV a, natV b] = .some (natV (natMul a b)) := by
  start_ "nat_mul"
  cases a <;> cases b
  case small.small x y =>
    have f : fits "u64" ((x : Int) * y) = decide (x * y < 2 ^ 64) := by rw [← fits_nat]; rfl
    by_cases h : x * y < 2 ^ 64 <;> arith [natMul, HostRust.u64CheckedMul, h, f]
    simp [natV]
  all_goals arith [natMul]
theorem sub_is {a b : N} (ha : a.Ok) (hb : b.Ok) : call (n + 90) (rtMod al) "nat_sub" [natV a, natV b] = .some (natV (natSub a b)) := by
  start_ "nat_sub"
  by_cases h : natCmp a b = .gt
  · have hv : b.val ≤ a.val := by rw [natCmp_spec ha hb] at h; exact Nat.le_of_lt (Nat.compare_eq_gt.1 h)
    cases a <;> cases b <;> simp only [N.val] at hv
    case small.small x y => arith [natSub, h, u_sub hv ha]; simp [natV]
    all_goals arith [natSub, h, big_sub hv]
  · arith [natSub, h]
    simp [natV]
theorem div_is {a b : N} (ha : a.Ok) (hb : b.Ok) : call (n + 90) (rtMod al) "nat_div" [natV a, natV b] = .some (natV (natDiv a b)) := by
  start_ "nat_div"
  by_cases h : natIsZero b = true
  · arith [natDiv, h]
    simp [natV]
  · have h' : b.val ≠ 0 := by rw [natIsZero_spec hb] at h; simpa using h
    cases a <;> cases b <;> simp only [N.val] at h'
    case small.small x y => arith [natDiv, h, u_div h' ha]; simp [natV]
    all_goals arith [natDiv, h, big_div h']
theorem rem_is {a b : N} (ha : a.Ok) (hb : b.Ok) : call (n + 90) (rtMod al) "nat_rem" [natV a, natV b] = .some (natV (natRem a b)) := by
  start_ "nat_rem"
  by_cases h : natIsZero b = true
  · arith [natRem, h]
  · have h' : b.val ≠ 0 := by rw [natIsZero_spec hb] at h; simpa using h
    cases a <;> cases b <;> simp only [N.val] at h'
    case small.small x y => arith [natRem, h, u_rem h' ha]; simp [natV]
    all_goals arith [natRem, h, big_rem h']

/-! ## What is written on both sides of an operator: a number, or a reference to one; or a literal -/

theorem from_u64 (k : Nat) : call (n + 20) (rtMod al) "From<u64> for Nat::from" [.i "u64" k] = .some (natV (.small k)) := by
  start_ "From<u64> for Nat::from"
  nats []
  simp [natV]
theorem s_from (k : Nat) : app (n + 21) (rtMod al) (.fn "Nat::from") [.i "u64" k] = .some (natV (.small k)) := by rw [app_call (by decide) rfl]; exact from_u64 k
theorem nat_from_ok {k : Nat} (h : k < 2 ^ 64) : (N.small k).Ok := h
/-- `f` is what the operator `tr`, `m` of `Nat` is, whichever of the two is a reference or a `u64`. -/
def Operator (tr m : String) (f : N → N → N) : Prop := ∀ (al : Nat → V → Bool) (n : Nat) {a b : N}, a.Ok → b.Ok →
  (∀ l ∈ ["Nat", "&Nat"], ∀ r ∈ ["Nat", "&Nat"], call (n + 120) (rtMod al) s!"{tr}<{r}> for {l}::{m}" [natV a, natV b] = .some (natV (f a b))) ∧
  (∀ l ∈ ["Nat", "&Nat"], ∀ k : Nat, b = .small k → call (n + 120) (rtMod al) s!"{tr}<u64> for {l}::{m}" [natV a, .i "u64" k] = .some (natV (f a b))) ∧
  (∀ r ∈ ["Nat", "&Nat"], ∀ k : Nat, a = .small k → call (n + 120) (rtMod al) s!"{tr}<{r}> for u64::{m}" [.i "u64" k, natV b] = .some (natV (f a b)))
macro "operator_ " tr:str m:str f:str g:ident i:term : tactic => do
  let name (l r : String) : Lean.TSyntax `str := Lean.Syntax.mkStrLit s!"{tr.getString}<{r}> for {l}::{m.getString}"
  `(tactic| (
    intro al n a b ha hb
    have s_f : ∀ n, app (n + 91) (rtMod al) (.fn $f) [natV a, natV b] = .some (natV ($g a b)) := fun n => by rw [app_call (by decide) rfl]; exact $i ha hb
    refine ⟨fun l hl r hr => ?_, fun l hl k hk => ?_, fun r hr k hk => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hr
      rcases hl with hl | hl <;> rcases hr with hr | hr <;> subst hl <;> subst hr
      · show call _ _ $(name "Nat" "Nat") _ = _; start_ $(name "Nat" "Nat"); nats [s_f]
      · show call _ _ $(name "Nat" "&Nat") _ = _; start_ $(name "Nat" "&Nat"); nats [s_f]
      · show call _ _ $(name "&Nat" "Nat") _ = _; start_ $(name "&Nat" "Nat"); nats [s_f]
      · show call _ _ $(name "&Nat" "&Nat") _ = _; start_ $(name "&Nat" "&Nat"); nats [s_f]
    · subst hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with hl | hl <;> subst hl
      · show call _ _ $(name "Nat" "u64") _ = _; start_ $(name "Nat" "u64"); nats [s_from, s_f]
      · show call _ _ $(name "&Nat" "u64") _ = _; start_ $(name "&Nat" "u64"); nats [s_from, s_f]
    · subst hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with hr | hr <;> subst hr
      · show call _ _ $(name "u64" "Nat") _ = _; start_ $(name "u64" "Nat"); nats [s_from, s_f]
      · show call _ _ $(name "u64" "&Nat") _ = _; start_ $(name "u64" "&Nat"); nats [s_from, s_f]))
theorem Add_is : Operator "Add" "add" natAdd := by operator_ "Add" "add" "nat_add" natAdd (fun _ _ => add_is _ _)
theorem Sub_is : Operator "Sub" "sub" natSub := by operator_ "Sub" "sub" "nat_sub" natSub sub_is
theorem Mul_is : Operator "Mul" "mul" natMul := by operator_ "Mul" "mul" "nat_mul" natMul (fun _ _ => mul_is _ _)
theorem Div_is : Operator "Div" "div" natDiv := by operator_ "Div" "div" "nat_div" natDiv div_is
theorem Rem_is : Operator "Rem" "rem" natRem := by operator_ "Rem" "rem" "nat_rem" natRem rem_is
end Leanto.Backend.Rust.Rt
