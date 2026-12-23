import Leanto.Backend.Rust.RustRtNat
/-!
# `Int`, from the text of num.rs
-/
namespace Leanto.Backend.Rust.Rt
open Correctness.Runtime.Rust
set_option maxRecDepth 8000

def intV : Z → V
  | .small n => .o "Int" [("0", .o "I::Small" [("0", .i "i64" n)])]
  | .big n => .o "Int" [("0", .o "I::Big" [("0", .big "BigInt" n)])]
def bigZ (n : Int) : V := .big "BigInt" n
variable {n : Nat} {al : Nat → V → Bool}
section
variable {v : V}
theorem s_Int : app (n + 1) (rtMod al) (.fn "Int") [v] = .some (.o "Int" [("0", v)]) := app_static (by decide) rfl
theorem s_ISmall {k} : app (n + 1) (rtMod al) (.fn "I::Small") [.i "i64" k] = .some (.o "I::Small" [("0", .i "i64" k)]) := app_static (by decide) rfl
theorem s_ISmall0 : app (n + 1) (rtMod al) (.fn "I::Small") [.lit 0] = .some (.o "I::Small" [("0", .i "i64" 0)]) := app_static (by decide) rfl
theorem s_IBig : app (n + 1) (rtMod al) (.fn "I::Big") [v] = .some (.o "I::Big" [("0", v)]) := app_static (by decide) rfl
theorem s_BigI {t} {k : Int} : app (n + 1) (rtMod al) (.fn "BigInt::from") [.i t k] = .some (bigZ k) := by
  rw [app_static (by decide) rfl]; simp [static, bigZ]
theorem s_BigI' {t} {k : Int} : app (n + 1) (rtMod al) (.fn "BigInt::from") [.big t k] = .some (bigZ k) := by
  rw [app_static (by decide) rfl]; simp [static, bigZ]
end
theorem typeOf_int {a} : typeOf (intV a) = "Int" := by cases a <;> rfl
theorem load_int {ρ a} : load ρ (intV a) = .some (intV a) := by cases a <;> rfl
theorem ask_int {m ty es a ρ} : ask n (rtMod al) m ty es (intV a) ρ = (evs n (rtMod al) ρ es).bind fun (vs, ρ) => out (meth n (rtMod al) (intV a) m ty vs) ρ := by cases a <;> rfl
theorem get_ismall {k} : get (intV (.small k)) ["0"] = .some (.o "I::Small" [("0", .i "i64" k)]) := by simp [intV, get, List.lookup]
theorem get_ibig {k} : get (intV (.big k)) ["0"] = .some (.o "I::Big" [("0", bigZ k)]) := by simp [intV, get, List.lookup, bigZ]
theorem load_bigZ {ρ a} : load ρ (bigZ a) = .some (bigZ a) := rfl
theorem ask_bigZ {m ty es a ρ} : ask n (rtMod al) m ty es (bigZ a) ρ = (evs n (rtMod al) ρ es).bind fun (vs, ρ) => out (meth n (rtMod al) (bigZ a) m ty vs) ρ := rfl
theorem bigZ_clone {M : Mod} {a} : meth (n + 1) M (bigZ a) "clone" "" [] = .some (bigZ a) := by rw [bigZ, m_big (by decide)]; simp [higher, method]
theorem bigU_clone {M : Mod} {a} : meth (n + 1) M (bigU a) "clone" "" [] = .some (bigU a) := by rw [bigU, m_big (by decide)]; simp [higher, method]
theorem ask_bigU {m ty es a ρ} : ask n (rtMod al) m ty es (bigU a) ρ = (evs n (rtMod al) ρ es).bind fun (vs, ρ) => out (meth n (rtMod al) (bigU a) m ty vs) ρ := rfl
theorem s_of_big' (b : Nat) : app (n + 31) (rtMod al) (.fn "Nat::of_big") [.big "BigUint" b] = .some (natV (.ofBig b)) := s_of_big b
theorem s_BigU' {k : Nat} : app (n + 1) (rtMod al) (.fn "BigInt::from") [bigU k] = .some (bigZ k) := by
  rw [app_static (by decide) rfl]; simp [static, bigZ, bigU]
theorem fits_int (k : Int) : fits "i64" k = decide (HostRust.I64 k) := by rw [fits_i]; exact decide_eq_decide.2 (by unfold HostRust.I64; omega)
macro "ints0" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| nats [s_Int, s_ISmall, s_ISmall0, s_IBig, s_BigI, s_BigI', typeOf_int, load_int, ask_int, get_ismall, get_ibig, fits_int, load_bigZ, ask_bigZ, bigZ_clone, bigU_clone, ask_bigU, s_of_big', s_BigU', $ts,*])

theorem iof_big_is (b : Int) : call (n + 30) (rtMod al) "Int::of_big" [bigZ b] = .some (intV (.ofBig b)) := by
  start_ "Int::of_big"
  by_cases h : HostRust.I64 b <;> ints0 [Z.ofBig, HostRust.bigToI64, h, bigZ]
  all_goals simp [intV]
theorem ito_big_is (a : Z) : call (n + 30) (rtMod al) "Int::to_big" [intV a] = .some (bigZ a.toBig) := by
  start_ "Int::to_big"
  cases a <;> ints0 [Z.toBig]
def optI (r : Option Int) : V := match r with | .some k => .some (.i "i64" k) | Option.none => .none
theorem m_ito_big (a : Z) : meth (n + 31) (rtMod al) (intV a) "to_big" "" [] = .some (bigZ a.toBig) := by
  rw [meth_own (f := rust_rt_function "Int::to_big") (by decide) (by rw [typeOf_int]; rfl)]; exact ito_big_is a
theorem m_int_clone (a : Z) : meth (n + 1) (rtMod al) (intV a) "clone" "" [] = .some (intV a) := by cases a <;> exact meth_clone rfl (by decide)
theorem s_iof_big (b : Int) : app (n + 31) (rtMod al) (.fn "Int::of_big") [bigZ b] = .some (intV (.ofBig b)) := by
  rw [app_call (by decide) rfl]; exact iof_big_is b
macro "ints" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| ints0 [m_ito_big, m_int_clone, s_iof_big, $ts,*])

/-! ## Comparisons -/
theorem order_int (a b : Int) : order a b = ordV (Ord.compare a b) := by
  rcases h : Ord.compare a b with _ | _ | _
  · have := Int.compare_eq_lt.1 h; simp [order, ordV]; omega
  · have := Int.compare_eq_eq.1 h; simp [order, ordV, this]
  · have := Int.compare_eq_gt.1 h; simp only [order, ordV]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
theorem bigZ_cmp {M : Mod} (a b : Int) : meth (n + 1) M (bigZ a) "cmp" "" [bigZ b] = .some (order a b) := by
  rw [bigZ, m_big (by decide)]; simp [higher, method, bigZ]
theorem icmp_is (a b : Z) : call (n + 60) (rtMod al) "Ord for Int::cmp" [intV a, intV b] = .some (ordV (intCmp a b)) := by
  start_ "Ord for Int::cmp"
  cases a <;> cases b <;> ints [intCmp, like, order_int, bigZ_cmp]
  all_goals rfl
theorem m_icmp (a b : Z) : meth (n + 61) (rtMod al) (intV a) "cmp" "" [intV b] = .some (ordV (intCmp a b)) := by
  rw [meth_own (f := rust_rt_function "Ord for Int::cmp") (by decide) (by rw [typeOf_int]; rfl)]; exact icmp_is a b
theorem ipartial_is (a b : Z) : call (n + 80) (rtMod al) "PartialOrd for Int::partial_cmp" [intV a, intV b] = .some (.some (ordV (intCmp a b))) := by
  start_ "PartialOrd for Int::partial_cmp"
  ints [m_icmp]
theorem ieq_i64 (a : Z) (k : Int) : call (n + 30) (rtMod al) "PartialEq<i64> for Int::eq" [intV a, .i "i64" k] = .some (.b (decide (a = .small k))) := by
  start_ "PartialEq<i64> for Int::eq"
  cases a <;> ints [binop, like, same]
theorem ieq_0 (a : Z) : call (n + 30) (rtMod al) "PartialEq<i64> for Int::eq" [intV a, .lit 0] = .some (.b (intIsZero a)) := by
  start_ "PartialEq<i64> for Int::eq"
  cases a <;> ints [binop, like, same, intIsZero]
theorem i_is_0 (a : Z) : op (n + 32) (rtMod al) "==" (intV a) (.lit 0) = .some (.b (intIsZero a)) := by
  rw [op_call (f := "PartialEq<i64> for Int::eq") (by cases a <;> rfl), ieq_0]; rfl

/-! ## Arithmetic -/
section
variable {M : Mod} (a b : Int)
theorem z_add : op (n + 1) M "+" (bigZ a) (bigZ b) = .some (bigZ (a + b)) := by rw [op_own rfl]; simp [binop, bigZ, like]
theorem z_sub : op (n + 1) M "-" (bigZ a) (bigZ b) = .some (bigZ (a - b)) := by rw [op_own rfl]; simp [binop, bigZ, like]
theorem z_mul : op (n + 1) M "*" (bigZ a) (bigZ b) = .some (bigZ (a * b)) := by rw [op_own rfl]; simp [binop, bigZ, like]
theorem z_rem {a b} (h : b ≠ 0) : op (n + 1) M "%" (bigZ a) (bigZ b) = .some (bigZ (a.tmod b)) := by rw [op_own rfl]; simp [binop, bigZ, like, h]
theorem z_sub1 : op (n + 1) M "-" (bigZ a) (.lit 1) = .some (bigZ (a - 1)) := by rw [op_own rfl]; simp [binop, bigZ, like]
theorem z_add1 : op (n + 1) M "+" (bigZ a) (.lit 1) = .some (bigZ (a + 1)) := by rw [op_own rfl]; simp [binop, bigZ, like]
theorem z_div_rem {a b} (h : b ≠ 0) : meth (n + 1) M (bigZ a) "div_rem" "" [bigZ b] = .some (.tup [bigZ (a.tdiv b), bigZ (a.tmod b)]) := by
  rw [bigZ, m_big (by decide)]; simp [higher, method, bigZ, h]
theorem z_neg : meth (n + 1) M (bigZ a) "is_negative" "" [] = .some (.b (decide (a < 0))) := by rw [bigZ, m_big (by decide)]; simp [higher, method]
theorem z_pos : meth (n + 1) M (bigZ a) "is_positive" "" [] = .some (.b (decide (0 < a))) := by rw [bigZ, m_big (by decide)]; simp [higher, method]
theorem z_abs : meth (n + 1) M (bigZ a) "abs" "" [] = .some (bigZ a.natAbs) := by rw [bigZ, m_big (by decide)]; simp [higher, method, bigZ]
end
macro "iarith" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| ints [z_add, z_sub, z_mul, z_sub1, z_add1, z_neg, z_pos, z_abs, i_is_0, like, HostRust.bigAdd, HostRust.bigSub, HostRust.bigMul, Z.toBig, $ts,*])
theorem iadd_is (a b : Z) : call (n + 90) (rtMod al) "int_add" [intV a, intV b] = .some (intV (intAdd a b)) := by
  start_ "int_add"
  cases a <;> cases b
  case small.small x y =>
    by_cases h : HostRust.I64 (x + y) <;> iarith [intAdd, HostRust.i64CheckedAdd, h]
    simp [intV]
  all_goals iarith [intAdd]
theorem isub_is (a b : Z) : call (n + 90) (rtMod al) "int_sub" [intV a, intV b] = .some (intV (intSub a b)) := by
  start_ "int_sub"
  cases a <;> cases b
  case small.small x y =>
    by_cases h : HostRust.I64 (x - y) <;> iarith [intSub, HostRust.i64CheckedSub, h]
    simp [intV]
  all_goals iarith [intSub]
theorem imul_is (a b : Z) : call (n + 90) (rtMod al) "int_mul" [intV a, intV b] = .some (intV (intMul a b)) := by
  start_ "int_mul"
  cases a <;> cases b
  case small.small x y =>
    by_cases h : HostRust.I64 (x * y) <;> iarith [intMul, HostRust.i64CheckedMul, h]
    simp [intV]
  all_goals iarith [intMul]
theorem not_zero {b : Z} (hb : b.Ok) (h : ¬ intIsZero b = true) : b.toBig ≠ 0 := by
  rw [intIsZero_spec hb] at h; rw [Z.toBig_val]; simpa using h
theorem idiv_is {a b : Z} (hb : b.Ok) : call (n + 90) (rtMod al) "int_div" [intV a, intV b] = .some (intV (intDiv a b)) := by
  start_ "int_div"
  by_cases h : intIsZero b = true
  · iarith [intDiv, h]
    simp [intV]
  · have h' := not_zero hb h
    cases a <;> cases b <;> simp only [Z.toBig] at h'
    case small.small x y =>
      by_cases f : HostRust.I64 (x / y)
      · iarith [intDiv, HostRust.i64CheckedDivEuclid, h, h', f]
        simp [intV]
      · by_cases r : x.tmod y < 0 <;> by_cases p : 0 < y <;> iarith [intDiv, intDivBig, HostRust.bigDivRem, HostRust.i64CheckedDivEuclid, h, h', f, z_div_rem h', r, p]
    all_goals rename_i x y
    all_goals by_cases r : x.tmod y < 0 <;> by_cases p : 0 < y <;> iarith [intDiv, intDivBig, HostRust.bigDivRem, h, z_div_rem h', r, p]
theorem irem_is {a b : Z} (hb : b.Ok) : call (n + 90) (rtMod al) "int_rem" [intV a, intV b] = .some (intV (intRem a b)) := by
  start_ "int_rem"
  by_cases h : intIsZero b = true
  · iarith [intRem, h]
  · have h' := not_zero hb h
    cases a <;> cases b <;> simp only [Z.toBig] at h'
    case small.small x y =>
      by_cases f : HostRust.I64 (x / y)
      · have g : HostRust.I64 (x % y) := by
          have := Int.emod_nonneg x h'; have := Int.emod_lt x h'
          have hb : HostRust.I64 y := hb
          unfold HostRust.I64 at *; omega
        iarith [intRem, HostRust.i64CheckedRemEuclid, h, h', f, g]
        simp [intV]
      · by_cases r : x.tmod y < 0 <;> iarith [intRem, intRemBig, HostRust.bigRem, HostRust.bigAbs, HostRust.i64CheckedRemEuclid, h, h', f, z_rem h', r]
    all_goals rename_i x y
    all_goals by_cases r : x.tmod y < 0 <;> iarith [intRem, intRemBig, HostRust.bigRem, HostRust.bigAbs, h, z_rem h', r]

/-! ## What is written on both sides of an operator -/
theorem from_i64 (k : Int) : call (n + 20) (rtMod al) "From<i64> for Int::from" [.i "i64" k] = .some (intV (.small k)) := by
  start_ "From<i64> for Int::from"
  ints []
  simp [intV]
theorem s_ifrom (k : Int) : app (n + 21) (rtMod al) (.fn "Int::from") [.i "i64" k] = .some (intV (.small k)) := by rw [app_call (by decide) rfl]; exact from_i64 k
def IOperator (tr m : String) (f : Z → Z → Z) : Prop := ∀ (al : Nat → V → Bool) (n : Nat) {a b : Z}, a.Ok → b.Ok →
  (∀ l ∈ ["Int", "&Int"], ∀ r ∈ ["Int", "&Int"], call (n + 120) (rtMod al) s!"{tr}<{r}> for {l}::{m}" [intV a, intV b] = .some (intV (f a b))) ∧
  (∀ l ∈ ["Int", "&Int"], ∀ k : Int, b = .small k → call (n + 120) (rtMod al) s!"{tr}<i64> for {l}::{m}" [intV a, .i "i64" k] = .some (intV (f a b))) ∧
  (∀ r ∈ ["Int", "&Int"], ∀ k : Int, a = .small k → call (n + 120) (rtMod al) s!"{tr}<{r}> for i64::{m}" [.i "i64" k, intV b] = .some (intV (f a b)))
macro "ioperator_ " tr:str m:str f:str g:ident i:term : tactic => do
  let name (l r : String) : Lean.TSyntax `str := Lean.Syntax.mkStrLit s!"{tr.getString}<{r}> for {l}::{m.getString}"
  `(tactic| (
    intro al n a b ha hb
    have s_f : ∀ n, app (n + 91) (rtMod al) (.fn $f) [intV a, intV b] = .some (intV ($g a b)) := fun n => by rw [app_call (by decide) rfl]; exact $i hb
    refine ⟨fun l hl r hr => ?_, fun l hl k hk => ?_, fun r hr k hk => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hr
      rcases hl with hl | hl <;> rcases hr with hr | hr <;> subst hl <;> subst hr
      · show call _ _ $(name "Int" "Int") _ = _; start_ $(name "Int" "Int"); ints [s_f]
      · show call _ _ $(name "Int" "&Int") _ = _; start_ $(name "Int" "&Int"); ints [s_f]
      · show call _ _ $(name "&Int" "Int") _ = _; start_ $(name "&Int" "Int"); ints [s_f]
      · show call _ _ $(name "&Int" "&Int") _ = _; start_ $(name "&Int" "&Int"); ints [s_f]
    · subst hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with hl | hl <;> subst hl
      · show call _ _ $(name "Int" "i64") _ = _; start_ $(name "Int" "i64"); ints [s_ifrom, s_f]
      · show call _ _ $(name "&Int" "i64") _ = _; start_ $(name "&Int" "i64"); ints [s_ifrom, s_f]
    · subst hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with hr | hr <;> subst hr
      · show call _ _ $(name "i64" "Int") _ = _; start_ $(name "i64" "Int"); ints [s_ifrom, s_f]
      · show call _ _ $(name "i64" "&Int") _ = _; start_ $(name "i64" "&Int"); ints [s_ifrom, s_f]))
theorem IAdd_is : IOperator "Add" "add" intAdd := by ioperator_ "Add" "add" "int_add" intAdd (fun _ => iadd_is _ _)
theorem ISub_is : IOperator "Sub" "sub" intSub := by ioperator_ "Sub" "sub" "int_sub" intSub (fun _ => isub_is _ _)
theorem IMul_is : IOperator "Mul" "mul" intMul := by ioperator_ "Mul" "mul" "int_mul" intMul (fun _ => imul_is _ _)
theorem IDiv_is : IOperator "Div" "div" intDiv := by ioperator_ "Div" "div" "int_div" intDiv idiv_is
theorem IRem_is : IOperator "Rem" "rem" intRem := by ioperator_ "Rem" "rem" "int_rem" intRem irem_is

/-! ## Between the two -/
theorem s_tryU {t} {k : Int} : app (n + 1) (rtMod al) (.fn "u64::try_from") [.i t k] = .some (if fits "u64" k then .ok (.i "u64" k) else .err) := by
  rw [app_static (by decide) rfl]; simp [static]
theorem s_tryI {t} {k : Int} : app (n + 1) (rtMod al) (.fn "i64::try_from") [.i t k] = .some (if fits "i64" k then .ok (.i "i64" k) else .err) := by
  rw [app_static (by decide) rfl]; simp [static]
theorem s_tryU32 {t} {k : Int} : app (n + 1) (rtMod al) (.fn "u32::try_from") [.i t k] = .some (if fits "u32" k then .ok (.i "u32" k) else .err) := by
  rw [app_static (by decide) rfl]; simp [static]
theorem s_from0 : app (n + 21) (rtMod al) (.fn "Nat::from") [.lit 0] = .some (natV (.small 0)) := by
  rw [app_call (by decide) rfl]; show call _ _ "From<u64> for Nat::from" _ = _
  start_ "From<u64> for Nat::from"
  nats []
  simp [natV]

theorem to_nat_is (a : Z) (ha : a.Ok) : call (n + 70) (rtMod al) "Int::to_nat" [intV a] = .some (natV a.toNat) := by
  start_ "Int::to_nat"
  cases a with
  | small x =>
    have ha : HostRust.I64 x := ha
    unfold HostRust.I64 at ha
    by_cases h : 0 ≤ x
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
      have g : k < 2 ^ 64 := by omega
      have := fits_nat k
      ints [Z.toNat, HostRust.u64TryFromI64, h, s_tryU, s_from, s_from0, g, this]
    · have g : fits "u64" x = false := by rw [fits_u]; simp; omega
      ints [Z.toNat, HostRust.u64TryFromI64, h, s_tryU, s_from, s_from0, g]
  | big x =>
    by_cases h : 0 ≤ x
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
      ints [Z.toNat, HostRust.bigToBigUint, h, bigZ]
    · ints [Z.toNat, HostRust.bigToBigUint, h, bigZ]
      simp [natV]
theorem nat_abs_is (a : Z) : call (n + 70) (rtMod al) "Int::nat_abs" [intV a] = .some (natV a.natAbs) := by
  start_ "Int::nat_abs"
  cases a <;> ints [Z.natAbs, HostRust.i64UnsignedAbs, HostRust.bigMagnitude, s_from, bigZ]
theorem from_nat_is (a : N) : call (n + 70) (rtMod al) "From<Nat> for Int::from" [natV a] = .some (intV (.ofNat a)) := by
  start_ "From<Nat> for Int::from"
  cases a with
  | small x =>
    by_cases h : x < 2 ^ 63
    · have g : HostRust.I64 (x : Int) := by unfold HostRust.I64; omega
      ints [Z.ofNat, HostRust.i64TryFromU64, h, s_tryI, g]
      simp [intV]
    · have g : ¬ HostRust.I64 (x : Int) := by unfold HostRust.I64; omega
      ints [Z.ofNat, HostRust.i64TryFromU64, h, s_tryI, g]
      simp [intV, bigZ]
  | big x =>
    ints [Z.ofNat]
    simp [intV, bigZ]
end Leanto.Backend.Rust.Rt
