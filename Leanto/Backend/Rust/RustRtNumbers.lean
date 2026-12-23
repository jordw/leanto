import Leanto.Backend.Rust.RustRtCalls
/-!
# What the operators and functions of `Nat` and `Int` return

As RustRtCalls.lean. An operator has a function for each way to be given its two sides, owned, borrowed or a literal: all of them return
the same. A `match` of the names is in `sides`.
-/
namespace Leanto.Backend.Rust.Rt
open Correctness.Runtime Correctness.Runtime.Rust Correctness.Runtime.RustNumber
open Model (Val)
set_option maxRecDepth 8000
variable {n : Nat} {al : Nat → V → Bool}

/-! ## Comparisons with a literal -/

def tells (o : String) (r : Ordering) : Option V := if o = "==" then .some (.b (r == .eq)) else if o = "!=" then .some (.b (r != .eq)) else says o r
theorem told_eq {o} (b : Bool) (h : o = "==" ∨ o = "!=") : told o (.b b) = .some (.b (if o = "==" then b else !b)) := by
  unfold told; rcases h with rfl | rfl <;> simp
theorem eq_u64' (a : N) (k : Nat) : call (n + 60) (rtMod al) "PartialEq<Nat> for u64::eq" [.i "u64" k, natV a] = .some (.b (decide (a = .small k))) := by
  have e : ∀ n, op (n + 31) (rtMod al) "==" (natV a) (.i "u64" k) = .some (.b (decide (a = .small k))) := fun n => by
    rw [op_call (f := "PartialEq<u64> for Nat::eq") (by cases a <;> rfl), eq_u64]; rfl
  start_ "PartialEq<Nat> for u64::eq"
  nats [e]
theorem partial_u64 (a : N) (k : Nat) : call (n + 60) (rtMod al) "PartialOrd<u64> for Nat::partial_cmp" [natV a, .i "u64" k] = .some (.some (ordV (natCmp a (.small k)))) := by
  start_ "PartialOrd<u64> for Nat::partial_cmp"
  nats [m_cmp, s_from]
theorem partial_u64' (a : N) (k : Nat) : call (n + 60) (rtMod al) "PartialOrd<Nat> for u64::partial_cmp" [.i "u64" k, natV a] = .some (.some (ordV (natCmp (.small k) a))) := by
  start_ "PartialOrd<Nat> for u64::partial_cmp"
  nats [m_cmp, s_from]
theorem eq_i64' (a : Z) (k : Int) : call (n + 60) (rtMod al) "PartialEq<Int> for i64::eq" [.i "i64" k, intV a] = .some (.b (decide (a = .small k))) := by
  have e : ∀ n, op (n + 31) (rtMod al) "==" (intV a) (.i "i64" k) = .some (.b (decide (a = .small k))) := fun n => by
    rw [op_call (f := "PartialEq<i64> for Int::eq") (by cases a <;> rfl), ieq_i64]; rfl
  start_ "PartialEq<Int> for i64::eq"
  ints [e]
theorem partial_i64 (a : Z) (k : Int) : call (n + 90) (rtMod al) "PartialOrd<i64> for Int::partial_cmp" [intV a, .i "i64" k] = .some (.some (ordV (intCmp a (.small k)))) := by
  start_ "PartialOrd<i64> for Int::partial_cmp"
  ints [m_icmp, s_ifrom]
theorem partial_i64' (a : Z) (k : Int) : call (n + 90) (rtMod al) "PartialOrd<Int> for i64::partial_cmp" [.i "i64" k, intV a] = .some (.some (ordV (intCmp (.small k) a))) := by
  start_ "PartialOrd<Int> for i64::partial_cmp"
  ints [m_icmp, s_ifrom]

/-- What the model's `compare` says of two numbers, for what the runtime does. -/
theorem compare_order {o : String} {lt eq : Bool} {v : Val} {r : Ordering} (h : Model.compare o lt eq = .some v) (hl : lt = (r == .lt)) (he : eq = (r == .eq)) :
    ∃ b, v = .bool b ∧ (o ≠ "==" ∧ o ≠ "!=" → says o r = .some (.b b)) ∧ (o = "==" ∨ o = "!=" → b = if o = "==" then r == .eq else !(r == .eq)) := by
  subst hl; subst he
  unfold Model.compare at h
  split at h; · subst_vars; cases h; exact ⟨_, rfl, fun h => (h.1 rfl).elim, fun _ => by simp⟩
  split at h; · subst_vars; cases h; exact ⟨_, rfl, fun h => (h.2 rfl).elim, fun _ => by simp⟩
  split at h; · subst_vars; cases h; exact ⟨_, rfl, fun _ => by cases r <;> rfl, fun h => by simp at h⟩
  split at h; · subst_vars; cases h; exact ⟨_, rfl, fun _ => by cases r <;> rfl, fun h => by simp at h⟩
  split at h; · subst_vars; cases h; exact ⟨_, rfl, fun _ => by cases r <;> rfl, fun h => by simp at h⟩
  split at h; · subst_vars; cases h; exact ⟨_, rfl, fun _ => by cases r <;> rfl, fun h => by simp at h⟩
  cases h
/-- A comparison, by the two functions that it can go to. -/
theorem oper_is {o : String} {u w : V} {b : Bool} {r : Ordering} {c : Nat} {f g : String}
    (hf : o = "==" ∨ o = "!=" → comparing o u w = .some f) (hg : o ≠ "==" ∧ o ≠ "!=" → comparing o u w = .some g)
    (ef : ∀ n, call (n + c) (rtMod al) f [u, w] = .some (.b (r == .eq))) (eg : ∀ n, call (n + c) (rtMod al) g [u, w] = .some (.some (ordV r)))
    (h1 : o ≠ "==" ∧ o ≠ "!=" → says o r = .some (.b b)) (h2 : o = "==" ∨ o = "!=" → b = if o = "==" then r == .eq else !(r == .eq)) :
    ∀ n, oper o (n + (c + 1)) (rtMod al) [u, w] = .some (.b b) := fun n => by
  show op (n + c + 1) _ _ _ _ = _
  by_cases h : o = "==" ∨ o = "!="
  · rw [op_call (hf h), ef, Option.bind_some, told_eq _ h, h2 h]
  · have h := not_or.1 h; rw [op_call (hg h), eg, Option.bind_some, told_is h, h1 h]
theorem cmp_eq {a b : N} (ha : a.Ok) (hb : b.Ok) : (natCmp a b == .eq) = decide (a = b) := by
  rw [natCmp_spec ha hb, natEq_spec ha hb]; rw [Bool.eq_iff_iff]; simp [Nat.compare_eq_eq]
theorem icmp_eq {a b : Z} (ha : a.Ok) (hb : b.Ok) : (intCmp a b == .eq) = decide (a = b) := by
  rw [intCmp_spec, intEq_spec ha hb, Bool.eq_iff_iff]; simp [Int.compare_eq_eq]
theorem lt_nat {a b : N} (ha : a.Ok) (hb : b.Ok) : decide (a.val < b.val) = (natCmp a b == .lt) := by
  rw [natCmp_spec ha hb, Bool.eq_iff_iff]; simp [Nat.compare_eq_lt]
theorem is_nat {a b : N} (ha : a.Ok) (hb : b.Ok) : decide (a.val = b.val) = (natCmp a b == .eq) := by rw [cmp_eq ha hb, natEq_spec ha hb]
theorem lt_int {a b : Z} : decide (a.val < b.val) = (intCmp a b == .lt) := by
  rw [intCmp_spec, Bool.eq_iff_iff]; simp [Int.compare_eq_lt]
theorem is_int {a b : Z} (ha : a.Ok) (hb : b.Ok) : decide (a.val = b.val) = (intCmp a b == .eq) := by rw [icmp_eq ha hb, intEq_spec ha hb]

section
variable {o : String} {i j : Nat} {k l : Int} {v : Val}
theorem nn_cmp (h : Model.compare o (decide (i < j)) (decide (i = j)) = .some v) : Yields [oper o] [.nat, .nat] .bool [.nat i, .nat j] v :=
  ret2 fun al _ _ ⟨a, ha, e, r⟩ ⟨b, hb, e', r'⟩ => by
    subst r; subst r'; subst e; subst e'
    obtain ⟨t, rfl, h1, h2⟩ := compare_order (r := natCmp a b) h (lt_nat ha hb) (is_nat ha hb)
    refine soon 52 (u := .b t) (fun n => ?_) rfl
    show op _ _ _ _ _ = _
    by_cases h : o = "==" ∨ o = "!="
    · rw [h2 h, cmp_eq ha hb]
      rcases h with rfl | rfl
      · exact eq_nat a b
      · exact ne_nat a b
    · have h := not_or.1 h; rw [compare_nat a b h, h1 h]
theorem nl_cmp (h : Model.compare o (decide (i < j)) (decide (i = j)) = .some v) : Yields [oper o] [.nat, .lit64] .bool [.nat i, .lit j] v :=
  ret2 fun al _ _ ⟨a, ha, e, r⟩ ⟨j', hj, e', r'⟩ => by
    subst r; subst r'; subst e; cases Int.natCast_inj.1 e'
    have hb : (N.small j).Ok := hj
    obtain ⟨t, rfl, h1, h2⟩ := compare_order (r := natCmp a (.small j)) h (lt_nat ha hb) (is_nat ha hb)
    refine soon 61 (oper_is (c := 60) (f := "PartialEq<u64> for Nat::eq") (g := "PartialOrd<u64> for Nat::partial_cmp") (fun h => ?_) (fun h => ?_)
      (fun n => by rw [cmp_eq ha hb]; exact eq_u64 (n := n + 30) a j) (fun _ => partial_u64 a j) h1 h2) rfl
    · rcases h with rfl | rfl <;> cases a <;> rfl
    · unfold comparing; simp only [typeOf_nat, h.1, h.2, or_self, ite_false, true_or, ite_true]; rfl
theorem ln_cmp (h : Model.compare o (decide (i < j)) (decide (i = j)) = .some v) : Yields [oper o] [.lit64, .nat] .bool [.lit i, .nat j] v :=
  ret2 fun al _ _ ⟨i', hj, e', r'⟩ ⟨b, hb, e, r⟩ => by
    subst r; subst r'; subst e; cases Int.natCast_inj.1 e'
    have ha : (N.small i).Ok := hj
    obtain ⟨t, rfl, h1, h2⟩ := compare_order (r := natCmp (.small i) b) h (lt_nat ha hb) (is_nat ha hb)
    refine soon 61 (oper_is (c := 60) (f := "PartialEq<Nat> for u64::eq") (g := "PartialOrd<Nat> for u64::partial_cmp") (fun h => ?_) (fun h => ?_)
      (fun n => by rw [cmp_eq ha hb, eq_u64' b i, decide_eq_decide.2 eq_comm]) (fun _ => partial_u64' b i) h1 h2) rfl
    · rcases h with rfl | rfl <;> cases b <;> rfl
    · unfold comparing; simp only [typeOf_nat, h.1, h.2, or_self, ite_false]; rfl
theorem ii_cmp (h : Model.compare o (decide (k < l)) (decide (k = l)) = .some v) : Yields [oper o] [.int, .int] .bool [.int k, .int l] v :=
  ret2 fun al _ _ ⟨a, ha, e, r⟩ ⟨b, hb, e', r'⟩ => by
    subst r; subst r'; subst e; subst e'
    obtain ⟨t, rfl, h1, h2⟩ := compare_order (r := intCmp a b) h lt_int (is_int ha hb)
    refine soon 82 (u := .b t) (fun n => ?_) rfl
    show op _ _ _ _ _ = _
    by_cases h : o = "==" ∨ o = "!="
    · rw [h2 h, icmp_eq ha hb]
      rcases h with rfl | rfl
      · exact eq_int a b
      · exact ne_int a b
    · have h := not_or.1 h; rw [compare_int a b h, h1 h]
theorem il_cmp (h : Model.compare o (decide (k < l)) (decide (k = l)) = .some v) : Yields [oper o] [.int, .liti64] .bool [.int k, .lit l] v :=
  ret2 fun al _ _ ⟨a, ha, e, r⟩ ⟨hj, r'⟩ => by
    subst r; subst r'; subst e
    have hb : (Z.small l).Ok := hj
    obtain ⟨t, rfl, h1, h2⟩ := compare_order (r := intCmp a (.small l)) h (lt_int (b := .small l)) (is_int ha hb)
    refine soon 91 (oper_is (c := 90) (f := "PartialEq<i64> for Int::eq") (g := "PartialOrd<i64> for Int::partial_cmp") (fun h => ?_) (fun h => ?_)
      (fun n => by rw [icmp_eq ha hb]; exact ieq_i64 (n := n + 60) a l) (fun _ => partial_i64 a l) h1 h2) rfl
    · rcases h with rfl | rfl <;> cases a <;> rfl
    · unfold comparing; simp only [typeOf_int, h.1, h.2, or_self, ite_false, or_true, ite_true]; rfl
theorem li_cmp (h : Model.compare o (decide (k < l)) (decide (k = l)) = .some v) : Yields [oper o] [.liti64, .int] .bool [.lit k, .int l] v :=
  ret2 fun al _ _ ⟨hj, r'⟩ ⟨b, hb, e, r⟩ => by
    subst r; subst r'; subst e
    have ha : (Z.small k).Ok := hj
    obtain ⟨t, rfl, h1, h2⟩ := compare_order (r := intCmp (.small k) b) h (lt_int (a := .small k)) (is_int ha hb)
    refine soon 91 (oper_is (c := 90) (f := "PartialEq<Int> for i64::eq") (g := "PartialOrd<Int> for i64::partial_cmp") (fun h => ?_) (fun h => ?_)
      (fun n => by rw [icmp_eq ha hb, eq_i64' (n := n + 30) b k, decide_eq_decide.2 eq_comm]) (fun _ => partial_i64' b k) h1 h2) rfl
    · rcases h with rfl | rfl <;> cases b <;> rfl
    · unfold comparing; simp only [typeOf_int, h.1, h.2, or_self, ite_false]; rfl
end

/-! ## Arithmetic -/

theorem name_r (tr l m t : String) : s!"{tr}<{t}> for {l}::{m}" = tr ++ ("<" ++ t ++ "> for ") ++ l ++ "::" ++ m := by simp only [toString, String.append_assoc]
theorem name_l (tr r m t : String) : s!"{tr}<{r}> for {t}::{m}" = tr ++ "<" ++ r ++ ("> for " ++ t ++ "::") ++ m := by simp only [toString, String.append_assoc]
/-- The functions that `a + b` can be, by how its sides can be given. -/
def sides (tr m : String) (ls rs : List String) : List Run := ls.flatMap fun l => rs.map fun r => named s!"{tr}<{r}> for {l}::{m}"
theorem yields_all {tr m : String} {ls rs : List String} {ts t vs v} (h : ∀ l ∈ ls, ∀ r ∈ rs, Yields [named s!"{tr}<{r}> for {l}::{m}"] ts t vs v) :
    Yields (sides tr m ls rs) ts t vs v := by
  intro g hg
  obtain ⟨l, hl, hg⟩ := List.mem_flatMap.1 hg
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
  exact h l hl r hr _ (List.mem_singleton.2 rfl)
section
variable {tr m : String} {f : N → N → N} {f' : Nat → Nat → Nat} (hf : Operator tr m f) (s : ∀ {a b : N}, a.Ok → b.Ok → (f a b).Ok ∧ (f a b).val = f' a.val b.val)
include hf s
theorem nn_op {i j} : Yields (sides tr m ["Nat", "&Nat"] ["Nat", "&Nat"]) [.nat, .nat] .nat [.nat i, .nat j] (.nat (f' i j)) :=
  yields_all fun x hx y hy => ret2 fun al _ _ ⟨a, ha, e, r⟩ ⟨b, hb, e', r'⟩ => by
    subst r; subst r'; subst e; subst e'
    exact soon 120 (fun n => (hf al n ha hb).1 x hx y hy) ⟨_, (s ha hb).1, (s ha hb).2, rfl⟩
theorem nl_op {i j : Nat} : Yields (sides tr m ["Nat", "&Nat"] ["u64"]) [.nat, .lit64] .nat [.nat i, .lit j] (.nat (f' i j)) :=
  yields_all fun x hx y hy => ret2 fun al _ _ ⟨a, ha, e, r⟩ ⟨j', hj, e', r'⟩ => by
    cases List.mem_singleton.1 hy
    subst r; subst r'; subst e; cases Int.natCast_inj.1 e'
    have hb : (N.small j).Ok := hj
    exact soon 120 (fun n => (congrArg (call _ _ · _) (name_r tr x m "u64")).trans ((hf al n ha hb).2.1 x hx j rfl)) ⟨_, (s ha hb).1, (s ha hb).2, rfl⟩
theorem ln_op {i j : Nat} : Yields (sides tr m ["u64"] ["Nat", "&Nat"]) [.lit64, .nat] .nat [.lit i, .nat j] (.nat (f' i j)) :=
  yields_all fun x hx y hy => ret2 fun al _ _ ⟨i', hj, e', r'⟩ ⟨b, hb, e, r⟩ => by
    cases List.mem_singleton.1 hx
    subst r; subst r'; subst e; cases Int.natCast_inj.1 e'
    have ha : (N.small i).Ok := hj
    exact soon 120 (fun n => (congrArg (call _ _ · _) (name_l tr y m "u64")).trans ((hf al n ha hb).2.2 y hy i rfl)) ⟨_, (s ha hb).1, (s ha hb).2, rfl⟩
end
section
variable {tr m : String} {f : Z → Z → Z} {f' : Int → Int → Int} (hf : IOperator tr m f) (s : ∀ {a b : Z}, a.Ok → b.Ok → (f a b).Ok ∧ (f a b).val = f' a.val b.val)
include hf s
theorem ii_op {i j} : Yields (sides tr m ["Int", "&Int"] ["Int", "&Int"]) [.int, .int] .int [.int i, .int j] (.int (f' i j)) :=
  yields_all fun x hx y hy => ret2 fun al _ _ ⟨a, ha, e, r⟩ ⟨b, hb, e', r'⟩ => by
    subst r; subst r'; subst e; subst e'
    exact soon 120 (fun n => (hf al n ha hb).1 x hx y hy) ⟨_, (s ha hb).1, (s ha hb).2, rfl⟩
theorem il_op {i j : Int} : Yields (sides tr m ["Int", "&Int"] ["i64"]) [.int, .liti64] .int [.int i, .lit j] (.int (f' i j)) :=
  yields_all fun x hx y hy => ret2 fun al _ _ ⟨a, ha, e, r⟩ ⟨hj, r'⟩ => by
    cases List.mem_singleton.1 hy
    subst r; subst r'; subst e
    have hb : (Z.small j).Ok := hj
    exact soon 120 (fun n => (congrArg (call _ _ · _) (name_r tr x m "i64")).trans ((hf al n ha hb).2.1 x hx j rfl)) ⟨_, (s ha hb).1, (s ha hb).2, rfl⟩
theorem li_op {i j : Int} : Yields (sides tr m ["i64"] ["Int", "&Int"]) [.liti64, .int] .int [.lit i, .int j] (.int (f' i j)) :=
  yields_all fun x hx y hy => ret2 fun al _ _ ⟨hj, r'⟩ ⟨b, hb, e, r⟩ => by
    cases List.mem_singleton.1 hx
    subst r; subst r'; subst e
    have ha : (Z.small i).Ok := hj
    exact soon 120 (fun n => (congrArg (call _ _ · _) (name_l tr y m "i64")).trans ((hf al n ha hb).2.2 y hy i rfl)) ⟨_, (s ha hb).1, (s ha hb).2, rfl⟩
end

/-! ## Functions of one number -/

theorem zero_ret : Yields [const "Nat::ZERO"] [] .nat [] (.nat 0) := ret0 fun al => by
  refine soon 20 (u := natV (.small 0)) (fun n => ?_) ⟨.small 0, by simp [N.Ok], rfl, rfl⟩
  unfold const
  nats [value]; rfl
theorem izero_ret : Yields [const "Int::ZERO"] [] .int [] (.int 0) := ret0 fun al => by
  refine soon 20 (u := intV (.small 0)) (fun n => ?_) ⟨.small 0, by simp [Z.Ok, HostRust.I64], rfl, rfl⟩
  unfold const
  ints [value]; rfl
theorem nat_clone_ret {i} : Yields [meths "clone"] [.nat] .nat [.nat i] (.nat i) := ret1 fun _ _ ⟨a, ha, e, r⟩ => by
  subst r; exact soon 1 (fun _ => m_nat_clone a) ⟨a, ha, e, rfl⟩
theorem int_clone_ret {i} : Yields [meths "clone"] [.int] .int [.int i] (.int i) := ret1 fun _ _ ⟨a, ha, e, r⟩ => by
  subst r; exact soon 1 (fun _ => m_int_clone a) ⟨a, ha, e, rfl⟩
theorem nat_text_ret {i} : Yields [written "Nat"] [.nat] .str [.nat i] (.str (Nat.repr i)) := ret1 fun _ _ ⟨a, _, e, r⟩ => by
  subst r; subst e; exact soon 30 (fun _ => show_is a) (by rw [natToString_ok]; rfl)
theorem to_nat_ret {i} : Yields [meths "to_nat"] [.int] .nat [.int i] (.nat i.toNat) := ret1 fun _ _ ⟨a, ha, e, r⟩ => by
  subst r; subst e
  exact soon 71 (fun _ => (m_own (f := rust_rt_function "Int::to_nat") (by decide) typeOf_int rfl).trans (to_nat_is a ha)) ⟨_, (Z.toNat_spec ha).1, (Z.toNat_spec ha).2, rfl⟩
theorem from_nat_ret {i} : Yields [named "From<Nat> for Int::from"] [.nat] .int [.nat i] (.int i) := ret1 fun _ _ ⟨a, ha, e, r⟩ => by
  subst r; subst e; exact soon 70 (fun _ => from_nat_is a) ⟨_, (Z.ofNat_spec ha).1, (Z.ofNat_spec ha).2, rfl⟩
theorem from_u64_ret {w k} : Yields [named "From<u64> for Nat::from"] [.u 64] .nat [.u w k] (.nat k) := ret1 fun _ _ ⟨e, h, r⟩ => by
  subst r; subst e; exact soon 20 (fun _ => from_u64 k) ⟨.small k, h, rfl, rfl⟩
theorem from_lit_ret {k : Nat} : Yields [named "From<u64> for Nat::from"] [.lit64] .nat [.lit k] (.nat k) := ret1 fun _ _ ⟨k', h, e, r⟩ => by
  subst r; cases Int.natCast_inj.1 e; exact soon 20 (fun _ => from_u64 k) ⟨.small k, h, rfl, rfl⟩
theorem ifrom_lit_ret {k : Int} : Yields [named "From<i64> for Int::from"] [.liti64] .int [.lit k] (.int k) := ret1 fun _ _ ⟨h, r⟩ => by
  subst r; exact soon 20 (fun _ => from_i64 k) ⟨.small k, h, rfl, rfl⟩
theorem lit_nat_ret {s : String} {m : Nat} (h : Leanto.Verification.decimal s.toList = .some m) (hl : s.toList.length < 2 ^ 63) :
    Yields [named "Nat::lit"] [.str] .nat [.str s] (.nat m) := ret1 fun al _ r => by
  cases r; exact (lit_nat (al := al) h hl).up 0 fun n hn => ⟨_, hn, _, (N.ofBig_spec m).1, (N.ofBig_spec m).2, rfl⟩
theorem lit_int_ret {s : String} {i : Int} (h : Leanto.Verification.signed s.toList = .some i) (hl : s.toList.length < 2 ^ 63) :
    Yields [named "Int::lit"] [.str] .int [.str s] (.int i) := ret1 fun al _ r => by
  cases r; exact (lit_int (al := al) h hl).up 0 fun n hn => ⟨_, hn, _, (Z.ofBig_spec i).1, (Z.ofBig_spec i).2, rfl⟩
theorem mod_mod_pow {k w : Nat} (h : w ≤ 64) : k % 2 ^ 64 % 2 ^ w = k % 2 ^ w := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)
theorem wrapping_ret {m : String} {w i : Nat} (h : Model.wrapping m = .some w) : Yields [meths m] [.nat] (.u w) [.nat i] (.u w (i % 2 ^ w)) := ret1 fun al _ ⟨a, ha, e, r⟩ => by
  subst r; subst e
  unfold Model.wrapping at h
  split at h
  · subst_vars; cases h
    exact soon 51 (fun _ => (m_own (f := rust_rt_function "Nat::to_u8_wrapping") (by decide) typeOf_nat rfl).trans (to_u8_is ha)) ⟨rfl, Nat.mod_lt _ (by decide), by rw [N.toU64Wrapping_spec ha, mod_mod_pow (by decide)]; rfl⟩
  split at h
  · subst_vars; cases h
    exact soon 51 (fun _ => (m_own (f := rust_rt_function "Nat::to_u16_wrapping") (by decide) typeOf_nat rfl).trans (to_u16_is ha)) ⟨rfl, Nat.mod_lt _ (by decide), by rw [N.toU64Wrapping_spec ha, mod_mod_pow (by decide)]; rfl⟩
  split at h
  · subst_vars; cases h
    exact soon 51 (fun _ => (m_own (f := rust_rt_function "Nat::to_u32_wrapping") (by decide) typeOf_nat rfl).trans (to_u32_is ha)) ⟨rfl, Nat.mod_lt _ (by decide), by rw [N.toU64Wrapping_spec ha, mod_mod_pow (by decide)]; rfl⟩
  split at h
  · subst_vars; cases h
    exact soon 31 (fun _ => m_wrapping ha) ⟨rfl, Nat.mod_lt _ (by decide), by rw [N.toU64Wrapping_spec ha]; rfl⟩
  · cases h
end Leanto.Backend.Rust.Rt
