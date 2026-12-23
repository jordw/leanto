import Leanto.Backend.Go.GoRtNat
/-!
# The integers of num.go

What each method of `Int` that was read from num.go returns: what Go.lean proves right.
-/
namespace Leanto.Backend.Go.Rt
open RuntimeGo HostGo
open Check.Read (X)
attribute [local congr] c_bind c_map
attribute [local irreducible] rt rtConsts words
set_option maxRecDepth 4000
variable {h : Nat → List V → Option V} {more : Nat → Nat} {alone : Bool}

/-! ## `Int` -/

theorem intV_is (s : Int) : intV ⟨s, none⟩ = .o "Int" [("small", .i "int64" s), ("big", .s [])] := rfl
theorem intV_big (s m : Int) : intV ⟨s, some m⟩ = .o "Int" [("small", .i "int64" s), ("big", .w m.natAbs)] := rfl
theorem intView_small {H : Heap} {a n : Nat} {s : Int} (ha : H[a]? = some (.big 0 false)) (hn : 20 ≤ n) :
    call n ⟨rt, rtConsts, h, more, alone⟩ H "Int.view" [.o "Int" [("small", .i "int64" s), ("big", .s [])], .p a] = some ([.p a], H.set a (.big s false)) := by
  obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intView rfl]; nums [ha]
theorem intView_neg {H : Heap} {a m n : Nat} (ha : H[a]? = some (.big 0 false)) (hn : 30 ≤ n) :
    call n ⟨rt, rtConsts, h, more, alone⟩ H "Int.view" [.o "Int" [("small", .i "int64" (-1)), ("big", .w m)], .p a] = some ([.p a], H.set a (.big (-m) true)) := by
  obtain ⟨n, rfl⟩ := up hn
  have p := at_set (w := .big (m : Int) true) ha
  rw [call_is at_intView rfl]; nums [ha, builtin, p, isAt]
theorem intView_pos {H : Heap} {a m n : Nat} (ha : H[a]? = some (.big 0 false)) (hn : 30 ≤ n) :
    call n ⟨rt, rtConsts, h, more, alone⟩ H "Int.view" [.o "Int" [("small", .i "int64" 1), ("big", .w m)], .p a] = some ([.p a], H.set a (.big m true)) := by
  obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intView rfl]; nums [ha, builtin]
theorem intOwned_is {H : Heap} {a n : Nat} {z : Int} (ha : H[a]? = some (.big z false)) (hn : 60 ≤ n) :
    call n ⟨rt, rtConsts, h, more, alone⟩ H "intOwned" [.p a] = some ([intV (intOwned z)], H.set a (usedI z)) := by
  obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intOwned rfl]
  by_cases c : -9223372036854775808 ≤ z ∧ z < 9223372036854775808
  · have e : intOwned z = ⟨z, none⟩ := by unfold intOwned; rw [ite_eq_left (by omega)]
    have u : usedI z = .big z false := by unfold usedI; congr 1; simp; omega
    rw [e, u, set_same ha]
    nums [ha, c, intV_is]
  · have e : intOwned z = ⟨if 0 < z then 1 else -1, some z⟩ := by unfold intOwned; rw [ite_eq_right (by omega)]
    have u : usedI z = .big z true := by unfold usedI; congr 1; simp; omega
    have o := fun k (hk : 20 ≤ k) => ownedWords_int (h := h) (more := more) (alone := alone) ha (by omega : 0 < z.natAbs) hk
    simp only [rtMod] at o
    rw [e, u]
    by_cases p : 0 < z
    · rw [ite_eq_left p, intV_big]
      nums [ha, c, at_ownedWords, o, Int.sign_eq_one_of_pos p, convert]
    · rw [ite_eq_right p, intV_big]
      nums [ha, c, at_ownedWords, o, Int.sign_eq_neg_one_of_neg (by omega : z < 0), convert]
theorem intView_big {H : Heap} {a n : Nat} {s m : Int} (ok : (GoInt.mk s (some m)).Ok) (ha : H[a]? = some (.big 0 false)) (hn : 30 ≤ n) :
    call n ⟨rt, rtConsts, h, more, alone⟩ H "Int.view" [.o "Int" [("small", .i "int64" s), ("big", .w m.natAbs)], .p a] = some ([.p a], H.set a (.big m true)) := by
  simp only [GoInt.Ok] at ok
  by_cases c : 0 < m
  · rw [ite_eq_left c] at ok; rw [ok.2, intView_pos ha hn, show ((m.natAbs : Nat) : Int) = m by omega]
  · rw [ite_eq_right c] at ok; rw [ok.2, intView_neg ha hn, show -((m.natAbs : Nat) : Int) = m by omega]
theorem intOwned2 {H T : Heap} {u v : V} {n : Nat} {z : Int} (hn : 60 ≤ n) :
    call n ⟨rt, rtConsts, h, more, alone⟩ (H ++ u :: v :: .big z false :: T) "intOwned" [.p (H.length + 2)] = some ([intV (intOwned z)], H ++ u :: v :: usedI z :: T) := by
  rw [intOwned_is get2 hn, set2]
theorem wrap_eq (x : Int) : wrap "int64" x = wrap64 x := by simp [wrap, wrap64]
macro "ints" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| nums [at_intView, at_intOwned, intView_small, intView_big, intOwned2, $ts,*])
def viewedI (a : GoInt) : V := .big a.val a.big.isSome
theorem intAdd_big {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) (l : ¬ (a.big = none ∧ b.big = none)) :
    Gives (rtMod h more alone) H "Int.Add" [intV a, intV b] (intV (intOwned (a.val + b.val))) := by
  refine ⟨_, ⟨[viewedI a, viewedI b, usedI (a.val + b.val)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intAdd rfl]
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  cases x <;> cases y <;> simp only [intV_is, intV_big, viewedI, GoInt.val, Option.getD_none, Option.getD_some, Option.isSome] at l ⊢
  · simp at l
  all_goals ints [ha, hb]
theorem intAdd_small {H : Heap} {s t : Int} : Gives (rtMod h more alone) H "Int.Add" [intV ⟨s, none⟩, intV ⟨t, none⟩] (intV (intAdd ⟨s, none⟩ ⟨t, none⟩)) := by
  by_cases c : decide (s < wrap64 (s + t)) = decide (0 < t)
  · refine ⟨_, .refl, 100, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
    have q : intAdd ⟨s, none⟩ ⟨t, none⟩ = ⟨wrap64 (s + t), none⟩ := by unfold intAdd; rw [ite_eq_left ⟨rfl, rfl⟩]; exact ite_eq_left c
    have c' := beq_iff_eq.2 c
    rw [call_is at_intAdd rfl, q]
    ints [intV_is, wrap_eq, c, c']
  · refine ⟨_, ⟨[.big s false, .big t false, usedI (s + t)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
    have q : intAdd ⟨s, none⟩ ⟨t, none⟩ = intOwned (s + t) := by unfold intAdd; rw [ite_eq_left ⟨rfl, rfl⟩]; exact ite_eq_right c
    have c' := beq_eq_false_iff_ne.2 c
    rw [call_is at_intAdd rfl, q]
    ints [intV_is, wrap_eq, c, c']
theorem intAdd_is {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) : Gives (rtMod h more alone) H "Int.Add" [intV a, intV b] (intV (intAdd a b)) := by
  by_cases l : a.big = none ∧ b.big = none
  · obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b; obtain ⟨rfl, rfl⟩ := l; exact intAdd_small
  · rw [show intAdd a b = intOwned (a.val + b.val) by unfold intAdd; rw [ite_eq_right l]; rfl]; exact intAdd_big ha hb l
theorem intSub_big {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) (l : ¬ (a.big = none ∧ b.big = none)) :
    Gives (rtMod h more alone) H "Int.Sub" [intV a, intV b] (intV (intOwned (a.val - b.val))) := by
  refine ⟨_, ⟨[viewedI a, viewedI b, usedI (a.val - b.val)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intSub rfl]
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  cases x <;> cases y <;> simp only [intV_is, intV_big, viewedI, GoInt.val, Option.getD_none, Option.getD_some, Option.isSome] at l ⊢
  · simp at l
  all_goals ints [ha, hb]
theorem intSub_small {H : Heap} {s t : Int} : Gives (rtMod h more alone) H "Int.Sub" [intV ⟨s, none⟩, intV ⟨t, none⟩] (intV (intSub ⟨s, none⟩ ⟨t, none⟩)) := by
  by_cases c : decide (wrap64 (s - t) < s) = decide (0 < t)
  · refine ⟨_, .refl, 100, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
    have q : intSub ⟨s, none⟩ ⟨t, none⟩ = ⟨wrap64 (s - t), none⟩ := by unfold intSub; rw [ite_eq_left ⟨rfl, rfl⟩]; exact ite_eq_left c
    have c' := beq_iff_eq.2 c
    rw [call_is at_intSub rfl, q]
    ints [intV_is, wrap_eq, c, c']
  · refine ⟨_, ⟨[.big s false, .big t false, usedI (s - t)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
    have q : intSub ⟨s, none⟩ ⟨t, none⟩ = intOwned (s - t) := by unfold intSub; rw [ite_eq_left ⟨rfl, rfl⟩]; exact ite_eq_right c
    have c' := beq_eq_false_iff_ne.2 c
    rw [call_is at_intSub rfl, q]
    ints [intV_is, wrap_eq, c, c']
theorem intSub_is {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) : Gives (rtMod h more alone) H "Int.Sub" [intV a, intV b] (intV (intSub a b)) := by
  by_cases l : a.big = none ∧ b.big = none
  · obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b; obtain ⟨rfl, rfl⟩ := l; exact intSub_small
  · rw [show intSub a b = intOwned (a.val - b.val) by unfold intSub; rw [ite_eq_right l]; rfl]; exact intSub_big ha hb l
theorem absU_is {H : Heap} {x : Int} (h1 : -9223372036854775808 < x) (h2 : x < 9223372036854775808) {n : Nat} (hn : 20 ≤ n) :
    call n ⟨rt, rtConsts, h, more, alone⟩ H "absU" [.i "int64" x] = some ([.i "uint64" (absU x)], H) := by
  obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_absU rfl]
  by_cases c : x < 0
  · have w : wrap "int64" (-x) = -x := wrap_64 (by omega) (by omega)
    have w' : wrap "uint64" (-x) = -x := wrap_u (by omega) (by omega)
    have q : ((absU x : Nat) : Int) = -x := by simp only [absU, c, ite_true]; omega
    ints [c, w, w', q, convert]
  · have w' : wrap "uint64" x = x := wrap_u (by omega) (by omega)
    have q : ((absU x : Nat) : Int) = x := by simp only [absU, c, ite_false]; omega
    ints [c, w', q, convert]
theorem absU_min {H : Heap} {n : Nat} (hn : 20 ≤ n) :
    call n ⟨rt, rtConsts, h, more, alone⟩ H "absU" [.i "int64" (-9223372036854775808)] = some ([.i "uint64" 9223372036854775808], H) := by
  obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_absU rfl]
  have w : wrap "int64" 9223372036854775808 = -9223372036854775808 := rfl
  have w' : wrap "uint64" (-9223372036854775808) = 9223372036854775808 := rfl
  ints [w, w', convert]
theorem intCmp_small {H : Heap} {s t : Int} : Gives (rtMod h more alone) H "Int.Cmp" [intV ⟨s, none⟩, intV ⟨t, none⟩] (.i "int" (intCmp ⟨s, none⟩ ⟨t, none⟩)) := by
  refine ⟨_, .refl, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intCmp rfl]
  by_cases c : s < t
  · have e : intCmp ⟨s, none⟩ ⟨t, none⟩ = -1 := by simp [intCmp]; omega
    rw [e]; ints [intV_is, c]
  · by_cases d : t < s
    · have e : intCmp ⟨s, none⟩ ⟨t, none⟩ = 1 := by simp [intCmp]; omega
      rw [e]; ints [intV_is, c, d]
    · have e : intCmp ⟨s, none⟩ ⟨t, none⟩ = 0 := by simp [intCmp]; omega
      rw [e]; ints [intV_is, c, d]
theorem intCmp_big {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) (l : ¬ (a.big = none ∧ b.big = none)) :
    Gives (rtMod h more alone) H "Int.Cmp" [intV a, intV b] (.i "int" (if a.val < b.val then -1 else if a.val = b.val then 0 else 1)) := by
  refine ⟨_, ⟨[viewedI a, viewedI b], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intCmp rfl]
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  cases x <;> cases y <;> simp only [intV_is, intV_big, viewedI, GoInt.val, Option.getD_none, Option.getD_some, Option.isSome] at l ⊢
  · simp at l
  all_goals (ints [ha, hb]; split <;> (try split) <;> simp [*])
theorem intCmp_is {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) : Gives (rtMod h more alone) H "Int.Cmp" [intV a, intV b] (.i "int" (intCmp a b)) := by
  by_cases l : a.big = none ∧ b.big = none
  · obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b; obtain ⟨rfl, rfl⟩ := l; exact intCmp_small
  · rw [show intCmp a b = if a.val < b.val then -1 else if a.val = b.val then 0 else 1 by
      unfold intCmp bigCmp GoInt.view; rw [ite_eq_right l]; split <;> (try split) <;> (try split) <;> omega]
    exact intCmp_big ha hb l
theorem intLt_is {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) : Gives (rtMod h more alone) H "Int.Lt" [intV a, intV b] (.b (decide (intCmp a b < 0))) := by
  obtain ⟨H', e, k, c⟩ := (intCmp_is (h := h) (more := more) (alone := alone) (H := H) ha hb).use
  refine ⟨H', e, k + 20, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
  rw [call_is at_intLt rfl]
  replace c := c n hm
  unfold intV at c ⊢
  runs [at_intCmp, c]
theorem intLe_is {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) : Gives (rtMod h more alone) H "Int.Le" [intV a, intV b] (.b (decide (intCmp a b ≤ 0))) := by
  obtain ⟨H', e, k, c⟩ := (intCmp_is (h := h) (more := more) (alone := alone) (H := H) ha hb).use
  refine ⟨H', e, k + 20, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
  rw [call_is at_intLe rfl]
  replace c := c n hm
  unfold intV at c ⊢
  runs [at_intCmp, c]
theorem intMul_big {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) (l : ¬ (a.big = none ∧ b.big = none)) :
    Gives (rtMod h more alone) H "Int.Mul" [intV a, intV b] (intV (intOwned (a.val * b.val))) := by
  refine ⟨_, ⟨[viewedI a, viewedI b, usedI (a.val * b.val)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intMul rfl]
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  cases x <;> cases y <;> simp only [intV_is, intV_big, viewedI, GoInt.val, Option.getD_none, Option.getD_some, Option.isSome] at l ⊢
  · simp at l
  all_goals ints [ha, hb]
/-- Of the smallest number, whose size is no number of 64 bits, or where the product is none. -/
theorem intMul_min {H : Heap} {s t : Int} (c : s = -9223372036854775808 ∨ t = -9223372036854775808) :
    Gives (rtMod h more alone) H "Int.Mul" [intV ⟨s, none⟩, intV ⟨t, none⟩] (intV (intOwned (s * t))) := by
  refine ⟨_, ⟨[.big s false, .big t false, usedI (s * t)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intMul rfl]
  by_cases d : s = -9223372036854775808
  · ints [intV_is, d]
  · ints [intV_is, d, c.resolve_left d]
theorem intMul_over {H : Heap} {s t : Int} (hs : -9223372036854775808 < s ∧ s < 9223372036854775808) (ht : -9223372036854775808 < t ∧ t < 9223372036854775808)
    (c : ¬ absU s * absU t ≤ 9223372036854775807) : Gives (rtMod h more alone) H "Int.Mul" [intV ⟨s, none⟩, intV ⟨t, none⟩] (intV (intOwned (s * t))) := by
  refine ⟨_, ⟨[.big s false, .big t false, usedI (s * t)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intMul rfl]
  have a1 : ¬ s = -9223372036854775808 := by omega
  have a2 : ¬ t = -9223372036854775808 := by omega
  by_cases d : absU s * absU t < 18446744073709551616
  · have e1 : ((absU s : Int) * absU t) / 18446744073709551616 = 0 := by rw [← Int.natCast_mul]; omega
    have e2 : ¬ ((absU s : Int) * absU t) % 18446744073709551616 ≤ 9223372036854775807 := by rw [← Int.natCast_mul]; omega
    ints [intV_is, a1, a2, at_absU, absU_is, hs, ht, builtin, e1, e2]
  · have e1 : ¬ ((absU s : Int) * absU t) / 18446744073709551616 = 0 := by rw [← Int.natCast_mul]; omega
    ints [intV_is, a1, a2, at_absU, absU_is, hs, ht, builtin, e1]
theorem intMul_fits {H : Heap} {s t : Int} (hs : -9223372036854775808 < s ∧ s < 9223372036854775808) (ht : -9223372036854775808 < t ∧ t < 9223372036854775808)
    (c : absU s * absU t ≤ 9223372036854775807) : Gives (rtMod h more alone) H "Int.Mul" [intV ⟨s, none⟩, intV ⟨t, none⟩] (intV ⟨if decide (s < 0) = decide (t < 0) then ((absU s * absU t : Nat) : Int) else -((absU s * absU t : Nat) : Int), none⟩) := by
  refine ⟨_, .refl, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intMul rfl]
  have a1 : ¬ s = -9223372036854775808 := by omega
  have a2 : ¬ t = -9223372036854775808 := by omega
  have e1 : ((absU s : Int) * absU t) / 18446744073709551616 = 0 := by rw [← Int.natCast_mul]; omega
  have e2 : ((absU s : Int) * absU t) % 18446744073709551616 = (absU s * absU t : Nat) := by rw [← Int.natCast_mul]; omega
  generalize absU s * absU t = p at c e2 ⊢
  have e3 : (p : Int) ≤ 9223372036854775807 := by omega
  have w1 : wrap "int64" (p : Int) = p := wrap_64 (by omega) (by omega)
  have w2 : wrap "int64" (-(p : Int)) = -p := wrap_64 (by omega) (by omega)
  by_cases u : s < 0 <;> by_cases v : t < 0 <;> ints [intV_is, a1, a2, at_absU, absU_is, hs, ht, builtin, e1, e2, e3, u, v, convert, w1, w2]
theorem intMul_is {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) : Gives (rtMod h more alone) H "Int.Mul" [intV a, intV b] (intV (intMul a b)) := by
  by_cases l : a.big = none ∧ b.big = none
  · obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b; obtain ⟨rfl, rfl⟩ := l
    simp only [GoInt.Ok] at ha hb
    by_cases c : s = -9223372036854775808 ∨ t = -9223372036854775808
    · rw [show intMul ⟨s, none⟩ ⟨t, none⟩ = intOwned (s * t) by unfold intMul; rw [ite_eq_right (by rintro ⟨-, -, u, v⟩; simp only at u v; omega)]; rfl]
      exact intMul_min c
    · have hs : -9223372036854775808 < s ∧ s < 9223372036854775808 := by omega
      have ht : -9223372036854775808 < t ∧ t < 9223372036854775808 := by omega
      have q : intMul ⟨s, none⟩ ⟨t, none⟩ = if absU s * absU t / 2 ^ 64 = 0 ∧ absU s * absU t % 2 ^ 64 ≤ 2 ^ 63 - 1 then
          (if decide (s < 0) = decide (t < 0) then ⟨((absU s * absU t % 2 ^ 64 : Nat) : Int), none⟩ else ⟨-((absU s * absU t % 2 ^ 64 : Nat) : Int), none⟩) else intOwned (s * t) := by
        unfold intMul; rw [ite_eq_left ⟨rfl, rfl, by simp only; omega, by simp only; omega⟩]; rfl
      by_cases d : absU s * absU t ≤ 9223372036854775807
      · rw [q, ite_eq_left ⟨by omega, by omega⟩, Nat.mod_eq_of_lt (by omega)]
        have r := intMul_fits (h := h) (more := more) (alone := alone) (H := H) hs ht d
        split <;> rename_i e <;> simp only [e, ite_true, ite_false] at r <;> exact r
      · rw [q, ite_eq_right (by omega)]; exact intMul_over hs ht d
  · rw [show intMul a b = intOwned (a.val * b.val) by unfold intMul; rw [ite_eq_right (fun u => l ⟨u.1, u.2.1⟩)]; rfl]; exact intMul_big ha hb l

theorem tmod_range {s t : Int} (hs : -9223372036854775808 ≤ s ∧ s < 9223372036854775808) : -9223372036854775808 ≤ s.tmod t ∧ s.tmod t < 9223372036854775808 := by
  have b : (s.tmod t).natAbs ≤ s.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_le ..
  rcases Int.le_total 0 s with p | p
  · have := Int.tmod_nonneg t p; omega
  · have : 0 ≤ (-s).tmod t := Int.tmod_nonneg t (by omega)
    rw [Int.neg_tmod] at this; omega
theorem tdiv_range {s t : Int} (hs : -9223372036854775808 ≤ s ∧ s < 9223372036854775808) (ne : ¬ (s = -9223372036854775808 ∧ t = -1)) : -9223372036854775808 ≤ s.tdiv t ∧ s.tdiv t < 9223372036854775808 := by
  have e : (s.tdiv t).natAbs = s.natAbs / t.natAbs := Int.natAbs_tdiv ..
  have b : s.natAbs / t.natAbs ≤ s.natAbs := Nat.div_le_self ..
  by_cases m : s = -9223372036854775808
  · by_cases o : t = 1
    · subst o; rw [Int.tdiv_one]; exact hs
    · by_cases z : t = 0
      · subst z; simp
      · have : s.natAbs / t.natAbs ≤ s.natAbs / 2 := Nat.div_le_div_left (by omega) (by omega)
        omega
  · omega
/-- The remainder isn't below 0 where the quotient has no room for the 1 that it then gets. -/
theorem fix_range {s t : Int} (hs : -9223372036854775808 ≤ s ∧ s < 9223372036854775808) (ne : ¬ (s = -9223372036854775808 ∧ t = -1)) (r : s.tmod t < 0) :
    (0 < t → -9223372036854775808 ≤ s.tdiv t - 1) ∧ (¬ 0 < t → s.tdiv t + 1 < 9223372036854775808) := by
  have e : (s.tdiv t).natAbs = s.natAbs / t.natAbs := Int.natAbs_tdiv ..
  have o : t.natAbs ≠ 1 := by intro o; have : t = 1 ∨ t = -1 := by omega
                              rcases this with rfl | rfl <;> simp at r
  have z : t.natAbs ≠ 0 ∨ s.tdiv t = 0 := by by_cases z : t = 0; exact .inr (by subst z; simp); exact .inl (by omega)
  rcases z with z | z
  · have : s.natAbs / t.natAbs ≤ s.natAbs / 2 := Nat.div_le_div_left (by omega) (by omega)
    omega
  · omega
theorem intDiv_zero {H : Heap} (a : GoInt) : Gives (rtMod h more alone) H "Int.Div" [intV a, intV ⟨0, none⟩] (intV ⟨0, none⟩) := by
  refine ⟨_, .refl, 100, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intDiv rfl]
  obtain ⟨s, x⟩ := a
  cases x <;> ints [intV_is, intV_big]
theorem intMod_zero {H : Heap} (a : GoInt) : Gives (rtMod h more alone) H "Int.Mod" [intV a, intV ⟨0, none⟩] (intV a) := by
  refine ⟨_, .refl, 100, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intMod rfl]
  obtain ⟨s, x⟩ := a
  cases x <;> ints [intV_is, intV_big]
set_option maxHeartbeats 1000000 in
theorem intDiv_small {H : Heap} {s t : Int} (hs : -9223372036854775808 ≤ s ∧ s < 9223372036854775808) (z : ¬ t = 0) (ne : ¬ (s = -9223372036854775808 ∧ t = -1)) :
    Gives (rtMod h more alone) H "Int.Div" [intV ⟨s, none⟩, intV ⟨t, none⟩] (intV (if s.tmod t < 0 then (if 0 < t then ⟨s.tdiv t - 1, none⟩ else ⟨s.tdiv t + 1, none⟩) else ⟨s.tdiv t, none⟩)) := by
  refine ⟨_, .refl, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intDiv rfl]
  have w1 : wrap "int64" (s.tdiv t) = s.tdiv t := wrap_64 (tdiv_range hs ne).1 (tdiv_range hs ne).2
  have w2 : wrap "int64" (s.tmod t) = s.tmod t := wrap_64 (tmod_range hs).1 (tmod_range hs).2
  have f := fix_range (t := t) hs ne
  have g := tdiv_range (t := t) hs ne
  generalize e1 : s.tdiv t = q at *
  generalize e2 : s.tmod t = r at *
  by_cases c : r < 0
  · by_cases d : 0 < t
    · have w3 : wrap "int64" (q - 1) = q - 1 := wrap_64 ((f c).1 d) (by omega)
      by_cases m : s = -9223372036854775808
      · have o : ¬ t = -1 := fun o => ne ⟨m, o⟩
        ints [intV_is, z, eq_true m, o, e1, e2, w1, w2, w3, c, d]
      · ints [intV_is, z, m, e1, e2, w1, w2, w3, c, d]
    · have w3 : wrap "int64" (q + 1) = q + 1 := wrap_64 (by omega) ((f c).2 d)
      by_cases m : s = -9223372036854775808
      · have o : ¬ t = -1 := fun o => ne ⟨m, o⟩
        ints [intV_is, z, eq_true m, o, e1, e2, w1, w2, w3, c, d]
      · ints [intV_is, z, m, e1, e2, w1, w2, w3, c, d]
  · by_cases m : s = -9223372036854775808
    · have o : ¬ t = -1 := fun o => ne ⟨m, o⟩
      ints [intV_is, z, eq_true m, o, e1, e2, w1, w2, c]
    · ints [intV_is, z, m, e1, e2, w1, w2, c]
theorem intDiv_min {H : Heap} : Gives (rtMod h more alone) H "Int.Div" [intV ⟨-9223372036854775808, none⟩, intV ⟨-1, none⟩] (intV (intOwned 9223372036854775808)) := by
  refine ⟨_, ⟨[.big (-9223372036854775808) false, .big (-1) false, usedI 9223372036854775808], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intDiv rfl]
  ints [intV_is]
theorem intDiv_big {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) (z : ¬ b.val = 0) (l : ¬ (a.big = none ∧ b.big = none)) :
    Gives (rtMod h more alone) H "Int.Div" [intV a, intV b] (intV (intOwned (a.val / b.val))) := by
  refine ⟨_, ⟨[viewedI a, viewedI b, usedI (a.val / b.val)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intDiv rfl]
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  cases x <;> cases y <;> simp only [intV_is, intV_big, viewedI, GoInt.val, Option.getD_none, Option.getD_some, Option.isSome] at l z ⊢
  · simp at l
  all_goals ints [ha, hb, z]
theorem intMod_big {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) (z : ¬ b.val = 0) (l : ¬ (a.big = none ∧ b.big = none)) :
    Gives (rtMod h more alone) H "Int.Mod" [intV a, intV b] (intV (intOwned (a.val % b.val))) := by
  refine ⟨_, ⟨[viewedI a, viewedI b, usedI (a.val % b.val)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intMod rfl]
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  cases x <;> cases y <;> simp only [intV_is, intV_big, viewedI, GoInt.val, Option.getD_none, Option.getD_some, Option.isSome] at l z ⊢
  · simp at l
  all_goals ints [ha, hb, z]
set_option maxHeartbeats 1000000 in
theorem intMod_small {H : Heap} {s t : Int} (hs : -9223372036854775808 ≤ s ∧ s < 9223372036854775808) (ht : -9223372036854775808 ≤ t ∧ t < 9223372036854775808) (z : ¬ t = 0) (o : ¬ t = -1) :
    Gives (rtMod h more alone) H "Int.Mod" [intV ⟨s, none⟩, intV ⟨t, none⟩] (intV (if s.tmod t < 0 then (if 0 < t then ⟨s.tmod t + t, none⟩ else ⟨s.tmod t - t, none⟩) else ⟨s.tmod t, none⟩)) := by
  refine ⟨_, .refl, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intMod rfl]
  have g := tmod_range (t := t) hs
  have w2 : wrap "int64" (s.tmod t) = s.tmod t := wrap_64 g.1 g.2
  generalize e2 : s.tmod t = r at *
  by_cases c : r < 0
  · by_cases d : 0 < t
    · have w3 : wrap "int64" (r + t) = r + t := wrap_64 (by omega) (by omega)
      ints [intV_is, z, o, e2, w2, w3, c, d]
    · have w3 : wrap "int64" (r - t) = r - t := wrap_64 (by omega) (by omega)
      ints [intV_is, z, o, e2, w2, w3, c, d]
  · ints [intV_is, z, o, e2, w2, c]
theorem intMod_one {H : Heap} {s : Int} : Gives (rtMod h more alone) H "Int.Mod" [intV ⟨s, none⟩, intV ⟨-1, none⟩] (intV (intOwned (s % (-1)))) := by
  refine ⟨_, ⟨[.big s false, .big (-1) false, usedI (s % (-1))], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intMod rfl]
  ints [intV_is]
/-- A number other than 0 in either form isn't one that `Int.Div` takes for 0. -/
theorem zero_or {b : GoInt} (hb : b.Ok) : b = ⟨0, none⟩ ∧ intIsZero b = true ∨ ¬ b.val = 0 ∧ intIsZero b = false := by
  obtain ⟨t, y⟩ := b
  cases y with
  | none =>
    by_cases z : t = 0
    · subst z; exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨z, by simp [intIsZero, z]⟩
  | some m => refine .inr ⟨fun e => ?_, ?_⟩ <;> simp [GoInt.Ok, GoInt.val, intIsZero] at * <;> omega
theorem intDiv_is {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) : Gives (rtMod h more alone) H "Int.Div" [intV a, intV b] (intV (intDiv a b)) := by
  rcases zero_or hb with ⟨rfl, _⟩ | ⟨z, nz⟩
  · exact intDiv_zero a
  by_cases l : a.big = none ∧ b.big = none
  · obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b; obtain ⟨rfl, rfl⟩ := l
    simp only [GoInt.Ok] at ha hb
    by_cases m : s = -9223372036854775808 ∧ t = -1
    · obtain ⟨rfl, rfl⟩ := m; exact intDiv_min
    · rw [show intDiv ⟨s, none⟩ ⟨t, none⟩ = _ by unfold intDiv; rw [nz, ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl, m⟩]]
      exact intDiv_small (by omega) z m
  · rw [show intDiv a b = intOwned (a.val / b.val) by unfold intDiv; rw [nz, ite_eq_right (by simp), ite_eq_right fun u => l ⟨u.1, u.2.1⟩]; rfl]
    exact intDiv_big ha hb z l
theorem intMod_is {H : Heap} {a b : GoInt} (ha : a.Ok) (hb : b.Ok) : Gives (rtMod h more alone) H "Int.Mod" [intV a, intV b] (intV (intMod a b)) := by
  rcases zero_or hb with ⟨rfl, _⟩ | ⟨z, nz⟩
  · exact intMod_zero a
  by_cases l : a.big = none ∧ b.big = none
  · obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b; obtain ⟨rfl, rfl⟩ := l
    simp only [GoInt.Ok] at ha hb
    by_cases m : t = -1
    · subst m; exact intMod_one
    · rw [show intMod ⟨s, none⟩ ⟨t, none⟩ = _ by unfold intMod; rw [nz, ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl, m⟩]]
      exact intMod_small (by omega) (by omega) z m
  · rw [show intMod a b = intOwned (a.val % b.val) by unfold intMod; rw [nz, ite_eq_right (by simp), ite_eq_right fun u => l ⟨u.1, u.2.1⟩]; rfl]
    exact intMod_big ha hb z l
theorem intNatAbs_small {H : Heap} {s : Int} (h1 : -9223372036854775808 ≤ s) (h2 : s < 9223372036854775808) : Gives (rtMod h more alone) H "Int.NatAbs" [intV ⟨s, none⟩] (natV ⟨absU s, none⟩) := by
  refine ⟨_, .refl, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intNatAbs rfl]
  by_cases m : s = -9223372036854775808
  · subst m; ints [intV_is, natV_is, at_absU, absU_min, show absU (-9223372036854775808) = 9223372036854775808 by rfl]
  · have h1' : -9223372036854775808 < s := by omega
    ints [intV_is, natV_is, at_absU, absU_is, h1', h2]
theorem intNatAbs_big {H : Heap} {s m : Int} : Gives (rtMod h more alone) H "Int.NatAbs" [intV ⟨s, some m⟩] (natV (if m.natAbs < 2 ^ 64 then ⟨m.natAbs, none⟩ else ⟨0, some m.natAbs⟩)) := by
  refine ⟨_, ⟨[.big m.natAbs true], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intNatAbs rfl, intV_big]
  generalize m.natAbs = k
  by_cases c : (k : Int) < 18446744073709551616
  · rw [ite_eq_left (by omega)]; ints [natV_is, builtin, c]
  · rw [ite_eq_right (by omega)]; ints [natV_big, builtin, c]
theorem intNatAbs_is {H : Heap} {a : GoInt} (ha : a.Ok) : Gives (rtMod h more alone) H "Int.NatAbs" [intV a] (natV (intNatAbs a)) := by
  obtain ⟨s, x⟩ := a
  cases x with
  | none => exact intNatAbs_small ha.1 ha.2
  | some m => exact intNatAbs_big
theorem intToNat_is {H : Heap} {a : GoInt} (ha : a.Ok) : Gives (rtMod h more alone) H "Int.ToNat" [intV a] (natV (intToNat a)) := by
  by_cases c : a.small < 0
  · refine ⟨_, .refl, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_intToNat rfl, show intToNat a = ⟨0, none⟩ by unfold intToNat; exact ite_eq_left c]
    obtain ⟨s, x⟩ := a
    cases x <;> ints [intV_is, intV_big, natV_is, show s < 0 from c]
  · obtain ⟨H', e, k, r⟩ := (intNatAbs_is (h := h) (more := more) (alone := alone) (H := H) ha).use
    refine ⟨H', e, k + 20, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
    rw [call_is at_intToNat rfl, show intToNat a = intNatAbs a by unfold intToNat; exact ite_eq_right c]
    replace r := r n hm
    obtain ⟨s, x⟩ := a
    unfold intV at r ⊢
    cases x <;> simp only at r c ⊢ <;> ints [at_intNatAbs, r, c]
theorem intOf_is {H : Heap} {s : Int} : Gives (rtMod h more alone) H "IntOf" [.i "int64" s] (intV ⟨s, none⟩) := by
  refine ⟨_, .refl, 20, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_intOf rfl]; runs [intV_is]
end Leanto.Backend.Go.Rt
