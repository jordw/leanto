import Leanto.Backend.Go.GoRtStep
import Leanto.Backend.Go.GoRuntime
/-!
# The naturals of num.go

What each method of `Nat` that was read from num.go returns: what Go.lean proves right. `H ++ T`: a call may leave more in memory than there
was, and changes nothing of that.
-/
namespace Leanto.Backend.Go.Rt
open RuntimeGo HostGo
open Check.Read (X)
attribute [local congr] c_bind c_map

/-- A call of `f` in the memory `H` returns `vs`, and leaves `H'`. -/
def Returns (M : Mod) (H : Heap) (f : String) (us vs : List V) (H' : Heap) : Prop := ∃ k, ∀ n, k ≤ n → call n M H f us = some (vs, H')

def natV (n : GoNat) : V := .o "Nat" [("small", .i "uint64" n.small), ("big", match n.big with | none => .s [] | some m => .w m)]
def intV (n : GoInt) : V := .o "Int" [("small", .i "int64" n.small), ("big", match n.big with | none => .s [] | some m => .w m.natAbs)]

theorem at_natIsZero : rt.find? (·.name == "Nat.IsZero") = some (go_rt_function "Nat.IsZero") := by rfl
theorem at_natCmp : rt.find? (·.name == "Nat.Cmp") = some (go_rt_function "Nat.Cmp") := by rfl
theorem at_natLt : rt.find? (·.name == "Nat.Lt") = some (go_rt_function "Nat.Lt") := by rfl
theorem at_natLe : rt.find? (·.name == "Nat.Le") = some (go_rt_function "Nat.Le") := by rfl
theorem at_natAdd : rt.find? (·.name == "Nat.Add") = some (go_rt_function "Nat.Add") := by rfl
theorem at_natSub : rt.find? (·.name == "Nat.Sub") = some (go_rt_function "Nat.Sub") := by rfl
theorem at_natMul : rt.find? (·.name == "Nat.Mul") = some (go_rt_function "Nat.Mul") := by rfl
theorem at_natDiv : rt.find? (·.name == "Nat.Div") = some (go_rt_function "Nat.Div") := by rfl
theorem at_natMod : rt.find? (·.name == "Nat.Mod") = some (go_rt_function "Nat.Mod") := by rfl
theorem at_natToInt : rt.find? (·.name == "Nat.ToInt") = some (go_rt_function "Nat.ToInt") := by rfl
theorem at_natLow64 : rt.find? (·.name == "Nat.Low64") = some (go_rt_function "Nat.Low64") := by rfl
theorem at_natString : rt.find? (·.name == "Nat.String") = some (go_rt_function "Nat.String") := by rfl
theorem at_natInt : rt.find? (·.name == "Nat.Int") = some (go_rt_function "Nat.Int") := by rfl
theorem at_natUint64 : rt.find? (·.name == "Nat.Uint64") = some (go_rt_function "Nat.Uint64") := by rfl
theorem at_natOf : rt.find? (·.name == "NatOf") = some (go_rt_function "NatOf") := by rfl
theorem at_intOf : rt.find? (·.name == "IntOf") = some (go_rt_function "IntOf") := by rfl
theorem at_intView : rt.find? (·.name == "Int.view") = some (go_rt_function "Int.view") := by rfl
theorem at_intOwned : rt.find? (·.name == "intOwned") = some (go_rt_function "intOwned") := by rfl
theorem at_intAdd : rt.find? (·.name == "Int.Add") = some (go_rt_function "Int.Add") := by rfl
theorem at_intSub : rt.find? (·.name == "Int.Sub") = some (go_rt_function "Int.Sub") := by rfl
theorem at_intMul : rt.find? (·.name == "Int.Mul") = some (go_rt_function "Int.Mul") := by rfl
theorem at_intDiv : rt.find? (·.name == "Int.Div") = some (go_rt_function "Int.Div") := by rfl
theorem at_intMod : rt.find? (·.name == "Int.Mod") = some (go_rt_function "Int.Mod") := by rfl
theorem at_intCmp : rt.find? (·.name == "Int.Cmp") = some (go_rt_function "Int.Cmp") := by rfl
theorem at_intLt : rt.find? (·.name == "Int.Lt") = some (go_rt_function "Int.Lt") := by rfl
theorem at_intLe : rt.find? (·.name == "Int.Le") = some (go_rt_function "Int.Le") := by rfl
theorem at_intToNat : rt.find? (·.name == "Int.ToNat") = some (go_rt_function "Int.ToNat") := by rfl
theorem at_intNatAbs : rt.find? (·.name == "Int.NatAbs") = some (go_rt_function "Int.NatAbs") := by rfl
theorem at_absU : rt.find? (·.name == "absU") = some (go_rt_function "absU") := by rfl
theorem at_charOfNat : rt.find? (·.name == "CharOfNat") = some (go_rt_function "CharOfNat") := by rfl
theorem at_natOwned : rt.find? (·.name == "natOwned") = some (go_rt_function "natOwned") := by rfl
theorem at_natView : rt.find? (·.name == "Nat.view") = some (go_rt_function "Nat.view") := by rfl
theorem at_ownedWords : rt.find? (·.name == "ownedWords") = some (go_rt_function "ownedWords") := by rfl
theorem not_ours : rt.find? (·.name == "slices.Clone") = none ∧ rt.find? (·.name == "len") = none ∧ rt.find? (·.name == "cap") = none ∧ rt.find? (·.name == "var big.Int") = none
    ∧ rt.find? (·.name == "bits.Add64") = none ∧ rt.find? (·.name == "bits.Mul64") = none ∧ rt.find? (·.name == "strconv.FormatUint") = none ∧ rt.find? (·.name == "strconv.FormatInt") = none := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

theorem not_const : rtConsts.lookup "math.MaxInt64" = none ∧ rtConsts.lookup "math.MaxInt" = none ∧ rtConsts.lookup "math.MinInt64" = none ∧ rtConsts.lookup "bits.UintSize" = none ∧ rtConsts.lookup "true" = none
    ∧ rtConsts.lookup "false" = none ∧ rtConsts.lookup "nil" = none ∧ rtConsts.lookup "utf8.RuneSelf" = none ∧ rtConsts.lookup "utf8.UTFMax" = none ∧ rtConsts.lookup "noRoom" = none := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
theorem const_split : rtConsts.lookup "splitDigits" = some (.int 1024) := by rfl
theorem const_copied : rtConsts.lookup "copied" = some (.int 64) := by rfl
attribute [local irreducible] rt rtConsts words
set_option maxRecDepth 4000
variable {h : Nat → List V → Option V} {more : Nat → Nat} {alone : Bool}

theorem up {n k : Nat} (h : k ≤ n) : ∃ m, n = m + k := ⟨n - k, by omega⟩
theorem at_set {H : Heap} {a : Nat} {v w} (h : H[a]? = some v) : (H.set a w)[a]? = some w := by
  have := (List.getElem?_eq_some_iff.1 h).1; simp [this]

theorem natView_is {H : Heap} {a : Nat} (m : GoNat) (ha : H[a]? = some (.big 0 false)) {n : Nat} (hn : 20 ≤ n) :
    call n (rtMod h more alone) H "Nat.view" [natV m, .p a] = some ([.p a], H.set a (.big m.val m.big.isSome)) := by
  obtain ⟨n, rfl⟩ := up hn
  obtain ⟨s, b⟩ := m
  rw [call_is at_natView rfl]
  cases b with
  | none => runs [natV, GoNat.val, ha, bigM]
  | some b => runs [natV, GoNat.val, ha, bigM, builtin]
theorem ownedWords_int {H : Heap} {a : Nat} {z : Int} {v} (ha : H[a]? = some (.big z v)) (hz : 0 < z.natAbs) {n : Nat} (hn : 20 ≤ n) :
    call n (rtMod h more alone) H "ownedWords" [.p a] = some ([.w z.natAbs], H.set a (.big z true)) := by
  obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_ownedWords rfl]
  have p := at_set (w := .big z true) ha
  have q : ¬ z = 0 := by omega
  runs [not_ours, ha, p, bigM, builtin, memory, int, hz, q]
theorem ownedWords_is {H : Heap} {a m : Nat} {v} (ha : H[a]? = some (.big m v)) (hm : 0 < m) {n : Nat} (hn : 20 ≤ n) :
    call n (rtMod h more alone) H "ownedWords" [.p a] = some ([.w m], H.set a (.big m true)) := ownedWords_int ha (by omega) hn
/-- What `natOwned` and `intOwned` leave in the cell that they were given: a big number's words are the string's from then on. -/
def usedN (z : Int) : V := .big z (decide (18446744073709551616 ≤ z))
def usedI (z : Int) : V := .big z (decide (z < -9223372036854775808 ∨ 9223372036854775808 ≤ z))
theorem natOwned_small {m : Nat} (c : (m : Int) < 18446744073709551616) : natV (natOwned m) = .o "Nat" [("small", .i "uint64" m), ("big", .s [])] ∧ usedN m = .big m false := by
  refine ⟨?_, by unfold usedN; congr 1; simp; omega⟩
  unfold natOwned; rw [ite_eq_left (by omega)]; rfl
theorem natOwned_big {m : Nat} (c : ¬ (m : Int) < 18446744073709551616) : natV (natOwned m) = .o "Nat" [("small", .i "uint64" 0), ("big", .w m)] ∧ usedN m = .big m true := by
  refine ⟨?_, by unfold usedN; congr 1; simp; omega⟩
  unfold natOwned; rw [ite_eq_right (by omega)]; rfl
theorem set_same {H : Heap} {a : Nat} {v} (h : H[a]? = some v) : H.set a v = H := by
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 h; rw [← e]; exact List.set_getElem_self l
theorem natOwned_is {H : Heap} {a m : Nat} (ha : H[a]? = some (.big m false)) {n : Nat} (hn : 50 ≤ n) :
    call n (rtMod h more alone) H "natOwned" [.p a] = some ([natV (natOwned m)], H.set a (usedN m)) := by
  obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_natOwned rfl]
  by_cases c : (m : Int) < 18446744073709551616
  · rw [(natOwned_small c).1, (natOwned_small c).2, set_same ha]
    runs [ha, bigM, c]
  · rw [(natOwned_big c).1, (natOwned_big c).2]
    have o := fun k (hk : 20 ≤ k) => ownedWords_is (h := h) (more := more) (alone := alone) ha (by omega : 0 < m) hk
    simp only [rtMod] at o
    runs [ha, bigM, c, at_ownedWords, o]
/-- `natView_is`, by how the number is held. -/
theorem view_small {H : Heap} {a s n : Nat} (ha : H[a]? = some (.big 0 false)) (hn : 20 ≤ n) :
    call n ⟨rt, rtConsts, h, more, alone⟩ H "Nat.view" [.o "Nat" [("small", .i "uint64" s), ("big", .s [])], .p a] = some ([.p a], H.set a (.big s false)) := natView_is ⟨s, none⟩ ha hn
theorem view_big {H : Heap} {a s m n : Nat} (ha : H[a]? = some (.big 0 false)) (hn : 20 ≤ n) :
    call n ⟨rt, rtConsts, h, more, alone⟩ H "Nat.view" [.o "Nat" [("small", .i "uint64" s), ("big", .w m)], .p a] = some ([.p a], H.set a (.big m true)) := natView_is ⟨s, some m⟩ ha hn
theorem owned {H : Heap} {a n : Nat} {z : Int} (h0 : 0 ≤ z) (ha : H[a]? = some (.big z false)) (hn : 50 ≤ n) :
    call n ⟨rt, rtConsts, h, more, alone⟩ H "natOwned" [.p a] = some ([natV (natOwned z)], H.set a (usedN z)) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact natOwned_is ha hn
theorem owned2 {H T : Heap} {u v : V} {n : Nat} {z : Int} (h0 : 0 ≤ z) (hn : 50 ≤ n) :
    call n ⟨rt, rtConsts, h, more, alone⟩ (H ++ u :: v :: .big z false :: T) "natOwned" [.p (H.length + 2)] = some ([natV (natOwned z)], H ++ u :: v :: usedN z :: T) := by
  rw [owned h0 get2 hn, set2]
/-- The value that a function returns: it isn't a constant. -/
theorem typed_nat {t : String} {v : GoNat} : typed t (natV v) = some (natV v) := rfl
theorem typed_int {t : String} {v : GoInt} : typed t (intV v) = some (intV v) := rfl
theorem natV_is (s : Nat) : natV ⟨s, none⟩ = .o "Nat" [("small", .i "uint64" s), ("big", .s [])] := rfl
theorem natV_big (s m : Nat) : natV ⟨s, some m⟩ = .o "Nat" [("small", .i "uint64" s), ("big", .w m)] := rfl
macro "nums" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| runs [not_ours, not_const, var_big, get0, get1, get2, set0, set1, set2, bigM, memory, at_natView, at_natOwned, view_small, view_big, owned2, typed_nat, typed_int, $ts,*])
/-- Whether a cell isn't an `ext` that has bytes for more text (chars.go): what the numbers and lists put in memory is never one. -/
def calm : V → Bool
  | .o _ fs => match fs.lookup "size" with | none | some (.i _ 0) => true | _ => false
  | _ => true
/-- `H'` is `H`, with more in use. -/
def Ext (H H' : Heap) : Prop := ∃ T, H' = H ++ T ∧ T.all calm = true
theorem Ext.refl {H : Heap} : Ext H H := ⟨[], by simp, rfl⟩
theorem Ext.trans {H H' H'' : Heap} (a : Ext H H') (b : Ext H' H'') : Ext H H'' := by
  obtain ⟨T, rfl, x⟩ := a; obtain ⟨U, rfl, y⟩ := b; exact ⟨T ++ U, by simp, by rw [List.all_append, x, y]; rfl⟩
/-- A call that returns `v`, and changes nothing that was in memory. -/
def Gives (M : Mod) (H : Heap) (f : String) (us : List V) (v : V) : Prop := ∃ H', Ext H H' ∧ ∃ k, ∀ n, k ≤ n → call n M H f us = some ([v], H')
/-- With enough fuel, the fuel is a number of steps and some more. -/
theorem fuel {n k K : Nat} (h : k + K ≤ n) : ∃ m, n = m + K ∧ ∀ j, k ≤ m + j := ⟨n - K, by omega, by omega⟩
/-- What a call gives, for the code that makes it. -/
theorem Gives.use {H : Heap} {f us v} (h' : Gives (rtMod h more alone) H f us v) : ∃ H', Ext H H' ∧ ∃ k, ∀ m, (∀ j, k ≤ m + j) → ∀ j, call (m + j) ⟨rt, rtConsts, h, more, alone⟩ H f us = some ([v], H') :=
  let ⟨H', e, k, c⟩ := h'; ⟨H', e, k, fun _ hm j => c _ (hm j)⟩
theorem natCmp_is {H : Heap} (a b : GoNat) : Gives (rtMod h more alone) H "Nat.Cmp" [natV a, natV b] (.i "int" (natCmp a b)) := by
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  cases x <;> cases y
  · refine ⟨_, .refl, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_natCmp rfl]
    by_cases c : (s : Int) < t
    · have e : natCmp ⟨s, none⟩ ⟨t, none⟩ = -1 := by simp [natCmp]; omega
      rw [e]; nums [natV_is, c]
    · by_cases d : (t : Int) < s
      · have e : natCmp ⟨s, none⟩ ⟨t, none⟩ = 1 := by simp [natCmp]; omega
        rw [e]; nums [natV_is, c, d]
      · have e : natCmp ⟨s, none⟩ ⟨t, none⟩ = 0 := by simp [natCmp]; omega
        rw [e]; nums [natV_is, c, d]
  · rename_i m
    refine ⟨_, ⟨[.big s false, .big m true], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_natCmp rfl]
    have e : natCmp ⟨s, none⟩ ⟨t, some m⟩ = if (s : Int) < m then -1 else if (s : Int) = m then 0 else 1 := by simp [natCmp, bigCmp, GoNat.view, GoNat.val]; split <;> (try split) <;> (try split) <;> omega
    rw [e]; nums [natV_is, natV_big]
  · rename_i m
    refine ⟨_, ⟨[.big m true, .big t false], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_natCmp rfl]
    have e : natCmp ⟨s, some m⟩ ⟨t, none⟩ = if (m : Int) < t then -1 else if (m : Int) = t then 0 else 1 := by simp [natCmp, bigCmp, GoNat.view, GoNat.val]; split <;> (try split) <;> (try split) <;> omega
    rw [e]; nums [natV_is, natV_big]
  · rename_i m k
    refine ⟨_, ⟨[.big m true, .big k true], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_natCmp rfl]
    have e : natCmp ⟨s, some m⟩ ⟨t, some k⟩ = if (m : Int) < k then -1 else if (m : Int) = k then 0 else 1 := by simp [natCmp, bigCmp, GoNat.view, GoNat.val]; split <;> (try split) <;> (try split) <;> omega
    rw [e]; nums [natV_is, natV_big]
theorem natAdd_small {H : Heap} {s t : Nat} (c : s + t < 18446744073709551616) : Gives (rtMod h more alone) H "Nat.Add" [natV ⟨s, none⟩, natV ⟨t, none⟩] (natV (natAdd ⟨s, none⟩ ⟨t, none⟩)) := by
  refine ⟨_, .refl, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_natAdd rfl]
  have e : natAdd ⟨s, none⟩ ⟨t, none⟩ = ⟨s + t, none⟩ := by simp [natAdd, bitsAdd64, c, Nat.mod_eq_of_lt c]
  have c0 : ((s : Int) + t) / 18446744073709551616 = 0 := by omega
  have c1 : ((s : Int) + t) % 18446744073709551616 = s + t := by omega
  rw [e]
  nums [natV_is, builtin, c0, c1]
theorem natAdd_over {H : Heap} {s t : Nat} (ha : s < 18446744073709551616) (hb : t < 18446744073709551616) (c : ¬ s + t < 18446744073709551616) :
    Gives (rtMod h more alone) H "Nat.Add" [natV ⟨s, none⟩, natV ⟨t, none⟩] (natV (natAdd ⟨s, none⟩ ⟨t, none⟩)) := by
  refine ⟨_, ⟨[.big s false, .big t false, usedN (s + t)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_natAdd rfl]
  have e : natAdd ⟨s, none⟩ ⟨t, none⟩ = natOwned (s + t) := by
    have : (s + t) / 2 ^ 64 = 1 := by omega
    simp [natAdd, bitsAdd64, bigAdd, GoNat.view, GoNat.val, this]
  have c0 : ((s : Int) + t) / 18446744073709551616 = 1 := by omega
  have p : (0 : Int) ≤ s + t := by omega
  rw [e]
  nums [natV_is, builtin, c0, p]
theorem natAdd_is {H : Heap} {a b : GoNat} (ha : a.Ok) (hb : b.Ok) : Gives (rtMod h more alone) H "Nat.Add" [natV a, natV b] (natV (natAdd a b)) := by
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  cases x with
  | none => cases y with
    | none =>
      by_cases c : s + t < 18446744073709551616
      · exact natAdd_small c
      · exact natAdd_over ha hb c
    | some m =>
      refine ⟨_, ⟨[.big s false, .big m true, usedN (s + m)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
      have p : (0 : Int) ≤ s + m := by omega
      rw [call_is at_natAdd rfl, show natAdd ⟨s, none⟩ ⟨t, some m⟩ = natOwned (s + m) by simp [natAdd, bigAdd, GoNat.view, GoNat.val]]
      nums [natV_is, natV_big, p]
  | some k => cases y with
    | none =>
      refine ⟨_, ⟨[.big k true, .big t false, usedN (k + t)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
      have p : (0 : Int) ≤ k + t := by omega
      rw [call_is at_natAdd rfl, show natAdd ⟨s, some k⟩ ⟨t, none⟩ = natOwned (k + t) by simp [natAdd, bigAdd, GoNat.view, GoNat.val]]
      nums [natV_is, natV_big, p]
    | some m =>
      refine ⟨_, ⟨[.big k true, .big m true, usedN (k + m)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
      have p : (0 : Int) ≤ k + m := by omega
      rw [call_is at_natAdd rfl, show natAdd ⟨s, some k⟩ ⟨t, some m⟩ = natOwned (k + m) by simp [natAdd, bigAdd, GoNat.view, GoNat.val]]
      nums [natV_is, natV_big, p]
theorem natLt_is {H : Heap} (a b : GoNat) : Gives (rtMod h more alone) H "Nat.Lt" [natV a, natV b] (.b (decide (natCmp a b < 0))) := by
  obtain ⟨H', e, k, c⟩ := (natCmp_is (h := h) (more := more) (alone := alone) (H := H) a b).use
  refine ⟨H', e, k + 20, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
  rw [call_is at_natLt rfl]
  replace c := c n hm
  unfold natV at c ⊢
  runs [at_natCmp, c]
theorem natLe_is {H : Heap} (a b : GoNat) : Gives (rtMod h more alone) H "Nat.Le" [natV a, natV b] (.b (decide (natCmp a b ≤ 0))) := by
  obtain ⟨H', e, k, c⟩ := (natCmp_is (h := h) (more := more) (alone := alone) (H := H) a b).use
  refine ⟨H', e, k + 20, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
  rw [call_is at_natLe rfl]
  replace c := c n hm
  unfold natV at c ⊢
  runs [at_natCmp, c]
theorem natIsZero_is {H : Heap} (a : GoNat) : Gives (rtMod h more alone) H "Nat.IsZero" [natV a] (.b (natIsZero a)) := by
  refine ⟨_, .refl, 20, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  obtain ⟨s, x⟩ := a
  rw [call_is at_natIsZero rfl]
  cases x <;> runs [natV_is, natV_big, natIsZero, Bool.beq_eq_decide_eq]
/-- What two numbers are as big ones, in the cells that `view` was given. -/
def viewed (a : GoNat) : V := .big a.val a.big.isSome
theorem natSub_is {H : Heap} {a b : GoNat} (ha : a.Ok) (hb : b.Ok) : Gives (rtMod h more alone) H "Nat.Sub" [natV a, natV b] (natV (natSub a b)) := by
  obtain ⟨H', e, k, c⟩ := (natLt_is (h := h) (more := more) (alone := alone) (H := H) b a).use
  by_cases l : natCmp b a < 0
  · have l' := (natCmp_lt_iff b a).1 l
    simp only [l, decide_true] at c
    obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
    cases x with
    | none => cases y with
      | none =>
        simp only [GoNat.Ok, GoNat.val, Option.getD_none] at ha hb l'
        refine ⟨H', e, k + 50, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
        have q : natSub ⟨s, none⟩ ⟨t, none⟩ = ⟨s - t, none⟩ := by simp only [natSub, l, ite_true]
        replace c := c n hm
        have p : ((s - t : Nat) : Int) = (s : Int) - t := by omega
        have r : ((s : Int) - t) % 18446744073709551616 = s - t := by omega
        rw [call_is at_natSub rfl, q]
        simp only [natV_is, p] at c ⊢
        runs [at_natLt, c, r, wrap]
      | some y => simp only [GoNat.Ok, GoNat.val, Option.getD_none, Option.getD_some] at ha hb l'; omega
    | some x => cases y with
      | none =>
        simp only [GoNat.Ok, GoNat.val, Option.getD_none, Option.getD_some] at ha hb l'
        refine ⟨H' ++ [.big x true, .big t false, usedN (x - t)], e.trans ⟨_, rfl, rfl⟩, k + 200, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
        have p : (0 : Int) ≤ x - t := by omega
        have p' : t ≤ x := by omega
        have q : natSub ⟨s, some x⟩ ⟨t, none⟩ = natOwned (x - t) := by simp [natSub, l, bigSub, GoNat.view, GoNat.val]
        replace c := c n hm
        rw [call_is at_natSub rfl, q]
        simp only [natV_is, natV_big] at c ⊢
        nums [at_natLt, c, p, p']
      | some y =>
        simp only [GoNat.Ok, GoNat.val, Option.getD_none, Option.getD_some] at ha hb l'
        refine ⟨H' ++ [.big x true, .big y true, usedN (x - y)], e.trans ⟨_, rfl, rfl⟩, k + 200, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
        have p : (0 : Int) ≤ x - y := by omega
        have p' : y ≤ x := by omega
        have q : natSub ⟨s, some x⟩ ⟨t, some y⟩ = natOwned (x - y) := by simp [natSub, l, bigSub, GoNat.view, GoNat.val]
        replace c := c n hm
        rw [call_is at_natSub rfl, q]
        simp only [natV_is, natV_big] at c ⊢
        nums [at_natLt, c, p, p']
  · refine ⟨H', e, k + 50, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
    have q : natSub a b = ⟨0, none⟩ := by simp only [natSub, l, ite_false]
    replace c := c n hm
    rw [call_is at_natSub rfl, q]
    simp only [l, decide_false] at c
    unfold natV at c ⊢
    runs [at_natLt, c]
/-- The two ways that an operation on numbers goes: on the machine's, or on big ones. -/
theorem natMul_small {H : Heap} {s t : Nat} (c : s * t < 18446744073709551616) : Gives (rtMod h more alone) H "Nat.Mul" [natV ⟨s, none⟩, natV ⟨t, none⟩] (natV (natMul ⟨s, none⟩ ⟨t, none⟩)) := by
  refine ⟨_, .refl, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_natMul rfl]
  have e : natMul ⟨s, none⟩ ⟨t, none⟩ = ⟨s * t, none⟩ := by simp [natMul, bitsMul64, c, Nat.mod_eq_of_lt c]
  have c0 : ((s : Int) * t) / 18446744073709551616 = 0 := by rw [← Int.natCast_mul]; omega
  have c1 : ((s : Int) * t) % 18446744073709551616 = s * t := by rw [← Int.natCast_mul]; omega
  rw [e]
  nums [natV_is, builtin, c0, c1]
theorem natMul_over {H : Heap} {s t : Nat} (c : ¬ s * t < 18446744073709551616) : Gives (rtMod h more alone) H "Nat.Mul" [natV ⟨s, none⟩, natV ⟨t, none⟩] (natV (natMul ⟨s, none⟩ ⟨t, none⟩)) := by
  refine ⟨_, ⟨[.big s false, .big t false, usedN (s * t)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_natMul rfl]
  have e : natMul ⟨s, none⟩ ⟨t, none⟩ = natOwned (s * t) := by
    have : ¬ (s * t) / 2 ^ 64 = 0 := by omega
    simp only [natMul, bitsMul64, bigMul, GoNat.view, GoNat.val, this]; simp
  have c0 : ¬ ((s : Int) * t) / 18446744073709551616 = 0 := by rw [← Int.natCast_mul]; omega
  have p : (0 : Int) ≤ s * t := by rw [← Int.natCast_mul]; omega
  rw [e]
  nums [natV_is, builtin, c0, p]
theorem natMul_is {H : Heap} (a b : GoNat) : Gives (rtMod h more alone) H "Nat.Mul" [natV a, natV b] (natV (natMul a b)) := by
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  cases x with
  | none => cases y with
    | none =>
      by_cases c : s * t < 18446744073709551616
      · exact natMul_small c
      · exact natMul_over c
    | some m =>
      refine ⟨_, ⟨[.big s false, .big m true, usedN (s * m)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
      have p : (0 : Int) ≤ s * m := by rw [← Int.natCast_mul]; omega
      rw [call_is at_natMul rfl, show natMul ⟨s, none⟩ ⟨t, some m⟩ = natOwned (s * m) by simp [natMul, bigMul, GoNat.view, GoNat.val]]
      nums [natV_is, natV_big, p]
  | some k => cases y with
    | none =>
      refine ⟨_, ⟨[.big k true, .big t false, usedN (k * t)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
      have p : (0 : Int) ≤ k * t := by rw [← Int.natCast_mul]; omega
      rw [call_is at_natMul rfl, show natMul ⟨s, some k⟩ ⟨t, none⟩ = natOwned (k * t) by simp [natMul, bigMul, GoNat.view, GoNat.val]]
      nums [natV_is, natV_big, p]
    | some m =>
      refine ⟨_, ⟨[.big k true, .big m true, usedN (k * m)], rfl, rfl⟩, 200, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
      have p : (0 : Int) ≤ k * m := by rw [← Int.natCast_mul]; omega
      rw [call_is at_natMul rfl, show natMul ⟨s, some k⟩ ⟨t, some m⟩ = natOwned (k * m) by simp [natMul, bigMul, GoNat.view, GoNat.val]]
      nums [natV_is, natV_big, p]
theorem natDiv_zero {H : Heap} (a b : GoNat) (z : natIsZero b = true) : Gives (rtMod h more alone) H "Nat.Div" [natV a, natV b] (natV (natDiv a b)) := by
  obtain ⟨H', e, k, c⟩ := (natIsZero_is (h := h) (more := more) (alone := alone) (H := H) b).use
  refine ⟨H', e, k + 50, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
  have q : natDiv a b = ⟨0, none⟩ := by simp only [natDiv, z, ite_true]
  replace c := c n hm
  rw [call_is at_natDiv rfl, q]
  rw [z] at c
  unfold natV at c ⊢
  runs [at_natIsZero, c]
theorem natDiv_small {H : Heap} {s t : Nat} (ha : s < 18446744073709551616) (z : natIsZero ⟨t, none⟩ = false) : Gives (rtMod h more alone) H "Nat.Div" [natV ⟨s, none⟩, natV ⟨t, none⟩] (natV (natDiv ⟨s, none⟩ ⟨t, none⟩)) := by
  obtain ⟨H', e, k, c⟩ := (natIsZero_is (h := h) (more := more) (alone := alone) (H := H) ⟨t, none⟩).use
  refine ⟨H', e, k + 50, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
  have q : natDiv ⟨s, none⟩ ⟨t, none⟩ = ⟨s / t, none⟩ := by simp [natDiv, z]
  have t0 : ¬ t = 0 := by simp [natIsZero] at z; omega
  have r : (s : Int).tdiv t = ((s / t : Nat) : Int) := (Int.ofNat_tdiv s t).symm
  have b : s / t ≤ s := Nat.div_le_self s t
  replace c := c n hm
  rw [call_is at_natDiv rfl, q]
  rw [z] at c
  simp only [natV_is] at c ⊢
  generalize s / t = u at r b ⊢
  have w : wrap "uint64" (u : Int) = u := wrap_u (by omega) (by omega)
  runs [at_natIsZero, c, t0, r, w]
theorem natDiv_bigs {H : Heap} (a b : GoNat) (z : natIsZero b = false) (y : ¬ b.val = 0) (l : ¬ (a.big = none ∧ b.big = none)) :
    Gives (rtMod h more alone) H "Nat.Div" [natV a, natV b] (natV (natDiv a b)) := by
  obtain ⟨H', e, k, c⟩ := (natIsZero_is (h := h) (more := more) (alone := alone) (H := H) b).use
  refine ⟨H' ++ [viewed a, viewed b, usedN ((a.val : Int).tdiv b.val)], e.trans ⟨_, rfl, rfl⟩, k + 200, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
  have q : natDiv a b = natOwned ((a.val : Int).tdiv b.val) := by
    unfold natDiv; rw [ite_eq_right (by simp [z]), ite_eq_right l]; rfl
  replace c := c n hm
  rw [call_is at_natDiv rfl, q]
  rw [z] at c
  obtain ⟨s, x⟩ := a; obtain ⟨t, w⟩ := b
  have p : (0 : Int) ≤ ((GoNat.mk s x).val : Int).tdiv (GoNat.mk t w).val := by exact Int.tdiv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have p' : (0 : Int) ≤ ((GoNat.mk s x).val : Int) / (GoNat.mk t w).val := Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  cases x <;> cases w <;> simp only [natV_is, natV_big, viewed, GoNat.val, Option.getD_none, Option.getD_some, Option.isSome] at c p p' y l ⊢
  · simp at l
  all_goals nums [at_natIsZero, c, p, p', y]
theorem natDiv_is {H : Heap} {a b : GoNat} (ha : a.Ok) (hb : b.Ok) : Gives (rtMod h more alone) H "Nat.Div" [natV a, natV b] (natV (natDiv a b)) := by
  cases z : natIsZero b
  · by_cases l : a.big = none ∧ b.big = none
    · obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
      obtain ⟨rfl, rfl⟩ := l
      exact natDiv_small ha z
    · exact natDiv_bigs a b z (fun y => by rw [(natIsZero_iff hb).2 y] at z; cases z) l
  · exact natDiv_zero a b z
theorem natMod_zero {H : Heap} (a b : GoNat) (z : natIsZero b = true) : Gives (rtMod h more alone) H "Nat.Mod" [natV a, natV b] (natV (natMod a b)) := by
  obtain ⟨H', e, k, c⟩ := (natIsZero_is (h := h) (more := more) (alone := alone) (H := H) b).use
  refine ⟨H', e, k + 50, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
  have q : natMod a b = a := by simp only [natMod, z, ite_true]
  replace c := c n hm
  rw [call_is at_natMod rfl, q]
  rw [z] at c
  unfold natV at c ⊢
  runs [at_natIsZero, c]
theorem natMod_small {H : Heap} {s t : Nat} (ha : s < 18446744073709551616) (z : natIsZero ⟨t, none⟩ = false) : Gives (rtMod h more alone) H "Nat.Mod" [natV ⟨s, none⟩, natV ⟨t, none⟩] (natV (natMod ⟨s, none⟩ ⟨t, none⟩)) := by
  obtain ⟨H', e, k, c⟩ := (natIsZero_is (h := h) (more := more) (alone := alone) (H := H) ⟨t, none⟩).use
  refine ⟨H', e, k + 50, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
  have q : natMod ⟨s, none⟩ ⟨t, none⟩ = ⟨s % t, none⟩ := by simp [natMod, z]
  have t0 : ¬ t = 0 := by simp [natIsZero] at z; omega
  have r : (s : Int).tmod t = ((s % t : Nat) : Int) := (Int.ofNat_tmod s t).symm
  have b : s % t ≤ s := Nat.mod_le s t
  replace c := c n hm
  rw [call_is at_natMod rfl, q]
  rw [z] at c
  simp only [natV_is] at c ⊢
  generalize s % t = u at r b ⊢
  have w : wrap "uint64" (u : Int) = u := wrap_u (by omega) (by omega)
  runs [at_natIsZero, c, t0, r, w]
theorem natMod_bigs {H : Heap} (a b : GoNat) (z : natIsZero b = false) (y : ¬ b.val = 0) (l : ¬ (a.big = none ∧ b.big = none)) :
    Gives (rtMod h more alone) H "Nat.Mod" [natV a, natV b] (natV (natMod a b)) := by
  obtain ⟨H', e, k, c⟩ := (natIsZero_is (h := h) (more := more) (alone := alone) (H := H) b).use
  refine ⟨H' ++ [viewed a, viewed b, usedN ((a.val : Int).tmod b.val)], e.trans ⟨_, rfl, rfl⟩, k + 200, fun n hn => ?_⟩; obtain ⟨n, rfl, hm⟩ := fuel hn
  have q : natMod a b = natOwned ((a.val : Int).tmod b.val) := by
    unfold natMod; rw [ite_eq_right (by simp [z]), ite_eq_right l]; rfl
  replace c := c n hm
  rw [call_is at_natMod rfl, q]
  rw [z] at c
  obtain ⟨s, x⟩ := a; obtain ⟨t, w⟩ := b
  have p : (0 : Int) ≤ ((GoNat.mk s x).val : Int).tmod (GoNat.mk t w).val := by exact Int.tmod_nonneg _ (Int.natCast_nonneg _)
  cases x <;> cases w <;> simp only [natV_is, natV_big, viewed, GoNat.val, Option.getD_none, Option.getD_some, Option.isSome] at c p y l ⊢
  · simp at l
  all_goals nums [at_natIsZero, c, p, y]
theorem natMod_is {H : Heap} {a b : GoNat} (ha : a.Ok) (hb : b.Ok) : Gives (rtMod h more alone) H "Nat.Mod" [natV a, natV b] (natV (natMod a b)) := by
  cases z : natIsZero b
  · by_cases l : a.big = none ∧ b.big = none
    · obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
      obtain ⟨rfl, rfl⟩ := l
      exact natMod_small ha z
    · exact natMod_bigs a b z (fun y => by rw [(natIsZero_iff hb).2 y] at z; cases z) l
  · exact natMod_zero a b z
theorem natToInt_is {H : Heap} {a : GoNat} (ha : a.Ok) : Gives (rtMod h more alone) H "Nat.ToInt" [natV a] (intV (natToInt a)) := by
  obtain ⟨s, x⟩ := a
  cases x with
  | none =>
    by_cases c : (s : Int) ≤ 9223372036854775807
    · refine ⟨_, .refl, 50, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
      rw [call_is at_natToInt rfl, show natToInt ⟨s, none⟩ = ⟨s, none⟩ by simp [natToInt]; omega]
      have w : wrap "int64" (s : Int) = s := wrap_64 (by omega) (by omega)
      nums [natV_is, intV, c, convert, w]
    · refine ⟨_, ⟨[.big s true], rfl, rfl⟩, 50, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
      have p : 0 < s := by omega
      rw [call_is at_natToInt rfl, show natToInt ⟨s, none⟩ = ⟨1, some s⟩ by simp [natToInt]; omega]
      have o := fun k (hk : 20 ≤ k) => ownedWords_is (H := H ++ [.big s false]) (h := h) (more := more) (alone := alone) (a := H.length) get0 p hk
      simp only [rtMod, set0] at o
      nums [natV_is, intV, c, convert, at_ownedWords, o]
  | some m =>
    refine ⟨_, .refl, 50, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
    simp only [GoNat.Ok] at ha
    rw [call_is at_natToInt rfl, show natToInt ⟨s, some m⟩ = ⟨1, some m⟩ by simp [natToInt]]
    nums [natV_big, intV]
theorem natLow64_is {H : Heap} (a : GoNat) : Gives (rtMod h more alone) H "Nat.Low64" [natV a] (.i "uint64" (natLow64 a)) := by
  refine ⟨_, .refl, 50, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  obtain ⟨s, x⟩ := a
  rw [call_is at_natLow64 rfl]
  cases x with
  | none => nums [natV_is, natLow64]
  | some m =>
    have w : wrap "uint64" ((m : Int) % 18446744073709551616) = (m : Int) % 18446744073709551616 := wrap_u (by omega) (by omega)
    nums [natV_big, natLow64, GoNat.val, builtin, index, nat?, convert, w]
theorem natUint64_is {H : Heap} (a : GoNat) {n : Nat} (hn : 20 ≤ n) : call n (rtMod h more alone) H "Nat.Uint64" [natV a] = some ([.i "uint64" a.small, .b a.big.isNone], H) := by
  obtain ⟨n, rfl⟩ := up hn
  obtain ⟨s, x⟩ := a
  rw [call_is at_natUint64 rfl]
  cases x <;> runs [natV_is, natV_big]
theorem natInt_at {H : Heap} (a : GoNat) (hb : a.big = none) (hs : a.small ≤ 9223372036854775807) : ∀ n, 50 ≤ n → call n (rtMod h more alone) H "Nat.Int" [natV a] = some ([int a.small], H) := by
  intro n hn; obtain ⟨n, rfl⟩ := up hn
  obtain ⟨s, x⟩ := a
  subst hb
  have c : ¬ (9223372036854775807 : Int) < s := by simp only at hs; omega
  have w : wrap "int" (s : Int) = s := wrap_int (by omega) (by omega)
  rw [call_is at_natInt rfl]
  nums [natV_is, int, convert, c, w]
theorem natInt_is {H : Heap} (a : GoNat) (hb : a.big = none) (hs : a.small ≤ 9223372036854775807) : Gives (rtMod h more alone) H "Nat.Int" [natV a] (int a.small) := ⟨_, .refl, 50, natInt_at a hb hs⟩
theorem natString_is {H : Heap} (a : GoNat) (ha : a.Ok) : Gives (rtMod h more alone) H "Nat.String" [natV a] (.s (goNatString a).toList) := by
  rw [goNatString_spec ha]
  obtain ⟨s, x⟩ := a
  cases x with
  | none =>
    refine ⟨_, .refl, 50, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_natString rfl]
    nums [natV_is, builtin, GoNat.val]
    exact Nat.toList_repr
  | some m =>
    refine ⟨_, ⟨[.big m true], rfl, rfl⟩, 50, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_natString rfl]
    nums [natV_big, GoNat.val]
    exact Nat.toList_repr
theorem natOf_at {H : Heap} {s : Nat} : ∀ n, 20 ≤ n → call n (rtMod h more alone) H "NatOf" [.i "uint64" s] = some ([natV ⟨s, none⟩], H) := by
  intro n hn; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_natOf rfl]; runs [natV_is]
theorem natOf_is {H : Heap} {s : Nat} : Gives (rtMod h more alone) H "NatOf" [.i "uint64" s] (natV ⟨s, none⟩) := ⟨_, .refl, 20, natOf_at⟩
theorem charOfNat_is {H : Heap} (a : GoNat) : Gives (rtMod h more alone) H "CharOfNat" [natV a] (.i "rune" (goCharOfNat a)) := by
  refine ⟨_, .refl, 60, fun n hn => ?_⟩; obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_charOfNat rfl]
  have u := fun {j} (hj : 20 ≤ j) => natUint64_is (h := h) (more := more) (alone := alone) (H := H) a hj
  simp only [rtMod] at u
  obtain ⟨s, x⟩ := a
  cases x with
  | some m =>
    rw [show goCharOfNat ⟨s, some m⟩ = 0 by simp [goCharOfNat, natUint64]]
    unfold natV at u ⊢
    simp only [Option.isNone] at u
    nums [at_natUint64, u]
  | none =>
    unfold natV at u ⊢
    simp only [Option.isNone] at u
    have g : goCharOfNat ⟨s, none⟩ = if s < 0xD800 ∨ (s > 0xDFFF ∧ s ≤ 0x10FFFF) then s else 0 := by simp [goCharOfNat, natUint64]
    rw [g]
    by_cases c1 : (s : Int) < 55296
    · have w : wrap "rune" (s : Int) = s := wrap_r (by omega) (by omega)
      rw [ite_eq_left (by omega)]; nums [at_natUint64, u, c1, w, convert]
    · by_cases c2 : (57343 : Int) < s
      · by_cases c3 : (s : Int) ≤ 1114111
        · have w : wrap "rune" (s : Int) = s := wrap_r (by omega) (by omega)
          rw [ite_eq_left (by omega)]; nums [at_natUint64, u, c1, c2, c3, w, convert]
        · rw [ite_eq_right (by omega)]; nums [at_natUint64, u, c1, c2, c3]
      · rw [ite_eq_right (by omega)]; nums [at_natUint64, u, c1, c2]
end Leanto.Backend.Go.Rt
