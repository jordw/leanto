import Leanto.Backend.Go.GoRtInt
/-!
# The lists and slices of rt.go

What each function that was read from rt.go returns, of lists and slices whose elements it knows nothing of. None of them changes what was in memory.
-/
namespace Leanto.Backend.Go.Rt
open RuntimeGo HostGo
open Model (Val)
open Check.Read (X)
attribute [local congr] c_bind c_map

theorem at_cons : rt.find? (·.name == "Cons") = some (go_rt_function "Cons") := by rfl
theorem at_some : rt.find? (·.name == "Some") = some (go_rt_function "Some") := by rfl
theorem at_pairOf : rt.find? (·.name == "PairOf") = some (go_rt_function "PairOf") := by rfl
theorem at_same : rt.find? (·.name == "Same") = some (go_rt_function "Same") := by rfl
theorem at_strLt : rt.find? (·.name == "StrLt") = some (go_rt_function "StrLt") := by rfl
theorem at_cells : rt.find? (·.name == "cells") = some (go_rt_function "cells") := by rfl
theorem at_len : rt.find? (·.name == "Len") = some (go_rt_function "Len") := by rfl
theorem at_setAt : rt.find? (·.name == "SetAt") = some (go_rt_function "SetAt") := by rfl
theorem at_push : rt.find? (·.name == "Push") = some (go_rt_function "Push") := by rfl
theorem at_ofList : rt.find? (·.name == "OfList") = some (go_rt_function "OfList") := by rfl
theorem at_toList : rt.find? (·.name == "ToList") = some (go_rt_function "ToList") := by rfl
theorem at_reverse : rt.find? (·.name == "Reverse") = some (go_rt_function "Reverse") := by rfl
theorem at_reverseOnto : rt.find? (·.name == "ReverseOnto") = some (go_rt_function "ReverseOnto") := by rfl
theorem at_append : rt.find? (·.name == "Append") = some (go_rt_function "Append") := by rfl
theorem at_clampIndex : rt.find? (·.name == "clampIndex") = some (go_rt_function "clampIndex") := by rfl
theorem at_slice : rt.find? (·.name == "Slice") = some (go_rt_function "Slice") := by rfl
theorem no_list : rt.find? (·.name == "make []List") = none ∧ rt.find? (·.name == "make []T") = none ∧ rt.find? (·.name == "len") = none ∧ rt.find? (·.name == "cell") = none ∧ rt.find? (·.name == "append") = none
    ∧ rt.find? (·.name == "copy") = none ∧ rt.find? (·.name == "slice3") = none ∧ rt.find? (·.name == "utf8.DecodeRuneInString") = none := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
attribute [local irreducible] rt rtConsts words
set_option maxRecDepth 4000
variable {h : Nat → List V → Option V} {more : Nat → Nat} {alone : Bool} {H : Heap}
macro "slices" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| runs [st_for, st_range, no_list, not_const, get0, set0, nat?, length, int, isAt, $ts,*])
macro "lists" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| slices [memory, $ts,*])

/-! ## How a list and a slice are held -/

/-- `w` is a list of `xs`: cells, each with the address of the next. -/
inductive Lst (H : Heap) : List Val → V → Prop
  | nil : Lst H [] .nil
  | cons {x xs a t} : H[a]? = some (.o "List" [("Head", .any x), ("Tail", t)]) → Lst H xs t → Lst H (x :: xs) (.p a)
theorem Lst.addr {H : Heap} : ∀ {xs w}, Lst H xs w → w = .nil ∨ ∃ a, w = .p a
  | _, _, .nil => .inl rfl
  | _, _, .cons _ _ => .inr ⟨_, rfl⟩
/-- `w` is a slice of `xs`. -/
def Slc (H : Heap) (xs : List Val) (w : V) : Prop := xs.length < 1152921504606846976 ∧ ∃ a cap, w = .sl a xs.length cap ∧ (xs.length ≤ cap) ∧ a + xs.length ≤ H.length ∧ ∀ i (hi : i < xs.length), H[a + i]? = some (.any xs[i])
theorem at_app {H T : Heap} {a : Nat} {v : V} (h : H[a]? = some v) : (H ++ T)[a]? = some v := by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
theorem Ext.at_ {H H' : Heap} (e : Ext H H') {a : Nat} {v : V} (h : H[a]? = some v) : H'[a]? = some v := by
  obtain ⟨T, rfl, _⟩ := e; exact at_app h
theorem Ext.len {H H' : Heap} (e : Ext H H') : H.length ≤ H'.length := by obtain ⟨T, rfl, _⟩ := e; simp
theorem Lst.ext {H H' : Heap} (e : Ext H H') : ∀ {xs w}, Lst H xs w → Lst H' xs w
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (e.at_ h) (t.ext e)
theorem Slc.ext {H H' : Heap} (e : Ext H H') {xs w} : Slc H xs w → Slc H' xs w := fun ⟨n, a, c, hw, l, b, g⟩ => ⟨n, a, c, hw, l, Nat.le_trans b e.len, fun i hi => e.at_ (g i hi)⟩
/-- A call of `f` returns one value, which is as `P` says, and changes nothing that was in memory. -/
def Makes (M : Mod) (H : Heap) (f : String) (us : List V) (P : Heap → V → Prop) : Prop := ∃ H' w, Ext H H' ∧ P H' w ∧ ∃ k, ∀ n, k ≤ n → call n M H f us = some ([w], H')

/-! ## Cells one after another -/

def tab (n : Nat) (f : Nat → V) : Heap := (List.range n).map f
theorem tab_len {n f} : (tab n f).length = n := by simp [tab]
theorem ext_tab {n f} (hf : ∀ i, calm (f i) = true) : Ext H (H ++ tab n f) := ⟨_, rfl, by simp [tab, hf]⟩
theorem tab_get {n f i} (hi : i < n) : (H ++ tab n f)[H.length + i]? = some (f i) := by simp [tab, hi]
theorem tab_put {n f i v} : (tab n f).set i v = tab n (fun j => if j = i then v else f j) := by
  apply List.ext_getElem? fun j => ?_
  rw [List.getElem?_set]; simp only [tab, List.length_map, List.length_range, List.getElem?_map]
  by_cases c : i = j
  · subst c; by_cases d : i < n
    · simp [d]
    · simp [d]
  · rw [ite_eq_right c]; by_cases d : j < n
    · simp [d, Ne.symm c]
    · simp [d]
theorem tab_congr {n f g} (e : ∀ i, i < n → f i = g i) : tab n f = tab n g := List.map_congr_left fun i hi => e i (List.mem_range.1 hi)
def listCell (x : V) (t : V) : V := .o "List" [("Head", x), ("Tail", t)]
theorem tab_const {n} {v : V} : List.replicate n v = tab n fun _ => v := by simp [tab, List.map_const']
/-- What `cells` has made when `k` is next. -/
def linked (L k : Nat) (j : Nat) : V := listCell (.any .unset) (if j + 1 < k then .p (L + (j + 1)) else .nil)

theorem linked_last {L k : Nat} (h1 : 1 ≤ k) : linked L k (k - 1) = .o "List" [("Head", .any .unset), ("Tail", .nil)] := by
  unfold linked listCell; rw [ite_eq_right (by omega)]
theorem cells_loop {n : Nat} {r : Env} (hn : n < 1152921504606846976) : ∀ (m k : Nat), n - k ≤ m → 1 ≤ k → k ≤ n → ∀ j, m + 40 ≤ j →
    loop j (rtMod h more alone) (H ++ tab n (linked H.length k)) (("i", .i "int" k) :: ("c", .sl H.length n n) :: ("n", .i "int" n) :: r) (.bin "<" (.id "i") (.id "n")) [.set [.id "i"] [.bin "+" (.id "i") (.int 1)]]
      [.set [.mem (.idx (.id "c") (.bin "-" (.id "i") (.int 1))) "Tail"] [.un "&" (.idx (.id "c") (.id "i"))]] =
      some (.next (("i", .i "int" n) :: ("c", .sl H.length n n) :: ("n", .i "int" n) :: r) (H ++ tab n (linked H.length n)))
  | m, k, hm, h1, hk, j, hj => by
    obtain ⟨j, rfl⟩ := up (show 40 ≤ j by omega)
    by_cases c : k < n
    · match m with
      | 0 => omega
      | m + 1 =>
        have ih := cells_loop (r := r) hn m (k + 1) (by omega) (by omega) (by omega) (j + 39) (by omega)
        have w1 : wrap "int" ((k : Int) - 1) = ((k - 1 : Nat) : Int) := by rw [wrap_int (by omega) (by omega)]; omega
        have w2 : wrap "int" ((k : Int) + 1) = ((k + 1 : Nat) : Int) := by rw [wrap_int (by omega) (by omega)]; omega
        have c' : (k : Int) < n := by omega
        have c1 : k - 1 < n := by omega
        have g := tab_get (H := H) (n := n) (f := linked H.length k) c1
        have e : (tab n (linked H.length k)).set (k - 1) (.o "List" [("Head", .any .unset), ("Tail", .p (H.length + k))]) = tab n (linked H.length (k + 1)) := by
          rw [tab_put]; refine tab_congr fun i hi => ?_
          by_cases u : i = k - 1
          · subst u; rw [ite_eq_left rfl]; unfold linked listCell; rw [ite_eq_left (by omega), show k - 1 + 1 = k by omega]
          · rw [ite_eq_right u]; unfold linked
            by_cases v : i + 1 < k
            · rw [ite_eq_left v, ite_eq_left (by omega)]
            · rw [ite_eq_right v, ite_eq_right (by omega)]
        rw [linked_last h1] at g
        rw [← ih, loop]
        lists [c, c', w1, w2, c1, g, e]
    · obtain rfl : k = n := by omega
      rw [loop]; lists []
theorem cells_is {n : Nat} (h1 : 1 ≤ n) (hn : n < 1152921504606846976) {j : Nat} (hj : n + 100 ≤ j) :
    call j ⟨rt, rtConsts, h, more, alone⟩ H "cells" [.i "int" n] = some ([.sl H.length n n], H ++ tab n (linked H.length n)) := by
  obtain ⟨j, rfl⟩ := up (show 100 ≤ j by omega)
  have lp := fun i (hi : 60 ≤ i) => cells_loop (h := h) (more := more) (alone := alone) (H := H) (r := []) hn n 1 (by omega) (Nat.le_refl _) h1 (j + i) (by omega)
  have e : H ++ List.replicate n (.o "List" [("Head", .any .unset), ("Tail", .nil)]) = H ++ tab n (linked H.length 1) := by
    rw [tab_const]; congr 1
  simp only [rtMod, Int.natCast_one] at lp
  rw [call_is at_cells rfl]
  lists [builtin, e, lp]

/-! ## Making lists -/

theorem cons_is {xs : List Val} {x : Val} {w : V} (l : Lst H xs w) : Makes (rtMod h more alone) H "Cons" [.any x, w] fun H' u => Lst H' (x :: xs) u := by
  have e : Ext H (H ++ [.o "List" [("Head", .any x), ("Tail", w)]]) := ⟨_, rfl, rfl⟩
  refine ⟨_, _, e, .cons get0 (l.ext e), 40, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up hn
  have mk : make "List" [("", .any x), ("", w)] H = some (.o "List" [("Head", .any x), ("Tail", w)], H) := by rfl
  have t : typeds ["T", "*List"] [.any x, w] = some [.any x, w] := by cases l <;> rfl
  rw [call_is (M := rtMod h more alone) at_cons t]
  cases l <;> lists [mk]
theorem some_is {x : Val} : Makes (rtMod h more alone) H "Some" [.any x] fun H' u => ∃ a, u = .p a ∧ H'[a]? = some (.any x) := by
  refine ⟨_, _, ⟨[.any x], rfl, rfl⟩, ⟨_, rfl, get0⟩, 40, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_some rfl]; lists []
theorem pairOf_is {x y : Val} : Makes (rtMod h more alone) H "PairOf" [.any x, .any y] fun _ u => u = .o "Pair" [("A", .any x), ("B", .any y)] := by
  refine ⟨_, _, .refl, rfl, 40, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up hn
  have mk : make "Pair" [("", .any x), ("", .any y)] H = some (.o "Pair" [("A", .any x), ("B", .any y)], H) := by rfl
  rw [call_is at_pairOf rfl]; lists [mk]
theorem same_is {x : Val} : Makes (rtMod h more alone) H "Same" [.any x] fun _ u => u = .any x := by
  refine ⟨_, _, .refl, rfl, 40, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up hn
  rw [call_is at_same rfl]; lists []

/-! ## Along a list -/

theorem walk : ∀ (xs : List Val) {w : V} {c : Nat} {r : Env}, r.lookup "nil" = none → Lst H xs w → c + xs.length < 1152921504606846976 → ∀ j, xs.length + 40 ≤ j →
    loop j (rtMod h more alone) H (("k", w) :: ("n", .i "int" c) :: r) (.bin "!=" (.id "k") (.id "nil")) [.set [.id "k"] [.mem (.id "k") "Tail"]] [.set [.id "n"] [.bin "+" (.id "n") (.int 1)]] =
      some (.next (("k", .nil) :: ("n", .i "int" (c + xs.length : Nat)) :: r) H)
  | [], w, c, r, hr, l, hc, j, hj => by
    obtain ⟨j, rfl⟩ := up (show 40 ≤ j by omega)
    cases l; rw [loop]; lists [hr]
  | x :: xs, w, c, r, hr, l, hc, j, hj => by
    simp only [List.length_cons] at hc hj
    obtain ⟨j, rfl⟩ := up (show 40 ≤ j by omega)
    cases l with | cons a t =>
    have ih := walk xs (c := c + 1) (r := r) hr t (by omega) (j + 39) (by omega)
    have w2 : wrap "int" ((c : Int) + 1) = ((c + 1 : Nat) : Int) := by rw [wrap_int (by omega) (by omega)]; omega
    rw [List.length_cons, show c + (xs.length + 1) = c + 1 + xs.length by omega, ← ih, loop]
    rcases t.addr with rfl | ⟨b, rfl⟩ <;> lists [a, w2, hr]
/-- The cells from `L` on, with these heads, the last before `t`. -/
def filled (L n : Nat) (v : Nat → Val) (t : V) (j : Nat) : V := listCell (.any (v j)) (if j + 1 < n then .p (L + (j + 1)) else t)
theorem lst_filled {n : Nat} {v t ys} (l : Lst (H ++ tab n (filled H.length n v t)) ys t) : ∀ (zs : List Val) (k : Nat), k + zs.length = n → (∀ i (hi : i < zs.length), zs[i] = v (k + i)) →
    Lst (H ++ tab n (filled H.length n v t)) (zs ++ ys) (if k < n then .p (H.length + k) else t)
  | [], k, hk, _ => by rw [ite_eq_right (by simp at hk; omega)]; exact l
  | z :: zs, k, hk, hv => by
    simp only [List.length_cons] at hk
    have ih := lst_filled l zs (k + 1) (by omega) fun i hi => by have := hv (i + 1) (by simpa using hi); rw [List.getElem_cons_succ] at this; rw [this]; congr 1; omega
    rw [ite_eq_left (by omega)]
    refine .cons ?_ ih
    rw [tab_get (by omega)]; have := hv 0 (by simp); simp only [List.getElem_cons_zero, Nat.add_zero] at this
    rw [this]; rfl
theorem lst_all {xs ys : List Val} {v t} (ne : xs ≠ []) (hv : ∀ i (hi : i < xs.length), xs[i] = v i) (l : Lst H ys t) :
    Lst (H ++ tab xs.length (filled H.length xs.length v t)) (xs ++ ys) (.p H.length) := by
  have := lst_filled (n := xs.length) (l.ext (ext_tab fun _ => rfl)) xs 0 (by omega) (fun i hi => by rw [hv i hi]; congr 1; omega)
  rwa [ite_eq_left (List.length_pos_iff.2 ne)] at this
/-- One more head. -/
theorem fill {L n k : Nat} {v : Nat → Val} {t : V} {x : Val} : (tab n (filled L n v t)).set k (.o "List" [("Head", .any x), ("Tail", if k + 1 < n then .p (L + (k + 1)) else t)]) =
    tab n (filled L n (fun j => if j = k then x else v j) t) := by
  rw [tab_put]; refine tab_congr fun i _ => ?_
  by_cases u : i = k
  · subst u; unfold filled listCell; rw [ite_eq_left rfl]; dsimp only; rw [ite_eq_left rfl]
  · unfold filled; rw [ite_eq_right u]; dsimp only; rw [ite_eq_right u]
theorem linked_filled {L n : Nat} : tab n (linked L n) = tab n (filled L n (fun _ => .unset) .nil) := rfl
theorem last_filled {L n : Nat} {v t t'} (hn : 1 ≤ n) : (tab n (filled L n v t)).set (n - 1) (.o "List" [("Head", .any (v (n - 1))), ("Tail", t')]) = tab n (filled L n v t') := by
  rw [tab_put]; refine tab_congr fun i hi => ?_
  by_cases u : i = n - 1
  · subst u; unfold filled listCell; rw [ite_eq_left rfl, ite_eq_right (by omega)]
  · unfold filled; rw [ite_eq_right u, ite_eq_left (by omega), ite_eq_left (by omega)]
theorem filled_get {n k : Nat} {v t} (hk : k < n) : (H ++ tab n (filled H.length n v t))[H.length + k]? = some (.o "List" [("Head", .any (v k)), ("Tail", if k + 1 < n then .p (H.length + (k + 1)) else t)]) := tab_get hk

/-! ## Between lists and slices -/

theorem toList_loop {n cap a : Nat} {xs : List Val} {r : Env} (hn : xs.length = n) (hs : ∀ i (hi : i < xs.length), H[a + i]? = some (.any xs[i])) :
    ∀ (m k : Nat) (v : Nat → Val), n - k ≤ m → k ≤ n → (∀ i (hi : i < xs.length), i < k → v i = xs[i]) → ∀ j, m + 40 ≤ j →
    ∃ v', (∀ i (hi : i < xs.length), v' i = xs[i]) ∧ each j (rtMod h more alone) (H ++ tab n (filled H.length n v .nil)) (("c", .sl H.length n n) :: ("xs", .sl a n cap) :: r) "i" "_" a n k
      [.set [.mem (.idx (.id "c") (.id "i")) "Head"] [.idx (.id "xs") (.id "i")]] = some (.next (("c", .sl H.length n n) :: ("xs", .sl a n cap) :: r) (H ++ tab n (filled H.length n v' .nil)))
  | m, k, v, hm, hk, hv, j, hj => by
    obtain ⟨j, rfl⟩ := up (show 40 ≤ j by omega)
    by_cases c : k < n
    · match m with
      | 0 => omega
      | m + 1 =>
        have hk' : k < xs.length := by omega
        obtain ⟨v', h1, h2⟩ := toList_loop (r := r) (cap := cap) hn hs m (k + 1) (fun j => if j = k then xs[k] else v j) (by omega) (by omega)
          (fun i hi l => by by_cases u : i = k <;> simp [u]; exact hv i hi (by omega)) (j + 39) (by omega)
        refine ⟨v', h1, ?_⟩
        have g : (H ++ tab n (filled H.length n v .nil))[a + k]? = some (.any xs[k]) := (at_app (hs k hk'))
        have g' := filled_get (H := H) (v := v) (t := .nil) c
        have f := fill (L := H.length) (n := n) (k := k) (v := v) (t := .nil) (x := xs[k])
        rw [← h2, each]
        lists [c, g, g', f, index]
    · refine ⟨v, fun i hi => hv i hi (by omega), ?_⟩
      rw [each]; lists [c]
theorem toList_is {xs : List Val} {w : V} (s : Slc H xs w) : Makes (rtMod h more alone) H "ToList" [w] fun H' u => Lst H' xs u := by
  obtain ⟨hz, a, cap, rfl, hc, hb, hs⟩ := s
  by_cases ne : xs = []
  · subst ne
    refine ⟨_, _, .refl, .nil, 60, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_toList rfl]; lists [builtin]
  · have h1 := List.length_pos_iff.2 ne
    obtain ⟨v', hv, lp⟩ : ∃ v' : Nat → Val, (∀ i (hi : i < xs.length), v' i = xs[i]) ∧ ∀ j, xs.length + 40 ≤ j → each j (rtMod h more alone) (H ++ tab xs.length (filled H.length xs.length (fun _ => .unset) .nil)) [("c", .sl H.length xs.length xs.length), ("xs", .sl a xs.length cap)] "i" "_" a xs.length 0
      [.set [.mem (.idx (.id "c") (.id "i")) "Head"] [.idx (.id "xs") (.id "i")]] = some (.next [("c", .sl H.length xs.length xs.length), ("xs", .sl a xs.length cap)] (H ++ tab xs.length (filled H.length xs.length v' .nil))) := by
      refine ⟨fun i => xs.getD i .unset, fun i hi => by simp [hi], fun j hj => ?_⟩
      obtain ⟨v', h1, h2⟩ := toList_loop (h := h) (more := more) (alone := alone) (r := []) (cap := cap) rfl hs xs.length 0 (fun _ => .unset) (by omega) (by omega) (fun i _ l => by omega) j hj
      rw [h2, show tab xs.length (filled H.length xs.length v' .nil) = tab xs.length (filled H.length xs.length (fun i => xs.getD i .unset) .nil) from
        tab_congr fun i hi => by unfold filled; rw [h1 i hi]; dsimp only; rw [show xs.getD i .unset = xs[i] by simp [hi]]]
    have l := lst_all (H := H) (ys := []) (v := v') (t := .nil) ne (fun i hi => (hv i hi).symm) .nil
    rw [List.append_nil] at l
    refine ⟨_, _, ext_tab fun _ => rfl, l, xs.length + 200, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up (show 200 ≤ n by omega)
    have c0 : ¬ xs.length = 0 := by omega
    have cl := fun j (hj : 100 ≤ j) => cells_is (h := h) (more := more) (alone := alone) (H := H) h1 hz (j := n + j) (by omega)
    have lp := fun j (hj : 100 ≤ j) => lp (n + j) (by omega)
    simp only [linked_filled] at cl
    simp only [rtMod] at lp
    rw [call_is at_toList rfl]; lists [builtin, c0, at_cells, cl, lp, h1]
theorem reverse_loop {n : Nat} {t : V} {r : Env} (hn : n < 1152921504606846976) : ∀ (ys : List Val) (k : Nat) (v : Nat → Val) {w : V}, ys.length = k → k ≤ n → Lst H ys w → ∀ j, k + 40 ≤ j →
    ∃ v', (∀ i, k ≤ i → v' i = v i) ∧ (∀ i (hi : i < ys.length), v' (k - 1 - i) = ys[i]) ∧
      loop j (rtMod h more alone) (H ++ tab n (filled H.length n v t)) (("i", .i "int" ((k : Int) - 1)) :: ("c", .sl H.length n n) :: ("n", .i "int" n) :: ("l", w) :: r) (.bin ">=" (.id "i") (.int 0)) [.set [.id "i"] [.bin "-" (.id "i") (.int 1)]]
        [.set [.mem (.idx (.id "c") (.id "i")) "Head"] [.mem (.id "l") "Head"], .set [.id "l"] [.mem (.id "l") "Tail"]] =
        some (.next (("i", .i "int" (-1)) :: ("c", .sl H.length n n) :: ("n", .i "int" n) :: ("l", .nil) :: r) (H ++ tab n (filled H.length n v' t)))
  | [], k, v, w, hk, _, l, j, hj => by
    obtain ⟨j, rfl⟩ := up (show 40 ≤ j by omega)
    simp only [List.length_nil] at hk; subst hk
    refine ⟨v, fun _ _ => rfl, nofun, ?_⟩
    cases l; rw [loop]; lists []
  | y :: ys, k, v, w, hk, kn, l, j, hj => by
    obtain ⟨j, rfl⟩ := up (show 40 ≤ j by omega)
    simp only [List.length_cons] at hk
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    cases l with | cons a tl =>
    obtain ⟨v', h1, h2, h3⟩ := reverse_loop (r := r) (t := t) hn ys k (fun j => if j = k then y else v j) (by omega) (by omega) tl (j + 39) (by omega)
    refine ⟨v', fun i hi => by rw [h1 i (by omega), ite_eq_right (by omega)], fun i hi => ?_, ?_⟩
    · match i with
      | 0 => rw [show k + 1 - 1 - 0 = k by omega, h1 k (Nat.le_refl _), ite_eq_left rfl]; rfl
      | i + 1 => rw [show k + 1 - 1 - (i + 1) = k - 1 - i by omega]; exact h2 i (by simpa using hi)
    have kn' : k < n := by omega
    have a' := at_app (T := tab n (filled H.length n v t)) a
    have g' := filled_get (H := H) (v := v) (t := t) kn'
    have f := fill (L := H.length) (n := n) (k := k) (v := v) (t := t) (x := y)
    have a'' := at_app (T := tab n (filled H.length n (fun j => if j = k then y else v j) t)) a
    have w1 : wrap "int" ((k : Int) - 1) = (k : Int) - 1 := wrap_int (by omega) (by omega)
    have w0 : ((k + 1 : Nat) : Int) - 1 = k := by omega
    rw [← h3, loop, w0]
    rcases tl.addr with rfl | ⟨b, rfl⟩ <;> lists [a', g', f, a'', w1, kn']
theorem reverseOnto_is {xs ys : List Val} {w t : V} (l : Lst H xs w) (l' : Lst H ys t) (hz : xs.length < 1152921504606846976) :
    Makes (rtMod h more alone) H "ReverseOnto" [w, t] fun H' u => Lst H' (xs.reverse ++ ys) u := by
  have ty : typeds ["*List", "*List"] [w, t] = some [w, t] := by rcases l.addr with rfl | ⟨a, rfl⟩ <;> rcases l'.addr with rfl | ⟨b, rfl⟩ <;> rfl
  have wk := fun j (hj : xs.length + 40 ≤ j) => walk (h := h) (more := more) (alone := alone) xs (c := 0) (r := [("l", w), ("rest", t)]) rfl l (by omega) j hj
  simp only [rtMod, Int.natCast_zero, Nat.zero_add] at wk
  by_cases ne : xs = []
  · subst ne; cases l
    refine ⟨_, _, .refl, l', 100, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    have wk := fun j (hj : 40 ≤ j) => wk (n + j) (by simp; omega)
    simp only [List.length_nil, Int.natCast_zero] at wk
    rw [call_is (M := rtMod h more alone) at_reverseOnto ty]
    rcases l'.addr with rfl | ⟨b, rfl⟩ <;> lists [wk]
  · have h1 := List.length_pos_iff.2 ne
    have rl : ∀ j, xs.length + 40 ≤ j → loop j (rtMod h more alone) (H ++ tab xs.length (filled H.length xs.length (fun _ => .unset) t))
        [("i", .i "int" ((xs.length - 1 : Nat) : Int)), ("c", .sl H.length xs.length xs.length), ("n", .i "int" xs.length), ("l", w), ("rest", t)] (.bin ">=" (.id "i") (.int 0)) [.set [.id "i"] [.bin "-" (.id "i") (.int 1)]]
        [.set [.mem (.idx (.id "c") (.id "i")) "Head"] [.mem (.id "l") "Head"], .set [.id "l"] [.mem (.id "l") "Tail"]] =
        some (.next [("i", .i "int" (-1)), ("c", .sl H.length xs.length xs.length), ("n", .i "int" xs.length), ("l", .nil), ("rest", t)] (H ++ tab xs.length (filled H.length xs.length (fun i => xs.reverse.getD i .unset) t))) := fun j hj => by
      obtain ⟨v', _, h2, h3⟩ := reverse_loop (h := h) (more := more) (alone := alone) (r := [("rest", t)]) (t := t) hz xs xs.length (fun _ => .unset) rfl (Nat.le_refl _) l j hj
      rw [show ((xs.length : Int) - 1) = ((xs.length - 1 : Nat) : Int) by omega] at h3
      rw [h3, show tab xs.length (filled H.length xs.length v' t) = tab xs.length (filled H.length xs.length (fun i => xs.reverse.getD i .unset) t) from tab_congr fun i hi => by
        have := h2 (xs.length - 1 - i) (by omega)
        rw [show xs.length - 1 - (xs.length - 1 - i) = i by omega] at this
        unfold filled; rw [this]; dsimp only; rw [show xs.reverse.getD i .unset = xs[xs.length - 1 - i] by simp [hi]]]
    have r := lst_filled (H := H) (n := xs.length) (v := fun i => xs.reverse.getD i .unset) (l'.ext (ext_tab fun _ => rfl)) xs.reverse 0 (by simp) (fun i hi => by simp at hi; simp [hi])
    rw [ite_eq_left h1] at r
    refine ⟨_, _, ext_tab fun _ => rfl, r, xs.length + 200, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up (show 200 ≤ n by omega)
    have c0 : ¬ xs.length = 0 := by omega
    have wk := fun j (hj : 100 ≤ j) => wk (n + j) (by omega)
    have rl := fun j (hj : 100 ≤ j) => rl (n + j) (by omega)
    have cl := fun j (hj : 100 ≤ j) => cells_is (h := h) (more := more) (alone := alone) (H := H) h1 hz (j := n + j) (by omega)
    simp only [linked_filled] at cl
    simp only [rtMod] at rl
    have w1 : wrap "int" ((xs.length : Int) - 1) = ((xs.length - 1 : Nat) : Int) := by rw [wrap_int (by omega) (by omega)]; omega
    have g := filled_get (H := H) (n := xs.length) (v := fun _ => .unset) (t := .nil) (show xs.length - 1 < xs.length by omega)
    rw [ite_eq_right (by omega)] at g
    have f : (tab xs.length (filled H.length xs.length (fun _ => .unset) .nil)).set (xs.length - 1) (.o "List" [("Head", .any .unset), ("Tail", t)]) = _ := last_filled (v := fun _ => .unset) h1
    rw [call_is (M := rtMod h more alone) at_reverseOnto ty]
    rcases l.addr with rfl | ⟨a, rfl⟩ <;> rcases l'.addr with rfl | ⟨b, rfl⟩ <;> lists [wk, c0, ne, at_cells, cl, rl, w1, g, f, h1, show xs.length - 1 < xs.length by omega, show ¬ xs.length ≤ xs.length - 1 by omega]
theorem reverse_is {xs : List Val} {w : V} (l : Lst H xs w) (hz : xs.length < 1152921504606846976) : Makes (rtMod h more alone) H "Reverse" [w] fun H' u => Lst H' xs.reverse u := by
  obtain ⟨H', u, e, l', k, c⟩ := reverseOnto_is (h := h) (more := more) (alone := alone) l .nil hz
  rw [List.append_nil] at l'
  refine ⟨H', u, e, l', k + 50, fun n hn => ?_⟩
  obtain ⟨n, rfl, hm⟩ := fuel hn
  have c : ∀ j, call (n + j) ⟨rt, rtConsts, h, more, alone⟩ H "ReverseOnto" [w, .nil] = some ([u], H') := fun j => c _ (hm j)
  rcases l.addr with rfl | ⟨a, rfl⟩ <;> rcases l'.addr with rfl | ⟨b, rfl⟩ <;> rw [call_is at_reverse rfl] <;> lists [at_reverseOnto, c]

/-! ## The memory of a slice -/

/-- The cells of a slice of `xs`, and those after it. -/
def full (xs : List Val) (j : Nat) : V := .any (xs.getD j .unset)
theorem full_none {n} : List.replicate n (V.any .unset) = tab n (full []) := by rw [tab_const]; exact tab_congr fun i _ => by simp [full]
theorem full_map {xs : List Val} {m : Nat} : xs.map V.any ++ List.replicate m (.any .unset) = tab (xs.length + m) (full xs) := by
  apply List.ext_getElem? fun j => ?_
  simp only [tab, List.getElem?_map]
  by_cases c : j < xs.length
  · rw [List.getElem?_append_left (by simpa using c)]; simp [full, c, show j < xs.length + m by omega]
  · rw [List.getElem?_append_right (by simp; omega)]
    by_cases d : j < xs.length + m
    · simp [full, d, show j - xs.length < m by omega, List.getElem?_eq_none (show xs.length ≤ j by omega)]
    · simp [d]; omega
theorem full_set {xs : List Val} {n i : Nat} {x : Val} (hi : i < xs.length) : (tab n (full xs)).set i (.any x) = tab n (full (xs.set i x)) := by
  rw [tab_put]; refine tab_congr fun j _ => ?_
  by_cases c : j = i
  · subst c; simp [full, hi]
  · rw [ite_eq_right c]; simp [full, List.getElem?_set, Ne.symm c]
theorem full_put {xs : List Val} {n : Nat} {x : Val} : (tab n (full xs)).set xs.length (.any x) = tab n (full (xs ++ [x])) := by
  rw [tab_put]; refine tab_congr fun j _ => ?_
  by_cases c : j = xs.length
  · subst c; simp [full]
  · rw [ite_eq_right c]; unfold full; congr 1
    by_cases d : j < xs.length
    · simp [d, List.getElem?_append_left d]
    · simp [List.getElem?_eq_none (show xs.length ≤ j by omega), List.getElem?_eq_none (show (xs ++ [x]).length ≤ j by simp; omega)]
theorem slc_full {xs : List Val} {n : Nat} (hz : xs.length < 1152921504606846976) (hn : xs.length ≤ n) : Slc (H ++ tab n (full xs)) xs (.sl H.length xs.length n) :=
  ⟨hz, _, _, rfl, hn, by simp [tab_len]; omega, fun i hi => by rw [tab_get (by omega)]; simp [full, hi]⟩
theorem cells_of {xs : List Val} {a : Nat} (hb : a + xs.length ≤ H.length) (hs : ∀ i (hi : i < xs.length), H[a + i]? = some (.any xs[i])) : cellsOf H a xs.length = some (xs.map .any) := by
  unfold cellsOf; rw [ite_eq_left hb]; congr 1
  apply List.ext_getElem? fun j => ?_
  rw [List.getElem?_take, List.getElem?_drop, List.getElem?_map]
  by_cases c : j < xs.length
  · rw [ite_eq_left c, hs j c]; simp [c]
  · rw [ite_eq_right c, List.getElem?_eq_none (by omega)]; rfl
/-- `append` to a slice with no room makes a new one. -/
theorem append_new {M : Mod} {xs ys : List Val} {a b n m cap : Nat} (hn : xs.length = n) (hm : ys.length = m) (ha : a + xs.length ≤ H.length) (hs : ∀ i (hi : i < xs.length), H[a + i]? = some (.any xs[i])) (hb : b + ys.length ≤ H.length)
    (ht : ∀ i (hi : i < ys.length), H[b + i]? = some (.any ys[i])) (h0 : 0 < m) :
    memory M H "append..." [.sl a n n, .sl b m cap] = some ([.sl H.length (n + m) (n + m + M.more H.length)], H ++ tab ((xs ++ ys).length + M.more H.length) (full (xs ++ ys))) := by
  subst hn hm
  have c1 := cells_of ha hs
  have c2 := cells_of hb ht
  have c1 : (H.drop a).take xs.length = xs.map .any := by unfold cellsOf at c1; rw [ite_eq_left ha] at c1; exact Option.some.inj c1
  rw [← full_map]
  simp [memory, append, c2, c1, show ¬ (xs.length + ys.length ≤ xs.length) by omega]
/-- … and with room, one more is written there. -/
theorem append_one {M : Mod} {xs : List Val} {n : Nat} {x : Val} (hn : xs.length < n) :
    memory M (H ++ tab n (full xs)) "append" [.sl H.length xs.length n, .any x] = some ([.sl H.length (xs.length + 1) n], H ++ tab n (full (xs ++ [x]))) := by
  have e : ∀ {l : Heap} {i : Nat} {v}, i < l.length → l.take i ++ [v] ++ l.drop (i + 1) = l.set i v := fun hi => by rw [List.set_eq_take_append_cons_drop, ite_eq_left hi]; simp
  have e := e (l := H ++ tab n (full xs)) (i := H.length + xs.length) (v := .any x) (by simp [tab_len]; omega)
  rw [List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left, full_put] at e
  have t : H.length + n ≤ (H ++ tab n (full xs)).length := by simp [tab_len]
  simp only [memory, append, List.length_singleton, ite_true]
  rw [ite_eq_left (by omega), ite_eq_left t, e]; rfl
theorem copy_all {M : Mod} {xs : List Val} {a cap n m : Nat} (hm : xs.length = m) (hn : xs.length ≤ n) (hb : a + xs.length ≤ H.length) (hs : ∀ i (hi : i < xs.length), H[a + i]? = some (.any xs[i])) :
    memory M (H ++ tab n (full [])) "copy" [.sl H.length n n, .sl a m cap] = some ([int m], H ++ tab n (full xs)) := by
  subst hm
  have c := cells_of (H := H ++ tab n (full [])) (a := a) (by simp; omega) fun i hi => at_app (hs i hi)
  have t : H.length + n ≤ (H ++ tab n (full [])).length := by simp [tab_len]
  obtain ⟨k, rfl⟩ : ∃ k, n = xs.length + k := ⟨n - xs.length, by omega⟩
  simp only [memory, String.reduceEq, ite_false, ite_true]
  rw [ite_eq_left ⟨hn, t⟩, c, ← full_map, ← full_none]
  simp [List.take_append, List.drop_append]

/-! ## Making slices -/

theorem len_is {xs : List Val} {w : V} (s : Slc H xs w) : Makes (rtMod h more alone) H "Len" [w] fun _ u => u = natV ⟨xs.length, none⟩ := by
  obtain ⟨hz, a, cap, rfl, _⟩ := s
  refine ⟨_, _, .refl, rfl, 60, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up hn
  have c := fun j (hj : 20 ≤ j) => natOf_at (h := h) (more := more) (alone := alone) (H := H) (s := xs.length) (n + j) (by omega)
  have w1 : wrap "uint64" (xs.length : Int) = xs.length := wrap_u (by omega) (by omega)
  simp only [rtMod] at c
  rw [call_is at_len rfl]; lists [builtin, convert, at_natOf, c, w1, typed_nat]
theorem push_is {xs : List Val} {x : Val} {w : V} (s : Slc H xs w) (hz : xs.length + 1 < 1152921504606846976) : Makes (rtMod h more alone) H "Push" [w, .any x] fun H' u => Slc H' (xs ++ [x]) u := by
  obtain ⟨_, a, cap, rfl, hc, hb, hs⟩ := s
  have r := slc_full (H := H) (xs := xs ++ [x]) (n := xs.length + 1) (by simpa using hz) (by simp)
  rw [List.length_append, List.length_singleton] at r
  refine ⟨_, _, ext_tab fun _ => rfl, r, 100, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up hn
  have w1 : wrap "int" ((xs.length : Int) + 1) = ((xs.length + 1 : Nat) : Int) := by rw [wrap_int (by omega) (by omega)]; omega
  have mk : memory ⟨rt, rtConsts, h, more, alone⟩ H "make []T" [.i "int" ((xs.length : Int) + 1)] = none := by rfl
  have mk' : builtin ⟨rt, rtConsts, h, more, alone⟩ H "make []T" [.i "int" ((xs.length : Int) + 1)] = some ([.sl H.length (xs.length + 1) (xs.length + 1)], H ++ tab (xs.length + 1) (full [])) := by
    rw [← full_none]; simp [builtin, show (0 : Int) ≤ (xs.length : Int) + 1 by omega]
  have ln : ∀ H, memory ⟨rt, rtConsts, h, more, alone⟩ H "len" [.sl a xs.length cap] = none := fun _ => by rfl
  have ln' : ∀ H, builtin ⟨rt, rtConsts, h, more, alone⟩ H "len" [.sl a xs.length cap] = some ([.i "int" xs.length], H) := fun _ => by rfl
  have cp := copy_all (H := H) (M := ⟨rt, rtConsts, h, more, alone⟩) (cap := cap) (n := xs.length + 1) rfl (by omega) hb hs
  have p := full_put (xs := xs) (n := xs.length + 1) (x := x)
  rw [call_is at_push rfl]; slices [w1, mk, mk', ln, ln', cp, p, tab_len]
theorem setAt_is {xs : List Val} {x : Val} {w : V} {i : GoNat} (s : Slc H xs w) (hb : i.big = none) (hi : i.small < xs.length) : Makes (rtMod h more alone) H "SetAt" [w, natV i, .any x] fun H' u => Slc H' (xs.set i.small x) u := by
  obtain ⟨hz, a, cap, rfl, hc, hl, hs⟩ := s
  have r := slc_full (H := H) (xs := xs.set i.small x) (n := xs.length + more H.length) (by simpa using hz) (by simp)
  rw [List.length_set] at r
  refine ⟨_, _, ext_tab fun _ => rfl, r, 120, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up hn
  have ap := append_new (H := H) (M := ⟨rt, rtConsts, h, more, alone⟩) (xs := []) (ys := xs) (a := 0) (cap := cap) rfl rfl (by simp) nofun hl hs (by omega)
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at ap
  have c := fun H j (hj : 50 ≤ j) => natInt_at (h := h) (more := more) (alone := alone) (H := H) i hb (by omega) (n + j) (by omega)
  have p := full_set (n := xs.length + more H.length) (x := x) hi
  have ty : typeds ["[]T", "Nat", "T"] [.sl a xs.length cap, natV i, .any x] = some [.sl a xs.length cap, natV i, .any x] := by rfl
  obtain ⟨v, b⟩ := i; subst hb
  simp only [rtMod, int, natV_is] at c
  rw [call_is (M := rtMod h more alone) at_setAt ty]; slices [convert, ap, at_natInt, c, p, hi, tab_len, natV_is, show v < xs.length + more H.length by simp only at hi; omega]
theorem append_is {xs ys : List Val} {w u : V} (s : Slc H xs w) (t : Slc H ys u) (hz : xs.length + ys.length < 1152921504606846976) : Makes (rtMod h more alone) H "Append" [w, u] fun H' v => Slc H' (xs ++ ys) v := by
  obtain ⟨z1, a, cap, rfl, hc, hl, hs⟩ := s
  obtain ⟨z2, b, cap', rfl, hc', hl', hs'⟩ := t
  by_cases ne : ys = []
  · subst ne
    refine ⟨_, _, .refl, ⟨by simpa using z1, a, cap, by simp; rfl, by simpa using hc, by simpa using hl, fun i hi => by simp at hi; simpa using hs i hi⟩, 60, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    rw [call_is at_append rfl]; lists [builtin]
  · have h0 := List.length_pos_iff.2 ne
    have r := slc_full (H := H) (xs := xs ++ ys) (n := (xs ++ ys).length + more H.length) (by simpa using hz) (by omega)
    refine ⟨_, _, ext_tab fun _ => rfl, r, 100, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    have ap := append_new (H := H) (M := ⟨rt, rtConsts, h, more, alone⟩) (cap := cap') rfl rfl hl hs hl' hs' h0
    have ln : ∀ H v, memory ⟨rt, rtConsts, h, more, alone⟩ H "len" [v] = none := fun _ _ => by rfl
    have ln' : ∀ H a n c, builtin ⟨rt, rtConsts, h, more, alone⟩ H "len" [.sl a n c] = some ([.i "int" n], H) := fun _ _ _ _ => by rfl
    have s3 : slice3 [.sl a xs.length cap, .lit 0, .i "int" xs.length, .i "int" xs.length] = some (.sl a xs.length xs.length) := by simp [slice3, nat?, hc]
    have c0 : ¬ ys.length = 0 := by omega
    simp only [List.length_append] at ap ⊢
    rw [call_is at_append rfl]; slices [ln, ln', s3, ap, c0]
theorem ofList_loop {n : Nat} (hn : n < 1152921504606846976) : ∀ (ys zs : List Val) {w : V}, zs.length + ys.length = n → Lst H ys w → ∀ j, ys.length + 40 ≤ j →
    loop j (rtMod h more alone) (H ++ tab n (full zs)) (("r", .sl H.length zs.length n) :: ("n", .i "int" n) :: ("l", w) :: []) (.bin "!=" (.id "l") (.id "nil")) [.set [.id "l"] [.mem (.id "l") "Tail"]]
      [.set [.id "r"] [.call (.id "append") [.id "r", .mem (.id "l") "Head"]]] = some (.next (("r", .sl H.length n n) :: ("n", .i "int" n) :: ("l", .nil) :: []) (H ++ tab n (full (zs ++ ys))))
  | [], zs, w, hk, l, j, hj => by
    obtain ⟨j, rfl⟩ := up (show 40 ≤ j by omega)
    simp only [List.length_nil, Nat.add_zero] at hk; subst hk
    cases l; rw [loop]; slices []
  | y :: ys, zs, w, hk, l, j, hj => by
    simp only [List.length_cons] at hk hj
    obtain ⟨j, rfl⟩ := up (show 40 ≤ j by omega)
    cases l with | cons a tl =>
    have ih := ofList_loop hn ys (zs ++ [y]) (by simp; omega) tl (j + 39) (by omega)
    rw [List.append_assoc, List.length_append, List.length_singleton] at ih
    have a1 := at_app (T := tab n (full zs)) a
    have a2 := at_app (T := tab n (full (zs ++ [y]))) a
    have ap := append_one (H := H) (M := ⟨rt, rtConsts, h, more, alone⟩) (xs := zs) (x := y) (show zs.length < n by omega)
    rw [show zs ++ y :: ys = zs ++ ([y] ++ ys) from rfl, ← ih, loop]
    rcases tl.addr with rfl | ⟨b, rfl⟩ <;> slices [a1, a2, ap]
theorem ofList_is {xs : List Val} {w : V} (l : Lst H xs w) (hz : xs.length < 1152921504606846976) : Makes (rtMod h more alone) H "OfList" [w] fun H' u => Slc H' xs u := by
  refine ⟨_, _, ext_tab fun _ => rfl, slc_full hz (Nat.le_refl _), xs.length + 200, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up (show 200 ≤ n by omega)
  have wk := fun j (hj : 100 ≤ j) => walk (h := h) (more := more) (alone := alone) xs (c := 0) (r := [("l", w)]) rfl l (by omega) (n + j) (by omega)
  have lp := fun j (hj : 100 ≤ j) => ofList_loop (h := h) (more := more) (alone := alone) hz xs [] (by simp) l (n + j) (by omega)
  simp only [rtMod, Int.natCast_zero, Nat.zero_add, List.nil_append, List.length_nil] at wk lp
  have mk : memory ⟨rt, rtConsts, h, more, alone⟩ H "make []T" [.lit 0, .i "int" xs.length] = some ([.sl H.length 0 xs.length], H ++ tab xs.length (full [])) := by
    rw [← full_none]; simp [memory, nat?]
  rcases l.addr with rfl | ⟨a, rfl⟩ <;> rw [call_is at_ofList rfl] <;> slices [wk, mk, lp]
theorem clampIndex_is {i : GoNat} {k : Nat} (hk : k < 1152921504606846976) {n : Nat} (hn : 60 ≤ n) : call n ⟨rt, rtConsts, h, more, alone⟩ H "clampIndex" [natV i, .i "int" k] = some ([.i "int" (Slice.clamp i k : Nat)], H) := by
  obtain ⟨n, rfl⟩ := up hn
  have c := fun j (hj : 20 ≤ j) => natUint64_is (h := h) (more := more) (alone := alone) (H := H) i (n := n + j) (by omega)
  have w1 : wrap "uint64" (k : Int) = k := wrap_u (by omega) (by omega)
  have w2 : i.small < k → wrap "int" (i.small : Int) = i.small := fun _ => wrap_int (by omega) (by omega)
  have ty : typeds ["Nat", "int"] [natV i, .i "int" k] = some [natV i, .i "int" k] := by rfl
  obtain ⟨v, b⟩ := i
  simp only [rtMod] at c
  rw [call_is (M := ⟨rt, rtConsts, h, more, alone⟩) at_clampIndex ty]
  by_cases l : v < k
  · have w2 := w2 l
    simp only at w2
    cases b <;> simp only [natV_is, natV_big] at c ⊢ <;> lists [at_natUint64, c, convert, w1, w2, l, Slice.clamp, natUint64]
  · cases b <;> simp only [natV_is, natV_big] at c ⊢ <;> lists [at_natUint64, c, convert, w1, l, Slice.clamp, natUint64]
theorem clamp_le {i : GoNat} {k : Nat} : Slice.clamp i k ≤ k := by unfold Slice.clamp; repeat (first | omega | split)
theorem slice_is {xs : List Val} {w : V} {i j : GoNat} (s : Slc H xs w) : Makes (rtMod h more alone) H "Slice" [w, natV i, natV j] fun H' u => Slc H' (Slice.slice xs i j) u := by
  obtain ⟨hz, a, cap, rfl, hc, hl, hs⟩ := s
  have k1 := clamp_le (i := i) (k := xs.length)
  have k2 := clamp_le (i := j) (k := xs.length)
  have ty : typeds ["[]T", "Nat", "Nat"] [.sl a xs.length cap, natV i, natV j] = some [.sl a xs.length cap, natV i, natV j] := by rfl
  have c1 := fun n (hn : 60 ≤ n) => clampIndex_is (h := h) (more := more) (alone := alone) (H := H) (i := i) hz hn
  have c2 := fun n (hn : 60 ≤ n) => clampIndex_is (h := h) (more := more) (alone := alone) (H := H) (i := j) hz hn
  have ln : ∀ H v, memory ⟨rt, rtConsts, h, more, alone⟩ H "len" [v] = none := fun _ _ => by rfl
  have ln' : ∀ H a n c, builtin ⟨rt, rtConsts, h, more, alone⟩ H "len" [.sl a n c] = some ([.i "int" n], H) := fun _ _ _ _ => by rfl
  unfold Slice.slice
  generalize Slice.clamp i xs.length = p at *
  generalize Slice.clamp j xs.length = q at *
  obtain ⟨v1, b1⟩ := i; obtain ⟨v2, b2⟩ := j
  unfold natV at c1 c2 ty ⊢
  by_cases l : p ≥ q
  · simp only [l, ite_true]
    refine ⟨_, _, .refl, ⟨by simp, 0, 0, rfl, by simp, by simp, nofun⟩, 120, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := up hn
    rw [call_is (M := rtMod h more alone) at_slice ty]; slices [at_clampIndex, ln, ln', c1, c2, l]
  · simp only [l, ite_false]
    have e : ((xs.take q).drop p).length = q - p := by simp; omega
    refine ⟨_, .sl (a + p) (q - p) (q - p), .refl, ⟨by omega, a + p, q - p, by rw [e], by omega, by omega, fun x hx => ?_⟩, 120, fun n hn => ?_⟩
    · rw [Nat.add_assoc, hs (p + x) (by omega)]; simp
    obtain ⟨n, rfl⟩ := up hn
    have s3 : slice3 [.sl a xs.length cap, .i "int" p, .i "int" q, .i "int" q] = some (.sl (a + p) (q - p) (q - p)) := by simp [slice3, nat?]; omega
    rw [call_is (M := rtMod h more alone) at_slice ty]; slices [at_clampIndex, ln, ln', c1, c2, l, s3]

/-! ## `StrLt` -/

theorem cut_all : ∀ (cs : List Char), cutAt (size cs) cs = some (cs, [])
  | [] => by simp [size, cutAt]
  | c :: cs => by
    have p := Char.utf8Size_pos c
    have e : size (c :: cs) = (c.utf8Size + size cs - 1) + 1 := by simp [size]; omega
    rw [e, cutAt, ite_eq_left (by omega), show c.utf8Size + size cs - 1 + 1 - c.utf8Size = size cs by omega, cut_all cs]; rfl
theorem cut_one {c : Char} {cs : List Char} : cutAt c.utf8Size (c :: cs) = some ([c], cs) := by
  have p := Char.utf8Size_pos c
  obtain ⟨k, hk⟩ : ∃ k, c.utf8Size = k + 1 := ⟨c.utf8Size - 1, by omega⟩
  rw [hk, cutAt, hk, ite_eq_left (Nat.le_refl _), Nat.sub_self, cutAt]; rfl
theorem slice_tail {c : Char} {cs : List Char} : slice (.s (c :: cs)) c.utf8Size (size (c :: cs)) = some (.s cs) := by
  unfold slice; simp only [cut_all, cut_one, Option.bind_some, Option.map_some]; rw [ite_eq_left (by simp [size])]
theorem strLt_loop : ∀ (a b : List Char) j, a.length + 60 ≤ j → loop j (rtMod h more alone) H [("a", .s a), ("b", .s b)] (.id "true") [] (match go_rt_function "StrLt" with | ⟨_, _, _, [.forS _ _ _ b]⟩ => b | _ => []) =
    some (.ret [.b (Slice.strLt a b)] H)
  | a, [], j, hj => by
    obtain ⟨j, rfl⟩ := up (show 60 ≤ j by omega)
    rw [loop]; cases a <;> lists [Slice.strLt]
  | [], y :: b, j, hj => by
    obtain ⟨j, rfl⟩ := up (show 60 ≤ j by omega)
    rw [loop]; lists [Slice.strLt]
  | x :: a, y :: b, j, hj => by
    simp only [List.length_cons] at hj
    obtain ⟨j, rfl⟩ := up (show 60 ≤ j by omega)
    have ih := strLt_loop a b (j + 59) (by omega)
    have s1 := slice_tail (c := x) (cs := a)
    have s2 := slice_tail (c := y) (cs := b)
    rw [Slice.strLt]
    by_cases e : x.toNat = y.toNat
    · rw [ite_eq_right (by simpa using e), ← ih, loop]; lists [builtin, rune, s1, s2, e]
    · have e' : ¬ (x.toNat : Int) = y.toNat := by omega
      rw [ite_eq_left e, loop]; lists [builtin, rune, e']
theorem strLt_is {a b : List Char} : Makes (rtMod h more alone) H "StrLt" [.s a, .s b] fun _ u => u = .b (Slice.strLt a b) := by
  refine ⟨_, _, .refl, rfl, a.length + 100, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up (show 100 ≤ n by omega)
  have lp := fun j (hj : 70 ≤ j) => strLt_loop (h := h) (more := more) (alone := alone) (H := H) a b (n + j) (by omega)
  simp only [rtMod] at lp
  rw [call_is at_strLt rfl]; lists [lp]
end Leanto.Backend.Go.Rt
