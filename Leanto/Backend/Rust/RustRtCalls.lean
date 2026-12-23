import Leanto.Backend.Rust.RustRtRep
/-!
# What each function that a program calls returns

As `Yields` says it (RustRtRep.lean), and as RustModel.lean says what it is.
-/
namespace Leanto.Backend.Rust.Rt
open Correctness.Runtime Correctness.Runtime.Rust Correctness.Runtime.RustList
open Model (Val)
set_option maxRecDepth 8000
variable {n : Nat} {al : Nat → V → Bool}

/-! ## Lists -/

theorem plain_el (v : Val) : Plain (el v) := by
  cases v <;> simp only [el] <;> first | exact plain_any | (split; exact plain_c; exact plain_any)
theorem plain_els (xs : List Val) : ∀ x ∈ xs.map el, Plain x := by
  intro x hx; obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx; exact plain_el v
theorem rep_list {l : L V} {xs : List Val} (h : l.Ok) (h' : l.val = xs.map el) : Rep .list (.list xs) (listV l) := ⟨l, h, h', rfl⟩
theorem rep_of {xs : List Val} {ys : List V} (h : ys.reverse = xs.map el) : Rep .list (.list xs) (listV (L.of ys .none)) := by
  obtain ⟨h1, h2⟩ := L.of_ok (items := ys) (t := .none) trivial
  exact rep_list h1 (by rw [h2]; simpa [L.val] using h)

theorem list_new_ret : Yields [named "List::new"] [] .list [] (.list []) := ret0 fun _ => soon 20 (fun _ => list_new) (rep_list trivial rfl)
theorem list_empty_ret {xs} : Yields [meths "is_empty"] [.list] .bool [.list xs] (.bool xs.isEmpty) := ret1 fun _ _ ⟨l, h, e, r⟩ => by
  subst r; exact soon 21 (fun _ => m_empty l) (by rw [L.isEmpty_eq h, e]; simp [Rep])
theorem cons_ret {x xs} (hs : xs.length + 1 < 2 ^ 64) : Yields [named "cons"] [.any, .list] .list [x, .list xs] (.list (x :: xs)) := ret2 fun _ _ _ h1 ⟨l, h, e, r⟩ => by
  subst r; subst h1
  refine .of 40 fun n => ?_
  obtain ⟨a, ha⟩ := list_cons (el x) l h (by rw [e, List.length_map]; exact hs)
  obtain ⟨h1, h2⟩ := L.cons_ok a (el x) h
  exact ⟨_, ha, rep_list h1 (by rw [h2, e]; rfl)⟩
theorem m_own {t m : String} {f : Func} {u : V} {us} (h : m ≠ "into" ∧ m ≠ "parse") (ht : typeOf u = t) (h2 : methodOf (rtMod al) t m = .some f) :
    meth (n + 1) (rtMod al) u m "" us = call n (rtMod al) f.name (u :: us) := meth_own h (by rw [ht]; exact h2)
theorem head_ret {x xs} (hs : (x :: xs).length < 2 ^ 64) : Yields [meths "head"] [.list] .any [.list (x :: xs)] x := ret1 fun _ _ ⟨l, h, e, r⟩ => by
  subst r
  have hd := (L.uncons h e).1
  exact soon 51 (fun _ => (m_own (f := rust_rt_function "List::head") (by decide) typeOf_list rfl).trans (list_head h (by rw [e, List.length_map]; exact hs) hd)) rfl
theorem tail_ret {x xs} (hs : (x :: xs).length < 2 ^ 64) : Yields [meths "tail"] [.list] .list [.list (x :: xs)] (.list xs) := ret1 fun _ _ ⟨l, h, e, r⟩ => by
  subst r
  obtain ⟨_, t, ht, hk, hv⟩ := L.uncons h e
  exact soon 61 (fun _ => (m_own (f := rust_rt_function "List::tail") (by decide) typeOf_list rfl).trans (list_tail h (by rw [e, List.length_map]; exact hs) ht)) (rep_list hk hv)
theorem Soon.up {p q : Nat → Prop} (h : Soon p) (c : Nat) (f : ∀ n, p n → q (n + c)) : Soon q := h.next c fun n hn => f n (hn n (Nat.le_refl _))
theorem nth_ret {xs : List Val} {k : Int} {v} (h0 : 0 ≤ k) (hv : xs[k.toNat]? = .some v) : Yields [meths "nth"] [.list, .litsize] .any [.list xs, .lit k] v :=
  ret2 fun al _ _ ⟨l, h, e, r⟩ ⟨j, _, hk, r'⟩ => by
    subst r; subst r'; subst hk
    refine (list_nth al h (k := j) (x := el v) (by rw [e, List.getElem?_map]; simp at hv; rw [hv]; rfl)).up 1 fun n hn => ⟨_, ?_, rfl⟩
    exact (m_own (f := rust_rt_function "List::nth") (by decide) typeOf_list rfl).trans hn
theorem ends_ret {xs : List Val} {k : Int} (h0 : 0 ≤ k) : Yields [meths "ends_at"] [.list, .litsize] .bool [.list xs, .lit k] (.bool xs[k.toNat]?.isNone) :=
  ret2 fun al _ _ ⟨l, h, e, r⟩ ⟨j, _, hk, r'⟩ => by
    subst r; subst r'; subst hk
    refine (list_ends al h (k := j)).up 1 fun n hn => ⟨_, (m_own (f := rust_rt_function "List::ends_at") (by decide) typeOf_list rfl).trans hn, ?_⟩
    rw [e]; simp [Rep]
theorem list_clone_ret {xs} : Yields [meths "clone"] [.list] .list [.list xs] (.list xs) := ret1 fun _ _ ⟨l, h, e, r⟩ => by
  subst r; exact soon 21 (fun _ => m_list_clone l) (rep_list h e)
theorem reverse_ret {xs} (hs : xs.length + 1 < 2 ^ 64) : Yields [named "reverse"] [.list] .list [.list xs] (.list xs.reverse) := ret1 fun al _ ⟨l, h, e, r⟩ => by
  subst r
  obtain ⟨k, hk⟩ := list_reverse al h (by rw [e]; exact plain_els xs) (by rw [e, List.length_map]; exact hs)
  exact ⟨k, fun n hn => let ⟨r', a, b, c⟩ := hk n hn; ⟨_, a, rep_list b (by rw [c, e, List.map_reverse])⟩⟩
theorem reverse_onto_ret {xs ys} (hs : xs.length + ys.length + 1 < 2 ^ 64) : Yields [named "reverse_onto"] [.list, .list] .list [.list xs, .list ys] (.list (xs.reverse ++ ys)) :=
  ret2 fun al _ _ ⟨l, h, e, r⟩ ⟨l', h', e', r'⟩ => by
    subst r; subst r'
    obtain ⟨k, hk⟩ := list_onto al h h' (by rw [e]; exact plain_els xs) (by rw [e, e', List.length_map, List.length_map]; exact hs)
    exact ⟨k, fun n hn => let ⟨r', a, b, c⟩ := hk n hn; ⟨_, a, rep_list b (by rw [c, e, e', List.map_append, List.map_reverse])⟩⟩
theorem list_of_ret {xs} : Yields [named "list_of"] [.arr] .list [.arr xs] (.list xs) := ret1 fun _ _ r => by
  cases r; exact soon 90 (fun _ => list_of_is) (rep_of (List.reverse_reverse _))
theorem array_ret {xs} : Yields [named "array"] [.list] .arr [.list xs] (.arr xs) := ret1 fun al _ ⟨l, h, e, r⟩ => by
  subst r; exact (array_is al h).up 0 fun n hn => ⟨_, hn, by rw [e]; rfl⟩

/-! ## Arrays -/

theorem array_new_ret : Yields [named "Array::new"] [] .arr [] (.arr []) := ret0 fun _ => soon 20 (fun _ => array_new) rfl
theorem array_from_ret {xs} : Yields [named "From<Vec> for Array::from"] [.vec] .arr [.arr xs] (.arr xs) := ret1 fun _ _ r => by
  cases r; exact soon 20 (fun _ => array_from) rfl
theorem array_clone_ret {xs} : Yields [meths "clone"] [.arr] .arr [.arr xs] (.arr xs) := ret1 fun _ _ r => by
  cases r; exact soon 21 (fun _ => (m_own (f := rust_rt_function "Clone for Array::clone") (by decide) (t := "Array") rfl rfl).trans array_clone) rfl
theorem deref_ret {xs} : Yields [named "Deref for Array::deref"] [.arr] .vec [.arr xs] (.arr xs) := ret1 fun _ _ r => by
  cases r; exact soon 20 (fun _ => array_deref) rfl
theorem to_vec_ret {xs} : Yields [meths "to_vec"] [.arr] .vec [.arr xs] (.arr xs) := ret1 fun _ _ r => by
  cases r; exact soon 21 (fun _ => m_to_vec) rfl
theorem into_vec_ret {xs} : Yields [named "into_vec"] [.arr] .vec [.arr xs] (.arr xs) := ret1 fun _ _ r => by
  cases r; exact soon 40 (fun _ => into_vec_is) rfl
theorem size_ret {xs : List Val} (h : xs.length < 2 ^ 64) : Yields [meths "size"] [.arr] .nat [.arr xs] (.nat xs.length) := ret1 fun _ _ r => by
  cases r
  exact soon 61 (fun _ => (m_own (f := rust_rt_function "Array::size") (by decide) (t := "Array") rfl rfl).trans (array_size (by rw [List.length_map]; exact h)))
    ⟨.small xs.length, h, rfl, by rw [List.length_map]⟩
theorem push_ret {x xs} : Yields [named "push"] [.any, .arr] .arr [x, .arr xs] (.arr (xs ++ [x])) := ret2 fun _ _ _ r r' => by
  cases r; cases r'; exact soon 40 (fun _ => push_is) (by simp [Rep])
theorem append_ret {xs ys} : Yields [named "append"] [.arr, .arr] .arr [.arr xs, .arr ys] (.arr (xs ++ ys)) := ret2 fun _ _ _ r r' => by
  cases r; cases r'; exact soon 40 (fun _ => append_is) (by simp [Rep])
theorem set_ret {k x} {xs : List Val} (h : k < xs.length) (hs : xs.length < 2 ^ 64) : Yields [named "set"] [.nat, .any, .arr] .arr [.nat k, x, .arr xs] (.arr (xs.set k x)) :=
  ret3 fun _ _ _ _ ⟨a, ha, e, r⟩ r' r'' => by
    subst r; subst e; cases r'; cases r''
    exact soon 100 (fun _ => set_is ha (by rw [List.length_map]; exact h) (by rw [List.length_map]; exact hs)) (by simp [Rep, List.map_set])
theorem slice_ret {i j} {xs : List Val} (hs : xs.length < 2 ^ 64) : Yields [named "slice"] [.arr, .nat, .nat] .arr [.arr xs, .nat i, .nat j] (.arr ((xs.drop i).take (j - i))) :=
  ret3 fun _ _ _ _ r'' ⟨a, ha, e, r⟩ ⟨b, hb, e', r'⟩ => by
    subst r; subst e; subst r'; subst e'; cases r''
    exact soon 120 (fun _ => slice_is ha hb (by rw [List.length_map]; exact hs)) (by simp [Rep, List.map_take, List.map_drop])
theorem index_ret {k} (h : k < 2 ^ 64) : Yields [named "index"] [.nat] (.u 0) [.nat k] (.u 0 k) := ret1 fun _ _ ⟨a, ha, e, r⟩ => by
  subst r; subst e; exact soon 80 (fun _ => index_is ha) ⟨rfl, h, by rw [Nat.min_eq_left (by omega)]; rfl⟩

/-! ## Strings and characters -/

theorem str_lt_ret {a b : String} : Yields [named "str_lt"] [.str, .str] .bool [.str a, .str b] (.bool (decide (a < b))) := ret2 fun _ _ _ r r' => by
  cases r; cases r'; exact soon 20 (fun _ => lt_is) (by simp [Rep, String.ofList_toList])
theorem el_c (c : Char) : el (.chr c.toNat) = .c c := by
  have h : c.toNat.isValidChar := c.valid
  simp only [el]; rw [ite_eq_left h, Char.ofNat_toNat]
theorem els_c (cs : List Char) : (cs.map fun c => Val.chr c.toNat).map el = cs.map V.c := by
  rw [List.map_map]; exact List.map_congr_left fun c _ => el_c c
theorem chars_ret {s : String} : Yields [named "chars"] [.str] .list [.str s] (.list (s.toList.map (.chr ·.toNat))) := ret1 fun _ _ r => by
  cases r; exact soon 60 (fun _ => chars_is) (rep_of (by rw [List.reverse_reverse, els_c]))
theorem of_chars : ∀ {xs : List Val} {cs}, Model.chars xs = .some cs → xs = cs.map fun c => Val.chr c.toNat
  | [], _, h => by cases h; rfl
  | x :: xs, cs, h => by
    cases x <;> simp only [Model.chars] at h <;> try (cases h; done)
    split at h
    · rename_i hv
      obtain ⟨ds, hd, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [List.map_cons, of_valid hv, ← of_chars hd]
    · cases h
theorem string_ret {xs cs} (h : Model.chars xs = .some cs) : Yields [named "string"] [.list] .str [.list xs] (.str (String.ofList cs)) := ret1 fun al _ ⟨l, hl, e, r⟩ => by
  subst r
  exact (string_is al hl (cs := cs) (by rw [e, of_chars h, els_c])).up 0 fun n hn => ⟨_, hn, by simp [Rep]⟩
theorem char_ret {k} : Yields [named "char_of_nat"] [.nat] .chr [.nat k] (.chr (Char.ofNat k).toNat) := ret1 fun _ _ ⟨a, ha, e, r⟩ => by
  subst r; subst e
  exact soon 60 (fun _ => char_is) ⟨(Char.ofNat a.val).valid, by rw [Char.ofNat_toNat, RustStd.charOfNat_correct ha]⟩

/-! ## Maps -/

theorem map_new_ret : Yields [named "Map::new"] [] .map [] .leaf := ret0 fun _ => soon 20 (fun _ => map_new) rfl
theorem leaf_empty_ret : Yields [meths "is_empty"] [.map] .bool [.leaf] (.bool true) := ret1 fun _ _ r => by
  cases r; exact soon 21 (fun _ => (m_own (f := rust_rt_function "Map::is_empty") (by decide) (t := "Map") rfl rfl).trans map_empty0) rfl
theorem leaf_clone_ret : Yields [meths "clone"] [.map] .map [.leaf] .leaf := ret1 fun _ _ r => by
  cases r; exact soon 21 (fun _ => (m_own (f := rust_rt_function "Clone for Map::clone") (by decide) (t := "Map") rfl rfl).trans map_clone0) rfl
/-- A map that isn't empty is a node of five parts, with these names. -/
theorem node_parts {p fs u} (h : Rep .map (.data p fs) u) : ∃ s k x l r, p = ["rt", "Node"] ∧ fs = [("size", s), ("key", k), ("val", x), ("left", l), ("right", r)] ∧
    u = nodeV (el s) (el k) (el x) (el l) (el r) := by
  rcases h.map_is with ⟨h, _⟩ | ⟨s, k, x, l, r, h, e⟩
  · cases h
  · cases h; exact ⟨s, k, x, l, r, rfl, rfl, e⟩
theorem node_empty_ret {p fs} : Yields [meths "is_empty"] [.map] .bool [.data p fs] (.bool false) := ret1 fun _ _ r => by
  obtain ⟨s, k, x, l, r, rfl, rfl, rfl⟩ := node_parts r
  exact soon 21 (fun _ => (m_own (f := rust_rt_function "Map::is_empty") (by decide) (t := "Map") rfl rfl).trans map_empty1) rfl
theorem node_clone_ret {p fs} : Yields [meths "clone"] [.map] .map [.data p fs] (.data p fs) := ret1 fun _ _ r => by
  obtain ⟨s, k, x, l, r, rfl, rfl, rfl⟩ := node_parts r
  exact soon 21 (fun _ => (m_own (f := rust_rt_function "Clone for Map::clone") (by decide) (t := "Map") rfl rfl).trans map_clone1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem node_node_ret {p fs} : Yields [meths "node"] [.map] .node [.data p fs] (.data p fs) := ret1 fun _ _ r => by
  obtain ⟨s, k, x, l, r, rfl, rfl, rfl⟩ := node_parts r
  exact soon 21 (fun _ => (m_own (f := rust_rt_function "Map::node") (by decide) (t := "Map") rfl rfl).trans map_node) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem node_ret {s k v l r} : Yields [named "node"] [.any, .any, .any, .any, .any] .map [s, k, v, l, r]
    (.data ["rt", "Node"] [("size", s), ("key", k), ("val", v), ("left", l), ("right", r)]) := by
  intro g hg al us hr; cases List.mem_singleton.1 hg
  cases hr with | cons h1 hr => cases hr with | cons h2 hr => cases hr with | cons h3 hr => cases hr with | cons h4 hr => cases hr with | cons h5 hr =>
  cases hr; cases h1; cases h2; cases h3; cases h4; cases h5
  exact soon 30 (fun _ => node_is) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Leanto.Backend.Rust.Rt
