import Leanto.Backend.Rust.RustRtParse
/-!
# Lists, from the text of rt.rs

`cons` and `reverse_onto` ask `Arc::get_mut`; what is proved is for every answer that it gives.
-/
namespace Leanto.Backend.Rust.Rt
open Correctness.Runtime Correctness.Runtime.Rust Correctness.Runtime.RustList
set_option maxRecDepth 8000
variable {n : Nat} {al : Nat → V → Bool}

/-- How the runtime has a list. -/
def listV : L V → V
  | .none => .o "List" [("0", .none), ("1", .i "usize" 0)]
  | .some items t n => .o "List" [("0", .some (.o "Block" [("items", .vec items), ("tail", listV t)])), ("1", .i "usize" n)]
theorem typeOf_list {l} : typeOf (listV l) = "List" := by cases l <;> rfl
theorem load_list {ρ l} : load ρ (listV l) = .some (listV l) := by cases l <;> rfl
theorem ask_list {m ty es l ρ} : ask n (rtMod al) m ty es (listV l) ρ = (evs n (rtMod al) ρ es).bind fun (vs, ρ) => out (meth n (rtMod al) (listV l) m ty vs) ρ := by cases l <;> rfl
theorem s_List {v} {k : Int} : app (n + 1) (rtMod al) (.fn "List") [v, .i "usize" k] = .some (.o "List" [("0", v), ("1", .i "usize" k)]) := app_static (by decide) rfl
theorem s_List0 {v} : app (n + 1) (rtMod al) (.fn "List") [v, .lit 0] = .some (.o "List" [("0", v), ("1", .i "usize" 0)]) := app_static (by decide) rfl
theorem s_List1 {v} : app (n + 1) (rtMod al) (.fn "List") [v, .lit 1] = .some (.o "List" [("0", v), ("1", .i "usize" 1)]) := app_static (by decide) rfl
theorem fits_len {k : Nat} (h : k < 2 ^ 64) : fits "usize" (k : Int) = true := by rw [fits_z]; exact decide_eq_true (by omega)
theorem num_len {k : Nat} (h : k < 2 ^ 64) : num "usize" (k : Int) = .some (.i "usize" k) := by rw [num, fits_len h]; rfl
theorem plus1 {a : Int} : binop "+" (.i "usize" a) (.lit 1) = num "usize" (a + 1) := by simp [binop, like, num_1]
theorem z_plus1 {a : Nat} (h : a + 1 < 2 ^ 64) : binop "+" (.i "usize" a) (.lit 1) = .some (.i "usize" ((a + 1 : Nat) : Int)) := by
  rw [plus1]; exact Eq.trans (congrArg (num "usize") (Int.natCast_add a 1).symm) (num_len h)
theorem rt_alone : (rtMod al).alone = al := rfl
macro "lists" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| digits [s_List, s_List0, s_List1, nat?, store, put, assign, change, changing, usize, app_get, rt_alone, ev_idx, parts_at, parts_to, parts_of, whole_vec, cut, fits_len, $ts,*])

theorem list_new : call (n + 20) (rtMod al) "List::new" [] = .some (listV .none) := by
  start_ "List::new"
  lists [listV]
theorem list_is_empty (l : L V) : call (n + 20) (rtMod al) "List::is_empty" [listV l] = .some (.b l.isEmpty) := by
  start_ "List::is_empty"
  cases l <;> lists [listV, L.isEmpty]
theorem list_cons (x : V) (l : L V) (hl : l.Ok) (h : l.val.length + 1 < 2 ^ 64) : ∃ a, call (n + 40) (rtMod al) "cons" [x, listV l] = .some (listV (L.cons a x l)) := by
  rw [call1, run_is (g := rust_rt_function "cons") rfl rfl]
  cases l with
  | none =>
    refine ⟨false, ?_⟩
    lists [listV, L.cons]
  | some items t k =>
    have hk : k + 1 < 2 ^ 64 := by
      have := hl.2.1
      simp only [L.val, List.length_append, List.length_reverse, List.length_take] at h; omega
    have p := z_plus1 hk
    simp at p
    refine ⟨al (n + 30) (.mut "tail" ["0", "?"]), ?_⟩
    cases c : al (n + 30) (.mut "tail" ["0", "?"]) <;> lists [listV, L.cons, c, p]
theorem list_clone (l : L V) : call (n + 20) (rtMod al) "Clone for List::clone" [listV l] = .some (listV l) := by
  start_ "Clone for List::clone"
  cases l <;> lists [listV]
theorem m_list_clone (l : L V) : meth (n + 21) (rtMod al) (listV l) "clone" "" [] = .some (listV l) := by
  rw [meth_own (f := rust_rt_function "Clone for List::clone") (by decide) (by rw [typeOf_list]; rfl)]; exact list_clone l
theorem list_items (l : L V) (hl : l.Ok) : call (n + 30) (rtMod al) "List::items" [listV l] = .some (.vec (RustArray.items l)) := by
  start_ "List::items"
  cases l with
  | none => lists [listV, RustArray.items]
  | some is t k =>
    have := hl.2.1
    lists [listV, RustArray.items, this]
theorem list_block {is t k} : call (n + 30) (rtMod al) "List::block" [listV (.some is t k)] = .some (.o "Block" [("items", .vec is), ("tail", listV t)]) := by
  start_ "List::block"
  lists [listV]
theorem m_block {is t k} : meth (n + 31) (rtMod al) (listV (.some is t k)) "block" "" [] = .some (.o "Block" [("items", .vec is), ("tail", listV t)]) := by
  rw [meth_own (f := rust_rt_function "List::block") (by decide) (by rw [typeOf_list]; rfl)]; exact list_block
theorem list_of (is : List V) (t : L V) : call (n + 30) (rtMod al) "List::of" [.vec is, listV t] = .some (listV (L.of is t)) := by
  start_ "List::of"
  by_cases h0 : is.length = 0 <;> lists [L.of, h0, like, same, binop, num, show fits "usize" 0 = true from rfl, load_list]
  rfl
theorem m_items (l : L V) (hl : l.Ok) : meth (n + 31) (rtMod al) (listV l) "items" "" [] = .some (.vec (RustArray.items l)) := by
  rw [meth_own (f := rust_rt_function "List::items") (by decide) (by rw [typeOf_list]; rfl)]; exact list_items l hl
theorem list_head {l : L V} (hl : l.Ok) (h : l.val.length < 2 ^ 64) {x} (hx : l.head = .some x) : call (n + 50) (rtMod al) "List::head" [listV l] = .some x := by
  start_ "List::head"
  cases l with
  | none => cases hx
  | some is t k =>
    have hk : k < 2 ^ 64 := by
      have := hl.2.1
      simp only [L.val, List.length_append, List.length_reverse, List.length_take] at h; omega
    have p := z_minus1 hl.1 hk
    have g : get (listV (.some is t k)) ["1"] = .some (.i "usize" k) := by simp [listV, get, List.lookup]
    have hx : is[k - 1]? = .some x := hx
    lists [m_block, load_list, ask_list, p, g, hx]
/-- What `tail` gives is right for a list in blocks. -/
theorem list_tail {l t : L V} (hl : l.Ok) (h : l.val.length < 2 ^ 64) (ht : l.tail = .some t) : call (n + 60) (rtMod al) "List::tail" [listV l] = .some (listV t) := by
  start_ "List::tail"
  cases l with
  | none => cases ht
  | some is u k =>
    have hk : k < 2 ^ 64 := by
      have := hl.2.1
      simp only [L.val, List.length_append, List.length_reverse, List.length_take] at h; omega
    have p := z_minus1 hl.1 hk
    have q : binop ">" (.i "usize" k) (.lit 1) = .some (.b (decide (1 < k))) := by simp [binop, like, num_1, compare]; omega
    have g : get (listV (.some is u k)) ["1"] = .some (.i "usize" k) := by simp [listV, get, List.lookup]
    simp only [L.tail] at ht
    by_cases h1 : 1 < k
    · rw [ite_eq_left h1] at ht; cases ht
      lists [listV, p, q, h1]
    · rw [ite_eq_right h1] at ht; cases ht
      lists [m_block, load_list, ask_list, p, q, g, h1, m_list_clone]
/-! ## Going through one -/

/-- How it has an iterator: what is left of a block, and the list that the block is of. -/
def iterV (xs : List V) (l : L V) : V := .o "Iter" [("items", .it xs), ("list", listV l)]
theorem list_iter {l : L V} (hl : l.Ok) : call (n + 50) (rtMod al) "List::iter" [listV l] = .some (iterV (RustArray.items l).reverse l) := by
  start_ "List::iter"
  lists [m_items l hl, load_list, ask_list, iterV]
def nextB : E := .block [
  .ifE (.isP (.con "Some" [.bind "x"]) (.method (.field (.path "self") "items") "next" "" [])) (.block [.ret (.call (.path "Some") [.path "x"])] Option.none) Option.none,
  .set (.field (.path "self") "list") (.un "&" (.field (.ask (.method (.field (.field (.path "self") "list") "0") "as_ref" "" [])) "tail")),
  .set (.field (.path "self") "items") (.method (.method (.method (.field (.path "self") "list") "items" "" []) "iter" "" []) "rev" "" [])] Option.none
theorem nextB_here {x xs l} : ev (n + 30) (rtMod al) [("self", iterV (x :: xs) l)] nextB = .some (.ret (.some x) [("x", x), ("self", iterV xs l)]) := by
  unfold nextB
  lists [iterV]
theorem nextB_end : ev (n + 30) (rtMod al) [("self", iterV [] .none)] nextB = .some (.ret .none [("self", iterV [] .none)]) := by
  unfold nextB
  lists [iterV, listV]
theorem nextB_on {is t k} (ht : t.Ok) : ev (n + 50) (rtMod al) [("self", iterV [] (.some is t k))] nextB = .some (.v .unit [("self", iterV (RustArray.items t).reverse t)]) := by
  unfold nextB
  lists [iterV, listV, m_items t ht, load_list, ask_list]
theorem next_loop (al) : ∀ (l : L V) (xs : List V), l.Ok → Soon fun n => ∃ r ρ, loop n (rtMod al) [("self", iterV xs l)] (.path "true") nextB = .some (.ret r ρ) ∧
    (match RustArray.next xs l with
      | .some (x, xs', l') => r = .some x ∧ ρ.lookup "self" = .some (iterV xs' l') ∧ l'.Ok
      | Option.none => r = .none) := by
  have q : ∀ {n ρ}, ρ.lookup "true" = Option.none → ev (n + 1) (rtMod al) ρ (.path "true") = .some (.v (.b true) ρ) := fun h => by rw [ev_path, h]; rfl
  intro l
  induction l with
  | none =>
    intro xs hl
    refine .of 31 fun n => ?_
    rw [loop1, q rfl, next_v, branch_true]
    cases xs with
    | nil => rw [nextB_end]; exact ⟨_, _, rfl, by rw [RustArray.next]⟩
    | cons x xs => rw [nextB_here]; exact ⟨_, _, rfl, by rw [RustArray.next]; exact ⟨rfl, rfl, hl⟩⟩
  | some is t k ih =>
    intro xs hl
    cases xs with
    | nil =>
      refine (ih (RustArray.items t).reverse hl.2.2).next 51 fun n hn => ?_
      rw [loop1, q rfl, next_v, branch_true, nextB_on hl.2.2, next_v, RustArray.next]
      exact hn _ (by omega)
    | cons x xs =>
      refine .of 31 fun n => ?_
      rw [loop1, q rfl, next_v, branch_true, nextB_here]
      exact ⟨_, _, rfl, by rw [RustArray.next]; exact ⟨rfl, rfl, hl⟩⟩
theorem next_is (al) (l : L V) (xs : List V) (hl : l.Ok) : Soon fun n => ∃ r ρ, run n (rtMod al) "Iterator for Iter::next" [iterV xs l] = .some (r, ρ) ∧
    (match RustArray.next xs l with
      | .some (x, xs', l') => r = .some x ∧ ρ.lookup "self" = .some (iterV xs' l') ∧ l'.Ok
      | Option.none => r = .none) := by
  refine (next_loop al l xs hl).next 10 fun n hn => ?_
  obtain ⟨r, ρ, h, h'⟩ := hn (n + 6) (by omega)
  refine ⟨r, ρ, ?_, h'⟩
  rw [run_is (g := rust_rt_function "Iterator for Iter::next") rfl rfl]
  unfold nextB at h
  lists [ev_while, h]
theorem drain_is (al) : ∀ (k : Nat) (l : L V) (xs : List V), l.Ok → (RustArray.left xs l).length ≤ k → Soon fun n => drain n (rtMod al) (iterV xs l) = .some (RustArray.left xs l) := by
  intro k
  induction k with
  | zero =>
    intro l xs hl hk
    rcases RustArray.next_ok xs l with ⟨x, xs', l', a, b⟩ | ⟨a, b⟩
    · rw [b] at hk; simp at hk
    · refine (next_is al l xs hl).next 1 fun n hn => ?_
      obtain ⟨r, ρ, h, h'⟩ := hn n (Nat.le_refl _)
      rw [a] at h'; subst h'; rw [drain1, h, b]; rfl
  | succ k ih =>
    intro l xs hl hk
    rcases RustArray.next_ok xs l with ⟨x, xs', l', a, b⟩ | ⟨a, b⟩
    · have ok : l'.Ok := by
        obtain ⟨m, hm⟩ := next_is al l xs hl
        obtain ⟨r, ρ, _, h'⟩ := hm m (Nat.le_refl _)
        rw [a] at h'; exact h'.2.2
      refine ((next_is al l xs hl).and (ih l' xs' ok (by rw [b] at hk; simpa using hk))).next 1 fun n hn => ?_
      obtain ⟨⟨r, ρ, h, h'⟩, d⟩ := hn n (Nat.le_refl _)
      rw [a] at h'; obtain ⟨rfl, h2, _⟩ := h'
      rw [drain1, h, b]; simp only [Option.bind_some, h2, d]; rfl
    · refine (next_is al l xs hl).next 1 fun n hn => ?_
      obtain ⟨r, ρ, h, h'⟩ := hn n (Nat.le_refl _)
      rw [a] at h'; subst h'; rw [drain1, h, b]; rfl
/-- All that `l.iter()` gives. -/
theorem drain_list (al) {l : L V} (hl : l.Ok) : Soon fun n => drain n (rtMod al) (iterV (RustArray.items l).reverse l) = .some l.val := by
  have := drain_is al _ l (RustArray.items l).reverse hl (Nat.le_refl _)
  rwa [RustArray.left_items] at this
/-- A method of what `l.iter()` gives: that of all its elements. -/
theorem of_iter {l : L V} {xs : List V} {m ty : String} {vs : List V} (h : m ≠ "into" ∧ m ≠ "parse") (h2 : methodOf (rtMod al) "Iter" m = Option.none)
    (d : ∀ k, n ≤ k → drain k (rtMod al) (iterV (RustArray.items l).reverse l) = .some xs) {k} (hk : n ≤ k) :
    meth (k + 1) (rtMod al) (iterV (RustArray.items l).reverse l) m ty vs = meth k (rtMod al) (.it xs) m ty vs := by
  have := d k hk
  unfold iterV at this ⊢
  rw [meth_iter h h2, this]; rfl
theorem m_iter {l : L V} (hl : l.Ok) : meth (n + 51) (rtMod al) (listV l) "iter" "" [] = .some (iterV (RustArray.items l).reverse l) := by
  rw [meth_own (f := rust_rt_function "List::iter") (by decide) (by rw [typeOf_list]; rfl)]; exact list_iter hl
theorem ask_iter {m ty es xs l ρ} : ask n (rtMod al) m ty es (iterV xs l) ρ = (evs n (rtMod al) ρ es).bind fun (vs, ρ) => out (meth n (rtMod al) (iterV xs l) m ty vs) ρ := rfl
theorem list_nth (al) {l : L V} (hl : l.Ok) {k : Nat} {x} (h : l.val[k]? = .some x) : Soon fun n => call n (rtMod al) "List::nth" [listV l, .lit k] = .some x := by
  refine (drain_list al hl).next 80 fun n hn => ?_
  have it : ∀ {k ty vs}, meth (n + (k + 1)) (rtMod al) (iterV (RustArray.items l).reverse l) "nth" ty vs = meth (n + k) (rtMod al) (.it l.val) "nth" ty vs := of_iter (by decide) rfl hn (Nat.le_add_right _ _)
  start_ "List::nth"
  lists [load_list, ask_list, ask_iter, m_iter hl, it, h]
theorem list_ends (al) {l : L V} (hl : l.Ok) {k : Nat} : Soon fun n => call n (rtMod al) "List::ends_at" [listV l, .lit k] = .some (.b l.val[k]?.isNone) := by
  refine (drain_list al hl).next 80 fun n hn => ?_
  have it : ∀ {k ty vs}, meth (n + (k + 1)) (rtMod al) (iterV (RustArray.items l).reverse l) "nth" ty vs = meth (n + k) (rtMod al) (.it l.val) "nth" ty vs := of_iter (by decide) rfl hn (Nat.le_add_right _ _)
  start_ "List::ends_at"
  cases h : l.val[k]? <;> lists [load_list, ask_list, ask_iter, m_iter hl, it, h]

/-! ## `reverse_onto` -/

/-- What a copy of an element is: the element. -/
def Plain (v : V) : Prop := (∀ (n : Nat) (M : Mod), meth (n + 1) M v "clone" "" [] = .some v) ∧ ∀ (n : Nat) (al) (es ρ), ask n (rtMod al) "clone" "" es v ρ = (evs n (rtMod al) ρ es).bind fun (vs, ρ) => out (meth n (rtMod al) v "clone" "" vs) ρ
theorem plain_any {v} : Plain (.any v) := ⟨fun n M => by rw [m_any (by decide)]; simp [higher, method], fun _ _ _ _ => rfl⟩
theorem plain_c {c} : Plain (.c c) := ⟨fun n M => by rw [m_c (by decide)]; simp [higher, method], fun _ _ _ _ => rfl⟩
def onto : V := .clo ["r", "x"] (.call (.path "cons") [.method (.path "x") "clone" "" [], .path "r"]) []
/-- Each `cons` has its own answer from `get_mut`. -/
theorem fold_is {ρ : Env} (hρ : ρ.lookup "cons" = Option.none) : ∀ (xs : List V) (r : L V), r.Ok → (∀ x ∈ xs, Plain x) → xs.length + r.val.length + 1 < 2 ^ 64 → ∀ n, xs.length + 60 ≤ n →
    ∃ r' : L V, fold n (rtMod al) (.clo ["r", "x"] (.call (.path "cons") [.method (.path "x") "clone" "" [], .path "r"]) ρ) (listV r) xs = .some (listV r') ∧ r'.Ok ∧ r'.val = xs.reverse ++ r.val := by
  intro xs
  induction xs with
  | nil =>
    intro r hr _ _ n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨r, by rw [fold0], hr, rfl⟩
  | cons x xs ih =>
    intro r hr hx hs n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 50 := ⟨n - 50, by omega⟩
    simp only [List.length_cons] at hs hn
    obtain ⟨a, ha⟩ := list_cons (n := m + 6) (al := al) x r hr (by omega)
    obtain ⟨p1, p2⟩ := hx x (by simp)
    have c := L.cons_ok a x hr
    obtain ⟨r', h1, h2, h3⟩ := ih (L.cons a x r) c.1 (fun y hy => hx y (by simp [hy])) (by rw [c.2]; simp; omega) (m + 49) (by omega)
    refine ⟨r', ?_, h2, by rw [h3, c.2]; simp⟩
    have ap : app (m + 47) (rtMod al) (.fn "cons") [x, listV r] = .some (listV (L.cons a x r)) := (app_call (by decide) rfl).trans ha
    rw [fold1]
    have : app (m + 49) (rtMod al) (.clo ["r", "x"] (.call (.path "cons") [.method (.path "x") "clone" "" [], .path "r"]) ρ) [listV r, x] = .some (listV (L.cons a x r)) := by
      steps [hρ, p1, p2, ap, rtMod_consts, rtConsts]
    rw [this]; exact h1
theorem m_empty (l : L V) : meth (n + 21) (rtMod al) (listV l) "is_empty" "" [] = .some (.b l.isEmpty) := by
  rw [meth_own (f := rust_rt_function "List::is_empty") (by decide) (by rw [typeOf_list]; rfl)]; exact list_is_empty l
theorem list_slow {l r : L V} (hl : l.Ok) (hr : r.Ok) (hx : ∀ x ∈ l.val, Plain x) (hs : l.val.length + r.val.length + 1 < 2 ^ 64)
    (d : ∀ k, n ≤ k → drain k (rtMod al) (iterV (RustArray.items l).reverse l) = .some l.val) {ρ : Env}
    (h1 : ρ.lookup "l" = .some (listV l)) (h2 : ρ.lookup "rest" = .some (listV r)) (h3 : ρ.lookup "cons" = Option.none) :
    ∃ r' : L V, ev (n + l.val.length + 100) (rtMod al) ρ (.method (.method (.path "l") "iter" "" []) "fold" "" [.path "rest", .fn ["r", "x"] (.call (.path "cons") [.method (.path "x") "clone" "" [], .path "r"])]) = .some (.v (listV r') ρ) ∧ r'.Ok ∧ r'.val = l.val.reverse ++ r.val := by
  obtain ⟨r', a, b, c⟩ := fold_is (al := al) h3 l.val r hr hx hs (n + l.val.length + 97) (by omega)
  refine ⟨r', ?_, b, c⟩
  have it : meth (n + l.val.length + 99) (rtMod al) (iterV (RustArray.items l).reverse l) "fold" "" [listV r, .clo ["r", "x"] (.call (.path "cons") [.method (.path "x") "clone" "" [], .path "r"]) ρ] = .some (listV r') := by
    rw [of_iter (k := n + l.val.length + 98) (by decide) rfl d (by omega), m_it (by decide)]
    simpa [higher] using a
  rw [ev_meth (.inl rfl), ev_meth (.inl rfl), ev_path, h1]
  simp only [next_v, ask_list, evs0, Option.bind_some, m_iter hl, out_some, ask_iter, evs1, ev_path, h2, also_v, ev_fn, Option.map_some, it]
/-! Ways into a list. -/
def count : L V → Nat | .none => 0 | .some _ _ k => k
theorem spot_list {x l} : spot x (.some (listV l)) = .some (x, []) := by cases l <;> rfl
section
variable {is js : List V} {t : L V} {k : Nat} {l : L V}
theorem get1 : get (listV l) ["1"] = .some (.i "usize" (count l)) := by cases l <;> simp [listV, get, List.lookup, count]
theorem get0n : get (listV .none) ["0"] = .some .none := by simp [listV, get, List.lookup]
theorem get0s : get (listV (.some is t k)) ["0"] = .some (.some (.o "Block" [("items", .vec is), ("tail", listV t)])) := by simp [listV, get, List.lookup]
theorem get0q : get (listV (.some is t k)) ["0", "?"] = .some (.o "Block" [("items", .vec is), ("tail", listV t)]) := by simp [listV, get, List.lookup]
theorem get0t : get (listV (.some is t k)) ["0", "?", "tail"] = .some (listV t) := by simp [listV, get, List.lookup]
theorem get0i : get (listV (.some is t k)) ["0", "?", "items"] = .some (.vec is) := by simp [listV, get, List.lookup]
theorem put0i : put (.vec js) (listV (.some is t k)) ["0", "?", "items"] = .some (listV (.some js t k)) := by simp [listV, put, List.lookup]
end
/-- It reverses a block in place, if nothing else holds it, or puts each element on `rest`. -/
theorem list_onto (al) {l r : L V} (hl : l.Ok) (hr : r.Ok) (hx : ∀ x ∈ l.val, Plain x) (hs : l.val.length + r.val.length + 1 < 2 ^ 64) :
    Soon fun n => ∃ r' : L V, call n (rtMod al) "reverse_onto" [listV l, listV r] = .some (listV r') ∧ r'.Ok ∧ r'.val = l.val.reverse ++ r.val := by
  refine (drain_list al hl).next (l.val.length + 160) fun n hn => ?_
  rw [show n + (l.val.length + 160) = n + l.val.length + 160 by omega, call1, run_is (g := rust_rt_function "reverse_onto") rfl rfl]
  obtain ⟨r', a, b, c⟩ := list_slow (n := n + 54) hl hr hx hs (fun k hk => hn k (by omega)) (ρ := [("n", .i "usize" (count l)), ("rest", listV r), ("l", listV l)]) rfl rfl rfl
  rw [show n + 54 + l.val.length + 100 = n + l.val.length + 154 by omega] at a
  by_cases h : r = .none ∧ ∃ is k, l = .some is .none k ∧ al (n + l.val.length + 148) (.mut "l" ["0", "?"]) = true
  · obtain ⟨rfl, is, k, rfl, h⟩ := h
    refine ⟨.some (is.take k).reverse .none k, ?_, ?_⟩
    · lists [m_empty, load_list, ask_list, L.isEmpty, spot_list, get1, get0s, get0q, get0t, get0i, put0i, h, count]
    · have := L.reverseOnto_ok true (fun _ => true) hl (r := .none) trivial
      exact this
  · refine ⟨r', ?_, b, c⟩
    cases r with
    | some is t k => lists [m_empty, load_list, ask_list, L.isEmpty, spot_list, get1, ↓a]
    | none =>
      cases l with
      | none => lists [m_empty, load_list, ask_list, L.isEmpty, spot_list, get1, get0n, ↓a]
      | some is t k =>
        cases c : al (n + (L.some is t k).val.length + 148) (.mut "l" ["0", "?"]) with
        | false => lists [m_empty, load_list, ask_list, L.isEmpty, spot_list, get1, get0s, c, ↓a]
        | true =>
          cases t with
          | none => exact (h ⟨rfl, is, k, rfl, c⟩).elim
          | some js u j => lists [m_empty, load_list, ask_list, L.isEmpty, spot_list, get1, get0s, get0q, get0t, c, ↓a]
theorem list_reverse (al) {l : L V} (hl : l.Ok) (hx : ∀ x ∈ l.val, Plain x) (hs : l.val.length + 1 < 2 ^ 64) :
    Soon fun n => ∃ r' : L V, call n (rtMod al) "reverse" [listV l] = .some (listV r') ∧ r'.Ok ∧ r'.val = l.val.reverse := by
  refine (list_onto al hl (r := .none) trivial hx hs).next 40 fun n hn => ?_
  obtain ⟨r', a, b, c⟩ := hn (n + 34) (by omega)
  refine ⟨r', ?_, b, by rw [c]; simp [L.val]⟩
  have ap : app (n + 35) (rtMod al) (.fn "reverse_onto") [listV l, listV .none] = .some (listV r') := (app_call (by decide) rfl).trans a
  have nw : ∀ {n}, app (n + 21) (rtMod al) (.fn "List::new") [] = .some (listV .none) := (app_call (by decide) rfl).trans list_new
  start_ "reverse"
  lists [ap, nw]
/-- A list of what a vector has. -/
theorem list_from (is : List V) : call (n + 60) (rtMod al) "From<Vec> for List::from" [.vec is] = .some (listV (L.of is.reverse .none)) := by
  have nw : ∀ {n}, app (n + 21) (rtMod al) (.fn "List::new") [] = .some (listV .none) := (app_call (by decide) rfl).trans list_new
  have of : ∀ {n is}, app (n + 31) (rtMod al) (.fn "List::of") [.vec is, listV .none] = .some (listV (L.of is .none)) := (app_call (by decide) rfl).trans (list_of _ _)
  start_ "From<Vec> for List::from"
  lists [nw, of]
end Leanto.Backend.Rust.Rt
