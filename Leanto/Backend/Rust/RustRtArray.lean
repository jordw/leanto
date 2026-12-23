import Leanto.Backend.Rust.RustRtList
/-!
# Arrays, strings and maps, from the text of rt.rs
-/
namespace Leanto.Backend.Rust.Rt
open Correctness.Runtime Correctness.Runtime.Rust Correctness.Runtime.RustList
set_option maxRecDepth 8000
variable {n : Nat} {al : Nat → V → Bool}

def arrV (xs : List V) : V := .o "Array" [("0", .vec xs)]
theorem s_Array {v} : app (n + 1) (rtMod al) (.fn "Array") [v] = .some (.o "Array" [("0", v)]) := app_static (by decide) rfl
theorem s_make {v} : app (n + 1) (rtMod al) (.fn "Arc::make_mut") [v] = .some v := app_static (by decide) rfl
theorem s_vec : app (n + 1) (rtMod al) (.fn "Vec::new") [] = .some (.vec []) := app_static (by decide) rfl
theorem s_unwrap {v} : app (n + 1) (rtMod al) (.fn "Arc::try_unwrap") [v] = .some (if al n v then .ok v else .held v) := app_static (by decide) rfl
theorem ask_mut {m ty es x p ρ} : ask n (rtMod al) m ty es (.mut x p) ρ = if changes.contains m then changing n (rtMod al) m es x p ρ else (evs n (rtMod al) ρ es).bind fun (vs, ρ) => (load ρ (.mut x p)).bind fun v => out (meth n (rtMod al) v m ty vs) ρ := rfl
macro "arrays" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| lists [s_Array, s_make, s_vec, s_unwrap, ask_mut, putAt, arrV, $ts,*])

theorem array_new : call (n + 20) (rtMod al) "Array::new" [] = .some (arrV []) := by
  start_ "Array::new"
  arrays []
theorem array_deref {xs} : call (n + 20) (rtMod al) "Deref for Array::deref" [arrV xs] = .some (.vec xs) := by
  start_ "Deref for Array::deref"
  arrays []
theorem array_clone {xs} : call (n + 20) (rtMod al) "Clone for Array::clone" [arrV xs] = .some (arrV xs) := by
  start_ "Clone for Array::clone"
  arrays []
theorem array_from {xs} : call (n + 20) (rtMod al) "From<Vec> for Array::from" [.vec xs] = .some (arrV xs) := by
  start_ "From<Vec> for Array::from"
  arrays []
theorem m_arr {xs m ty vs} (h : m ≠ "into" ∧ m ≠ "parse") (h2 : methodOf (rtMod al) "Array" m = Option.none) : meth (n + 21) (rtMod al) (.o "Array" [("0", .vec xs)]) m ty vs = meth (n + 20) (rtMod al) (.vec xs) m ty vs := by
  rw [meth_array h h2, show V.o "Array" [("0", .vec xs)] = arrV xs from rfl, array_deref]; rfl
theorem m_to_vec {xs} : meth (n + 21) (rtMod al) (.o "Array" [("0", .vec xs)]) "to_vec" "" [] = .some (.vec xs) := by
  rw [m_arr (by decide) rfl, m_vec (by decide)]; simp [higher, method]
theorem m_len {xs} : meth (n + 21) (rtMod al) (.o "Array" [("0", .vec xs)]) "len" "" [] = .some (.i "usize" xs.length) := by
  rw [m_arr (by decide) rfl, m_vec (by decide)]; simp [higher, method, usize]
theorem m_into {xs} : meth (n + 21) (rtMod al) (.vec xs) "into" "Array" [] = .some (arrV xs) := by rw [meth_into]; exact array_from
theorem m_into_list {xs} : meth (n + 61) (rtMod al) (.vec xs) "into" "List" [] = .some (listV (L.of xs.reverse .none)) := by rw [meth_into]; exact list_from xs
theorem whole_arr {xs} : whole (n + 20) (rtMod al) (.o "Array" [("0", .vec xs)]) = .some (.vec xs) := by
  rw [whole, show typeOf (.o "Array" [("0", .vec xs)]) = "Array" from rfl, ite_eq_left rfl]; exact array_deref
theorem array_size {xs : List V} (h : xs.length < 2 ^ 64) : call (n + 60) (rtMod al) "Array::size" [arrV xs] = .some (natV (.small xs.length)) := by
  have fu : ∀ {n}, app (n + 31) (rtMod al) (.fn "Nat::from_usize") [.i "usize" xs.length] = .some (natV (.small xs.length)) := by
    intro n
    refine (app_call (by decide) rfl).trans ?_
    show call _ _ "Nat::from_usize" _ = _
    start_ "Nat::from_usize"
    have w : wrap "u64" (xs.length : Int) = xs.length := by simp [wrap, low, size]; omega
    lists [w]
    simp [natV]
  start_ "Array::size"
  arrays [fu]
theorem push_is {x : V} {xs} : call (n + 40) (rtMod al) "push" [x, arrV xs] = .some (arrV (xs ++ [x])) := by
  start_ "push"
  arrays []
theorem append_is {xs ys : List V} : call (n + 40) (rtMod al) "append" [arrV xs, arrV ys] = .some (arrV (xs ++ ys)) := by
  start_ "append"
  arrays []
theorem app_index {i : N} (hi : i.Ok) : app (n + 81) (rtMod al) (.fn "index") [natV i] = .some (.i "usize" (min i.val (2 ^ 64 - 1) : Nat)) := (app_call (by decide) rfl).trans (index_is hi)
theorem set_is {i : N} (hi : i.Ok) {x : V} {xs : List V} (h : i.val < xs.length) (hx : xs.length < 2 ^ 64) : call (n + 100) (rtMod al) "set" [natV i, x, arrV xs] = .some (arrV (xs.set i.val x)) := by
  have e : min i.val (2 ^ 64 - 1) = i.val := by omega
  have ix : ∀ {n}, app (n + 81) (rtMod al) (.fn "index") [natV i] = .some (.i "usize" (i.val : Nat)) := by intro n; rw [app_index hi, e]
  start_ "set"
  arrays [ix, h]
theorem cut_eq (xs : List V) (i j : Nat) : (xs.drop (min i (min j xs.length))).take (min j xs.length - min i (min j xs.length)) = (xs.drop i).take (j - i) := by
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_drop, List.getElem?_take]
  split <;> split <;> first
    | (congr 1; omega)
    | rfl
    | (rw [List.getElem?_eq_none (by omega)])
    | (symm; rw [List.getElem?_eq_none (by omega)])
theorem slice_is {i j : N} (hi : i.Ok) (hj : j.Ok) {xs : List V} (hx : xs.length < 2 ^ 64) : call (n + 120) (rtMod al) "slice" [arrV xs, natV i, natV j] = .some (arrV ((xs.drop i.val).take (j.val - i.val))) := by
  have li : ∀ {a b : Int}, like (.i "usize" a) (.i "usize" b) = .some (.i "usize" b) := rfl
  have e1 : min ((min j.val 18446744073709551615 : Nat) : Int) (xs.length : Int) = ((min j.val xs.length : Nat) : Int) := by omega
  have e2 : min ((min i.val 18446744073709551615 : Nat) : Int) ((min j.val xs.length : Nat) : Int) = ((min i.val (min j.val xs.length) : Nat) : Int) := by omega
  have e3 : min j.val xs.length ≤ xs.length := Nat.min_le_right _ _
  have e4 : min i.val (min j.val xs.length) ≤ min j.val xs.length := Nat.min_le_right _ _
  have e5 := cut_eq xs i.val j.val
  generalize hc : min i.val (min j.val xs.length) = c at e2 e4 e5
  generalize hd : min j.val xs.length = d at e1 e2 e3 e4 e5
  start_ "slice"
  arrays [m_to_vec, m_len, whole_arr, app_index hi, app_index hj, m_into, li, e1, e2, e3, e4, e5]
theorem list_of_is {xs : List V} : call (n + 90) (rtMod al) "list_of" [arrV xs] = .some (listV (L.of xs.reverse .none)) := by
  start_ "list_of"
  arrays [m_to_vec, m_into_list]
theorem into_vec_is {xs : List V} : call (n + 40) (rtMod al) "into_vec" [arrV xs] = .some (.vec xs) := by
  start_ "into_vec"
  cases c : al (n + 33) (.vec xs) <;> arrays [c]
theorem array_is (al) {l : L V} (hl : l.Ok) : Soon fun n => call n (rtMod al) "array" [listV l] = .some (arrV l.val) := by
  refine (drain_list al hl).next 100 fun n hn => ?_
  have it : ∀ {k m ty vs}, m ≠ "into" ∧ m ≠ "parse" → methodOf (rtMod al) "Iter" m = Option.none → meth (n + (k + 1)) (rtMod al) (iterV (RustArray.items l).reverse l) m ty vs = meth (n + k) (rtMod al) (.it l.val) m ty vs := fun h1 h2 => of_iter h1 h2 hn (Nat.le_add_right _ _)
  start_ "array"
  arrays [load_list, ask_list, ask_iter, m_iter hl, it (m := "cloned") (by decide) rfl, it (m := "collect") (by decide) rfl, m_into, collect]

/-! ## Strings -/

theorem lt_is {a b : List Char} : call (n + 20) (rtMod al) "str_lt" [.s a, .s b] = .some (.b (decide (String.ofList a < String.ofList b))) := by
  start_ "str_lt"
  arrays [binop, like]
theorem chars_is {cs : List Char} : call (n + 60) (rtMod al) "chars" [.s cs] = .some (listV (L.of (cs.map V.c).reverse .none)) := by
  have nw : ∀ {n}, app (n + 21) (rtMod al) (.fn "List::new") [] = .some (listV .none) := (app_call (by decide) rfl).trans list_new
  have of : ∀ {n is}, app (n + 31) (rtMod al) (.fn "List::of") [.vec is, listV .none] = .some (listV (L.of is .none)) := (app_call (by decide) rfl).trans (list_of _ _)
  start_ "chars"
  arrays [nw, of, collect]
theorem chars_back : ∀ cs : List Char, cs.mapM (char? ∘ V.c) = .some cs
  | [] => rfl
  | c :: cs => by rw [List.mapM_cons, chars_back cs]; rfl
theorem string_is (al) {l : L V} (hl : l.Ok) {cs : List Char} (h : l.val = cs.map V.c) : Soon fun n => call n (rtMod al) "string" [listV l] = .some (.s cs) := by
  refine (drain_list al hl).next 100 fun n hn => ?_
  have it : ∀ {k m ty vs}, m ≠ "into" ∧ m ≠ "parse" → methodOf (rtMod al) "Iter" m = Option.none → meth (n + (k + 1)) (rtMod al) (iterV (RustArray.items l).reverse l) m ty vs = meth (n + k) (rtMod al) (.it l.val) m ty vs := fun h1 h2 => of_iter h1 h2 hn (Nat.le_add_right _ _)
  start_ "string"
  arrays [load_list, ask_list, ask_iter, m_iter hl, it (m := "collect") (by decide) rfl, collect, h, chars_back]

/-! ## Maps -/

def leafV : V := .o "Map" [("0", .none)]
def nodeV (s k v l r : V) : V := .o "Map" [("0", .some (.o "Node" [("size", s), ("key", k), ("val", v), ("left", l), ("right", r)]))]
theorem s_Map {v} : app (n + 1) (rtMod al) (.fn "Map") [v] = .some (.o "Map" [("0", v)]) := app_static (by decide) rfl
section
variable {s k v l r : V}
theorem map_new : call (n + 20) (rtMod al) "Map::new" [] = .some leafV := by
  start_ "Map::new"
  arrays [s_Map, leafV]
theorem map_empty0 : call (n + 20) (rtMod al) "Map::is_empty" [leafV] = .some (.b true) := by
  start_ "Map::is_empty"
  arrays [leafV]
theorem map_empty1 : call (n + 20) (rtMod al) "Map::is_empty" [nodeV s k v l r] = .some (.b false) := by
  start_ "Map::is_empty"
  arrays [nodeV]
theorem map_node : call (n + 20) (rtMod al) "Map::node" [nodeV s k v l r] = .some (.o "Node" [("size", s), ("key", k), ("val", v), ("left", l), ("right", r)]) := by
  start_ "Map::node"
  arrays [nodeV]
theorem map_clone0 : call (n + 20) (rtMod al) "Clone for Map::clone" [leafV] = .some leafV := by
  start_ "Clone for Map::clone"
  arrays [s_Map, leafV]
theorem map_clone1 : call (n + 20) (rtMod al) "Clone for Map::clone" [nodeV s k v l r] = .some (nodeV s k v l r) := by
  start_ "Clone for Map::clone"
  arrays [s_Map, nodeV]
theorem node_is : call (n + 30) (rtMod al) "node" [s, k, v, l, r] = .some (nodeV s k v l r) := by
  start_ "node"
  arrays [s_Map, nodeV]
end
end Leanto.Backend.Rust.Rt
