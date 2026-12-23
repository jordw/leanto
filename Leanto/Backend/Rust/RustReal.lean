import Leanto.Backend.Rust.RustRtNumbers
import Leanto.Backend.Rust.RustFuel
import Leanto.Backend.Rust.RustHost
/-!
# Generated Rust, with rt.rs and num.rs as they are

`real`: Rust as RustModel.lean has it, but an operator, a method, a function or a constant of the runtime gives what the code that was
read from rt.rs and num.rs returns (RustRt.lean), and nothing if it wasn't read. `real_ok`: what the theorem of a file says of its
functions, it says of them so.

A string, a list or an array of 2 ^ 63 bytes or elements isn't made, and an index is a `usize` (`Fits`). A call that is given more,
would make more, or is given a literal that its type doesn't hold, which rustc refuses, is as RustModel.lean has it.
-/
namespace Leanto.Backend.Rust.Real
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree Leanto.Backend.Rust.Model
open Read (Fn RE)
open Rt (T Rep Reps Yields Run named oper meths written const sides)
open Classical
open Correctness.Runtime.Rust (natAdd_spec natSub_spec natMul_spec natDiv_spec natRem_spec intAdd_spec intSub_spec intMul_spec intDiv_spec intRem_spec)
attribute [local instance] rustLang

/-- There is room for `v`. -/
def Fits : Val → Prop
  | .str s => s.toList.length < 2 ^ 63
  | .list xs | .arr xs => xs.length < 2 ^ 63
  | .u 0 n => n < 2 ^ 64
  | _ => True
/-- The types `ts` hold `vs`, and there is room for them and for the result, `m`. -/
def Room (ts : List T) (vs : List Val) (m : Option Val) : Prop := (∃ us, Reps ts vs us) ∧ (∀ u ∈ vs, Fits u) ∧ ∀ v, m = some v → Fits v
/-- The value that has the property, if one has. -/
noncomputable def the (p : Val → Prop) : Option Val := if h : ∃ v, p v then some h.choose else none
theorem the_eq {p : Val → Prop} {v} (h : p v) (one : ∀ a b, p a → p b → a = b) : the p = some v := by
  have h' : ∃ v, p v := ⟨v, h⟩
  unfold the; rw [dite_eq_left h']; exact congrArg some (one _ _ h'.choose_spec h)
/-- What every one of `gs` returns, however `vs` are held. `m` is what the model says. -/
noncomputable def fn (gs : List Run) (ts : List T) (t : T) (vs : List Val) (m : Option Val) : Option Val := if Room ts vs m then the (Yields gs ts t vs) else m

/-- The trait of an operator, and its method. -/
def trait (o : String) : Option (String × String) :=
  if o = "+" then some ("Add", "add") else if o = "-" then some ("Sub", "sub") else if o = "*" then some ("Mul", "mul")
  else if o = "/" then some ("Div", "div") else if o = "%" then some ("Rem", "rem") else none
/-- The code that `a o b` runs, by the types that its sides can be of; and what that gives, for numbers of the type `t`. -/
def infixes (o : String) (ls rs : List String) : List Run := match trait o with | some (tr, m) => sides tr m ls rs | none => [oper o]
def result (o : String) (t : T) : T := if (trait o).isSome then t else .bool
/-- The functions of rt.rs, by how many values they take: the types of those, and of the result. -/
def table : List (String × List T × T) :=
  [("str_lt", [.str, .str], .bool), ("chars", [.str], .list), ("char_of_nat", [.nat], .chr), ("index", [.nat], .u 0), ("string", [.list], .str),
   ("array", [.list], .arr), ("reverse", [.list], .list), ("list_of", [.arr], .list), ("into_vec", [.arr], .vec), ("reverse_onto", [.list, .list], .list),
   ("cons", [.any, .list], .list), ("append", [.arr, .arr], .arr), ("push", [.any, .arr], .arr), ("set", [.nat, .any, .arr], .arr),
   ("slice", [.arr, .nat, .nat], .arr), ("node", [.any, .any, .any, .any, .any], .map)]
noncomputable def rtFn (f : String) (vs : List Val) : Option Val := match table.lookup f with
  | some (ts, t) => fn [named f] ts t vs (rt f vs)
  | none => none
/-- Rust, with rt.rs and num.rs. -/
@[reducible] noncomputable def real : RtRust where
  binop o a b := match a, b with
    | .nat _, .nat _ => fn (infixes o ["Nat", "&Nat"] ["Nat", "&Nat"]) [.nat, .nat] (result o .nat) [a, b] (binop o a b)
    | .nat _, .lit _ => fn (infixes o ["Nat", "&Nat"] ["u64"]) [.nat, .lit64] (result o .nat) [a, b] (binop o a b)
    | .lit _, .nat _ => fn (infixes o ["u64"] ["Nat", "&Nat"]) [.lit64, .nat] (result o .nat) [a, b] (binop o a b)
    | .int _, .int _ => fn (infixes o ["Int", "&Int"] ["Int", "&Int"]) [.int, .int] (result o .int) [a, b] (binop o a b)
    | .int _, .lit _ => fn (infixes o ["Int", "&Int"] ["i64"]) [.int, .liti64] (result o .int) [a, b] (binop o a b)
    | .lit _, .int _ => fn (infixes o ["i64"] ["Int", "&Int"]) [.liti64, .int] (result o .int) [a, b] (binop o a b)
    | _, _ => binop o a b
  method v m vs :=
    let own (t : T) : Option Val := fn [meths "clone"] [t] t [v] (some v)
    if vs.isEmpty ∧ (m = "clone" ∨ m = "to_owned") then match v with
      | .nat _ => own .nat | .int _ => own .int | .list _ => own .list | .arr _ => own .arr | .leaf => own .map
      | .data p _ => if p = ["rt", "Node"] then own .map else some v
      | _ => some v
    else match v, vs with
    | .nat _, [] =>
      if m = "to_string" then fn [written "Nat"] [.nat] .str [v] (method v m []) else match wrapping m with
        | some w => fn [meths m] [.nat] (.u w) [v] (method v m [])
        | none => method v m []
    | .int _, [] => if m = "to_nat" then fn [meths m] [.int] .nat [v] (method v m []) else method v m []
    | .list _, [] =>
      if m = "is_empty" then fn [meths m] [.list] .bool [v] (method v m []) else if m = "head" then fn [meths m] [.list] .any [v] (method v m [])
      else if m = "tail" then fn [meths m] [.list] .list [v] (method v m []) else method v m []
    | .list _, [.lit i] =>
      if m = "nth" then fn [meths m] [.list, .litsize] .any [v, .lit i] (method v m vs)
      else if m = "ends_at" then fn [meths m] [.list, .litsize] .bool [v, .lit i] (method v m vs) else none
    | .arr _, [] => if m = "size" then fn [meths m] [.arr] .nat [v] (method v m []) else if m = "to_vec" then fn [meths m] [.arr] .vec [v] (method v m []) else method v m []
    | .leaf, [] => if m = "is_empty" then fn [meths m] [.map] .bool [v] (method v m []) else method v m []
    | .data p _, [] =>
      if p = ["rt", "Node"] then if m = "is_empty" then fn [meths m] [.map] .bool [v] (method v m []) else if m = "node" then fn [meths m] [.map] .node [v] (method v m []) else method v m []
      else method v m []
    | _, _ => method v m vs
  static p vs := match p, vs with
    | [t, f], vs =>
      if t = "rt" then rtFn f vs else if f = "from" then match vs with
        | [.nat _] => if t = "Int" then fn [named "From<Nat> for Int::from"] [.nat] .int vs (static p vs) else none
        | [.u _ _] => if t = "Nat" then fn [named "From<u64> for Nat::from"] [.u 64] .nat vs (static p vs) else none
        | [.lit _] => if t = "Nat" then fn [named "From<u64> for Nat::from"] [.lit64] .nat vs (static p vs)
          else if t = "Int" then fn [named "From<i64> for Int::from"] [.liti64] .int vs (static p vs) else none
        | _ => none
      else if f = "lit" then
        if t = "Nat" then fn [named "Nat::lit"] [.str] .nat vs (static p vs) else if t = "Int" then fn [named "Int::lit"] [.str] .int vs (static p vs) else none
      else none
    | [_, t, f], [.arr _] => if t = "Array" ∧ f = "from" then fn [named "From<Vec> for Array::from"] [.vec] .arr vs (static p vs) else none
    | [_, t, f], [] =>
      if f ≠ "new" then none else if t = "List" then fn [named "List::new"] [] .list [] (static p vs) else if t = "Map" then fn [named "Map::new"] [] .map [] (static p vs)
      else if t = "Array" then fn [named "Array::new"] [] .arr [] (static p vs) else none
    | p, vs => static p vs
  global p := match p with
    | [t, k] => if k = "ZERO" ∧ t = "Nat" then fn [const "Nat::ZERO"] [] .nat [] (some (.nat 0)) else if k = "ZERO" ∧ t = "Int" then fn [const "Int::ZERO"] [] .int [] (some (.int 0))
      else global p
    | p => global p
  items xs := (fn [named "Deref for Array::deref"] [.arr] .vec [.arr xs] (some (.arr xs))).bind fun | .arr ys => some ys | _ => none

theorem fn_is {gs ts t vs v m} (h0 : gs ≠ []) (e : m = some v) (r : (∀ u ∈ vs, Fits u) → Fits v → Yields gs ts t vs v) : fn gs ts t vs m = some v := by
  unfold fn
  split
  · rename_i q; exact the_eq (r q.2.1 (q.2.2 v e)) fun _ _ => Rt.Yields.one h0 q.1
  · exact e
theorem fn_le {gs ts t vs m} (h0 : gs ≠ []) (r : ∀ v, m = some v → (∀ u ∈ vs, Fits u) → Fits v → Yields gs ts t vs v) : Le m (fn gs ts t vs m) :=
  fun v e => fn_is h0 e (r v e)
theorem one {p : Val → Prop} {v} (h : ∀ u ∈ [v], p u) : p v := h v (.head _)

/-! ## Operators -/

/-- An operator of two numbers of the runtime's, by what the model says of them. -/
theorem infix_le {o : String} {ls rs : List String} {a b : T} {t : T} {vs : List Val} {m : Option Val} {add sub mul div rem : Val} {lt eq : Bool} (hl : ls ≠ [] ∧ rs ≠ [])
    (hm : m = if o = "+" then some add else if o = "-" then some sub else if o = "*" then some mul else if o = "/" then some div else if o = "%" then some rem else compare o lt eq)
    (h1 : Yields (sides "Add" "add" ls rs) [a, b] t vs add) (h2 : Yields (sides "Sub" "sub" ls rs) [a, b] t vs sub) (h3 : Yields (sides "Mul" "mul" ls rs) [a, b] t vs mul)
    (h4 : Yields (sides "Div" "div" ls rs) [a, b] t vs div) (h5 : Yields (sides "Rem" "rem" ls rs) [a, b] t vs rem)
    (h6 : ∀ v, compare o lt eq = some v → Yields [oper o] [a, b] .bool vs v) : Le m (fn (infixes o ls rs) [a, b] (result o t) vs m) := by
  have ne : ∀ {tr m}, sides tr m ls rs ≠ [] := by
    intro tr m e
    obtain ⟨l, hl'⟩ := List.exists_mem_of_ne_nil _ hl.1; obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hl.2
    have : named s!"{tr}<{r}> for {l}::{m}" ∈ sides tr m ls rs := List.mem_flatMap.2 ⟨l, hl', List.mem_map.2 ⟨r, hr, rfl⟩⟩
    rw [e] at this; cases this
  unfold infixes result trait
  split at hm; · subst_vars; exact fn_le ne fun v e _ _ => by cases e; exact h1
  split at hm; · subst_vars; exact fn_le ne fun v e _ _ => by cases e; exact h2
  split at hm; · subst_vars; exact fn_le ne fun v e _ _ => by cases e; exact h3
  split at hm; · subst_vars; exact fn_le ne fun v e _ _ => by cases e; exact h4
  split at hm; · subst_vars; exact fn_le ne fun v e _ _ => by cases e; exact h5
  · subst hm; simp only [*, ite_false]; exact fn_le (by simp) fun v e _ _ => h6 v e
theorem like_nat {i : Int} {k : Nat} {w} (h : like (.nat k) (.lit i) = some w) : ∃ j : Nat, i = j ∧ w = .nat j := by
  simp only [like] at h; split at h
  · rename_i q; cases h; exact ⟨i.toNat, by omega, rfl⟩
  · cases h
theorem like_int {i k : Int} {w} (h : like (.int k) (.lit i) = some w) : w = .int i := by
  simp only [like] at h; split at h <;> cases h; rfl
theorem binop_le (o : String) (a b : Val) : Le (binop o a b) (real.binop o a b) := by
  show Le _ (match a, b with | .nat _, .nat _ => _ | .nat _, .lit _ => _ | .lit _, .nat _ => _ | .int _, .int _ => _ | .int _, .lit _ => _ | .lit _, .int _ => _ | _, _ => _)
  split
  · exact infix_le (by simp) (by rfl) (Rt.nn_op Rt.Add_is natAdd_spec) (Rt.nn_op Rt.Sub_is natSub_spec) (Rt.nn_op Rt.Mul_is natMul_spec) (Rt.nn_op Rt.Div_is natDiv_spec)
      (Rt.nn_op Rt.Rem_is natRem_spec) fun _ => Rt.nn_cmp
  · rename_i i k
    intro v e
    cases hw : like (.nat i) (.lit k) with
    | none => simp [binop, hw] at e
    | some w =>
      obtain ⟨j, rfl, rfl⟩ := like_nat hw
      refine infix_le (by simp) ?_ (Rt.nl_op Rt.Add_is natAdd_spec) (Rt.nl_op Rt.Sub_is natSub_spec) (Rt.nl_op Rt.Mul_is natMul_spec) (Rt.nl_op Rt.Div_is natDiv_spec)
        (Rt.nl_op Rt.Rem_is natRem_spec) (fun _ => Rt.nl_cmp) v e
      simp only [binop, hw]; rfl
  · rename_i k i
    intro v e
    cases hw : like (.nat i) (.lit k) with
    | none => simp [binop, hw] at e
    | some w =>
      obtain ⟨j, rfl, rfl⟩ := like_nat hw
      refine infix_le (by simp) ?_ (Rt.ln_op Rt.Add_is natAdd_spec) (Rt.ln_op Rt.Sub_is natSub_spec) (Rt.ln_op Rt.Mul_is natMul_spec) (Rt.ln_op Rt.Div_is natDiv_spec)
        (Rt.ln_op Rt.Rem_is natRem_spec) (fun _ => Rt.ln_cmp) v e
      simp only [binop, hw]; rfl
  · exact infix_le (by simp) (by rfl) (Rt.ii_op Rt.IAdd_is intAdd_spec) (Rt.ii_op Rt.ISub_is intSub_spec) (Rt.ii_op Rt.IMul_is intMul_spec) (Rt.ii_op Rt.IDiv_is intDiv_spec)
      (Rt.ii_op Rt.IRem_is intRem_spec) fun _ => Rt.ii_cmp
  · rename_i i k
    intro v e
    cases hw : like (.int i) (.lit k) with
    | none => simp [binop, hw] at e
    | some w =>
      cases like_int hw
      refine infix_le (by simp) ?_ (Rt.il_op Rt.IAdd_is intAdd_spec) (Rt.il_op Rt.ISub_is intSub_spec) (Rt.il_op Rt.IMul_is intMul_spec) (Rt.il_op Rt.IDiv_is intDiv_spec)
        (Rt.il_op Rt.IRem_is intRem_spec) (fun _ => Rt.il_cmp) v e
      simp only [binop, hw]; rfl
  · rename_i k i
    intro v e
    cases hw : like (.int i) (.lit k) with
    | none => simp [binop, hw] at e
    | some w =>
      cases like_int hw
      refine infix_le (by simp) ?_ (Rt.li_op Rt.IAdd_is intAdd_spec) (Rt.li_op Rt.ISub_is intSub_spec) (Rt.li_op Rt.IMul_is intMul_spec) (Rt.li_op Rt.IDiv_is intDiv_spec)
        (Rt.li_op Rt.IRem_is intRem_spec) (fun _ => Rt.li_cmp) v e
      simp only [binop, hw]; rfl
  · exact .refl _

/-! ## Methods, functions and constants -/

theorem method_le (v : Val) (m : String) (vs : List Val) : Le (method v m vs) (real.method v m vs) := fun w e => by
  have e0 := e
  unfold real; dsimp only
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h
    have : method v m vs = some v := by unfold method; rw [ite_eq_left ⟨h1, h2.imp id .inr⟩]
    rw [this] at e; cases e
    split
    · exact fn_is (by simp) rfl fun _ _ => Rt.nat_clone_ret
    · exact fn_is (by simp) rfl fun _ _ => Rt.int_clone_ret
    · exact fn_is (by simp) rfl fun _ _ => Rt.list_clone_ret
    · exact fn_is (by simp) rfl fun _ _ => Rt.array_clone_ret
    · exact fn_is (by simp) rfl fun _ _ => Rt.leaf_clone_ret
    · split
      · exact fn_is (by simp) rfl fun _ _ => Rt.node_clone_ret
      · rfl
    · rfl
  · rename_i hc
    split
    · split
      · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_; simp [method] at e; subst e; exact Rt.nat_text_ret
      · split
        · rename_i h _ w' hw
          refine fn_is (by simp) e0 fun _ _ => ?_
          have : ¬ ((m = "clone" ∨ m = "as_ref" ∨ m = "to_owned")) := by rintro (rfl | rfl | rfl) <;> simp [wrapping] at hw
          simp [method, this, h, hw] at e; subst e; exact Rt.wrapping_ret hw
        · exact e0
    · split
      · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_; simp [method] at e; subst e; exact Rt.to_nat_ret
      · exact e0
    · rename_i xs
      split
      · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_; simp [method] at e; subst e; exact Rt.list_empty_ret
      split
      · subst_vars; refine fn_is (by simp) e0 fun q _ => ?_
        have := q _ (.head _)
        cases xs with
        | nil => simp [method] at e
        | cons x xs => simp [method] at e; subst e; exact Rt.head_ret (Nat.lt_of_lt_of_le this (by decide))
      split
      · subst_vars; refine fn_is (by simp) e0 fun q _ => ?_
        have := q _ (.head _)
        cases xs with
        | nil => simp [method] at e
        | cons x xs => simp [method] at e; subst e; exact Rt.tail_ret (Nat.lt_of_lt_of_le this (by decide))
      · exact e0
    · rename_i xs i
      split
      · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_
        simp [method] at e; exact Rt.nth_ret e.1 (by simpa using e.2)
      split
      · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_
        have h : 0 ≤ i ∧ w = .bool xs[i.toNat]?.isNone := by
          simp only [method, List.isEmpty_cons, Bool.false_eq_true, false_and, ite_false, show ("ends_at" = "nth") = False by simp, ite_true] at e
          split at e <;> cases e; exact ⟨by assumption, rfl⟩
        rw [h.2]; exact Rt.ends_ret h.1
      · rename_i h1 h2; simp [method, h1, h2] at e
    · split
      · subst_vars; refine fn_is (by simp) e0 fun q _ => ?_; simp [method] at e; subst e; exact Rt.size_ret (Nat.lt_of_lt_of_le (q _ (.head _)) (by decide))
      split
      · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_; simp [method] at e; subst e; exact Rt.to_vec_ret
      · exact e0
    · split
      · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_; simp [method] at e; subst e; exact Rt.leaf_empty_ret
      · exact e0
    · split
      · split
        · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_; simp [method] at e; subst e; exact Rt.node_empty_ret
        split
        · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_; simp [method] at e; subst e; exact Rt.node_node_ret
        · exact e0
      · exact e0
    · exact e0

theorem rt_le (f : String) (vs : List Val) : Le (rt f vs) (rtFn f vs) := fun w e => by
  have e0 := e
  have big : ∀ {k : Nat}, k < 2 ^ 63 → k < 2 ^ 64 := fun h => Nat.lt_of_lt_of_le h (by decide)
  have big1 : ∀ {k : Nat}, k < 2 ^ 63 → k + 1 < 2 ^ 64 := fun h => Nat.lt_of_le_of_lt h (by decide)
  have to {ts t} (hs : table.lookup f = some (ts, t)) (r : (∀ u ∈ vs, Fits u) → Fits w → Yields [named f] ts t vs w) : rtFn f vs = some w := by
    unfold rtFn; rw [hs]; exact fn_is (by simp) e0 r
  unfold rt at e
  split at e
  · split at e <;> cases e; subst_vars; exact to rfl fun _ _ => Rt.str_lt_ret
  · split at e <;> cases e; subst_vars; exact to rfl fun _ _ => Rt.chars_ret
  · repeat' split at e
    all_goals first | (cases e; done) | (subst_vars; cases e)
    · exact to rfl fun _ _ => Rt.char_ret
    · exact to rfl fun _ q => Rt.index_ret q
  · split at e
    · subst_vars; obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.1 e; exact to rfl fun _ _ => Rt.string_ret h
    split at e
    · subst_vars; cases e; exact to rfl fun _ _ => Rt.array_ret
    split at e
    · subst_vars; cases e; exact to rfl fun q _ => Rt.reverse_ret (big1 (q _ (.head _)))
    · cases e
  · repeat' split at e
    all_goals first | (cases e; done) | (subst_vars; cases e)
    · exact to rfl fun _ _ => Rt.list_of_ret
    · exact to rfl fun _ _ => Rt.into_vec_ret
  · repeat' split at e
    all_goals first | (cases e; done) | (subst_vars; cases e)
    · exact to rfl fun _ q => Rt.reverse_onto_ret (by have := big1 q; rwa [List.length_append, List.length_reverse] at this)
    · exact to rfl fun _ q => Rt.cons_ret (big q)
  · split at e <;> cases e; subst_vars; exact to rfl fun _ q => Rt.cons_ret (big q)
  · repeat' split at e
    all_goals first | (cases e; done) | (subst_vars; cases e)
    · exact to rfl fun _ _ => Rt.append_ret
    · exact to rfl fun _ _ => Rt.push_ret
  · split at e <;> cases e; subst_vars; exact to rfl fun _ _ => Rt.push_ret
  · split at e
    · rename_i h; obtain ⟨rfl, h⟩ := h; cases e; exact to rfl fun q _ => Rt.set_ret h (big (q _ (.tail _ (.tail _ (.head _)))))
    · cases e
  · split at e <;> cases e; subst_vars; exact to rfl fun q _ => Rt.slice_ret (big (q _ (.head _)))
  · split at e <;> cases e; subst_vars; exact to rfl fun _ _ => Rt.node_ret
  · cases e

/-- `T::f` and `rt::f`, but for a function of one value that isn't `from` or `lit`. -/
theorem static_two {t f : String} {vs w} (e : static [t, f] vs = some w) :
    t = "rt" ∧ rt f vs = some w ∨ t ≠ "rt" ∧ ∃ v, vs = [v] ∧ (f = "from" ∧ ((∃ n, v = .nat n) ∨ (∃ w n, v = .u w n) ∨ ∃ i, v = .lit i) ∨ f = "lit" ∧ ∃ s, v = .str s) := by
  have two (e : (if t = "rt" then rt f vs else none) = some w) : t = "rt" ∧ rt f vs = some w := by
    split at e
    · exact ⟨by assumption, e⟩
    · cases e
  match vs with
  | [] => exact .inl (two e)
  | _ :: _ :: _ => exact .inl (two e)
  | [v] =>
    unfold static at e; dsimp only at e
    split at e
    · subst_vars
      refine .inr ⟨?_, v, rfl, .inl ⟨rfl, ?_⟩⟩
      · rintro rfl; cases v <;> simp at e
      · cases v <;> first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, _, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩) | cases e
    split at e
    · subst_vars
      refine .inr ⟨?_, v, rfl, .inr ⟨rfl, ?_⟩⟩
      · rintro rfl; cases v <;> simp at e
      · cases v <;> first | exact ⟨_, rfl⟩ | cases e
    · exact .inl (two e)
theorem static_le (p : List String) (vs : List Val) : Le (static p vs) (real.static p vs) := fun w e => by
  have e0 := e
  unfold real; dsimp only
  split
  · rename_i t f _
    rcases static_two e with ⟨rfl, h⟩ | ⟨ht, v, rfl, ⟨rfl, h⟩ | ⟨rfl, s, rfl⟩⟩
    · rw [ite_eq_left rfl]; exact rt_le _ _ _ h
    · rw [ite_eq_right ht, ite_eq_left rfl]
      rcases h with ⟨n, rfl⟩ | ⟨u, n, rfl⟩ | ⟨i, rfl⟩ <;> dsimp only
      · split
        · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_; simp [static] at e; subst e; exact Rt.from_nat_ret
        · rename_i h; simp [static, h] at e
      · split
        · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_; simp [static] at e; subst e; exact Rt.from_u64_ret
        · rename_i h; simp [static, h] at e
      · split
        · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_
          simp only [static, ite_true] at e; obtain ⟨j, rfl, rfl⟩ := like_nat e; exact Rt.from_lit_ret
        split
        · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_; simp [static] at e; subst e; exact Rt.ifrom_lit_ret
        · rename_i h h'; simp [static, h, h'] at e
    · rw [ite_eq_right ht, ite_eq_right (by decide), ite_eq_left rfl]
      split
      · subst_vars; refine fn_is (by simp) e0 fun q _ => ?_
        simp [static] at e; obtain ⟨m, h, rfl⟩ := e; exact Rt.lit_nat_ret h (q _ (.head _))
      split
      · subst_vars; refine fn_is (by simp) e0 fun q _ => ?_
        simp [static] at e; obtain ⟨m, h, rfl⟩ := e; exact Rt.lit_int_ret h (q _ (.head _))
      · rename_i h h'; simp [static, h, h'] at e
  · rename_i r t f xs
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      refine fn_is (by simp) e0 fun _ _ => ?_
      simp [static] at e; rw [← e.2]; exact Rt.array_from_ret
    · rename_i h; simp only [static] at e; split at e
      · rename_i q; exact (h q.2).elim
      · cases e
  · rename_i r t f
    split
    · rename_i h; simp [static, h] at e
    split
    · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_; simp [static] at e; rw [← e.2]; exact Rt.list_new_ret
    split
    · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_; simp [static] at e; rw [← e.2]; exact Rt.map_new_ret
    split
    · subst_vars; refine fn_is (by simp) e0 fun _ _ => ?_; simp [static] at e; rw [← e.2]; exact Rt.array_new_ret
    · rename_i h1 h2 h3; simp [static, h1, h2, h3] at e
  · exact e0
theorem global_le (p : List String) : Le (global p) (real.global p) := fun w e => by
  have e0 := e
  unfold real; dsimp only
  split
  · split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp [global] at e; subst e; exact fn_is (by simp) rfl fun _ _ => Rt.zero_ret
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp [global] at e; subst e; exact fn_is (by simp) rfl fun _ _ => Rt.izero_ret
    · exact e0
  · exact e0
theorem items_is (xs : List Val) : real.items xs = some xs := by
  unfold real; dsimp only; rw [fn_is (by simp) rfl fun _ _ => Rt.deref_ret]; rfl

/-! ## What a run gives with the model's functions, it gives with these -/

structure Over (n : Nat) : Prop where
  eval : ∀ M ρ e, Le (@eval model n M ρ e) (@eval real n M ρ e)
  evals : ∀ M ρ es, Le (@evals model n M ρ es) (@evals real n M ρ es)
  block : ∀ M ρ b, Le (@block model n M ρ b) (@block real n M ρ b)
  stmts : ∀ M ρ ss e, Le (@stmts model n M ρ ss e) (@stmts real n M ρ ss e)
  loop : ∀ M ρ b, Le (@loop model n M ρ b) (@loop real n M ρ b)
  call : ∀ M f vs, Le (@call model n M f vs) (@call real n M f vs)
theorem over (n : Nat) : Over n := by
  induction n with
  | zero => constructor <;> intros <;> exact fun r h => absurd h (by simp [eval, evals, block, stmts, loop, call])
  | succ n ih =>
    constructor
    · intro M ρ e
      rw [@eval.eq_def model, @eval.eq_def real]
      cases e with
      | path p =>
        dsimp only
        split
        · split
          · exact .refl _
          · exact .map (global_le _)
        · exact .map (global_le _)
      | int | chr | str | unreachable | cont => exact Le.refl _
      | un | cast | field => exact .next (ih.eval _ _ _) fun _ _ => .refl _
      | bin =>
        refine .next (ih.eval _ _ _) fun v ρ => ?_
        dsimp only
        split
        · split <;> first | exact ih.eval _ _ _ | exact .refl _
        · split
          · split <;> first | exact ih.eval _ _ _ | exact .refl _
          · exact .next (ih.eval _ _ _) fun _ _ => .map (binop_le _ _ _)
      | method => exact .next (ih.eval _ _ _) fun _ _ => .bind (ih.evals _ _ _) fun _ => .map (method_le _ _ _)
      | index =>
        refine .next (ih.eval _ _ _) fun v _ => .next (ih.eval _ _ _) fun i _ => ?_
        dsimp only
        split
        · rw [items_is]; exact .refl _
        · exact .refl _
      | tuple => exact .bind (ih.evals _ _ _) fun _ => .refl _
      | struct p fs base =>
        refine .bind (ih.evals _ _ _) fun _ => ?_
        cases base with
        | none => exact .refl _
        | some b => exact .next (ih.eval _ _ _) fun _ _ => .refl _
      | call f es =>
        refine .bind (ih.evals _ _ _) fun _ => ?_
        dsimp only
        split
        · split
          · exact .refl _
          · exact .refl _
          · split
            · exact .map (ih.call _ _ _)
            · exact .map (static_le _ _)
        · exact .map (static_le _ _)
        · exact .refl _
      | isMatch => exact .next (ih.eval _ _ _) fun _ _ => .refl _
      | ifE q a b =>
        refine .next (ih.eval _ _ _) fun v ρ => ?_
        split
        · exact ih.block _ _ _
        · cases b with | none => exact .refl _ | some b => exact ih.block _ _ _
        · exact .refl _
      | ifLet p e a b =>
        refine .next (ih.eval _ _ _) fun v ρ => .bind (.refl _) fun r => ?_
        cases r with
        | some new => exact .map (ih.block _ _ _)
        | none => cases b with | none => exact .refl _ | some b => exact ih.block _ _ _
      | matchE => exact .next (ih.eval _ _ _) fun _ _ => .bind (.refl _) fun _ => .map (ih.eval _ _ _)
      | block => exact ih.block _ _ _
      | ret => exact .next (ih.eval _ _ _) fun _ _ => .refl _
    · intro M ρ es
      rw [@evals.eq_def model, @evals.eq_def real]
      cases es with
      | nil => exact .refl _
      | cons e es =>
        intro r hr
        dsimp only at hr
        cases h : @eval model n M ρ e with
        | none => rw [h] at hr; cases hr
        | some c =>
          rw [h] at hr
          simp only [ih.eval _ _ _ _ h]
          cases c with | val v ρ' => exact Le.map (ih.evals _ _ _) r hr | _ => cases hr
    · intro M ρ b
      cases b
      simp only [block]
      exact .map (ih.stmts _ _ _ _)
    · intro M ρ ss e
      rw [@stmts.eq_def model, @stmts.eq_def real]
      cases ss with
      | nil => cases e with | none => exact .refl _ | some e => exact ih.eval _ _ _
      | cons s ss =>
        cases s with
        | letS x ty e =>
          cases e with
          | none => exact ih.stmts _ _ _ _
          | some e => exact .next (ih.eval _ _ _) fun _ _ => .bind (.refl _) fun _ => ih.stmts _ _ _ _
        | letElse p e b =>
          refine .next (ih.eval _ _ _) fun v ρ => .bind (.refl _) fun r => ?_
          cases r with
          | some new => exact ih.stmts _ _ _ _
          | none =>
            intro r hr
            cases h : @block model n M ρ b with
            | none => rw [h] at hr; cases hr
            | some c => rw [h] at hr; rw [ih.block _ _ _ _ h]; exact hr
        | assign x e =>
          refine .next (ih.eval _ _ _) fun v ρ => ?_
          split
          · exact ih.stmts _ _ _ _
          · exact .refl _
        | run e => exact .next (ih.eval _ _ _) fun _ _ => ih.stmts _ _ _ _
    · intro M ρ b r hr
      rw [@loop.eq_def model] at hr; rw [@loop.eq_def real]; dsimp only at hr ⊢
      cases h : @block model n M ρ b with
      | none => rw [h] at hr; cases hr
      | some c =>
        rw [h] at hr; rw [ih.block _ _ _ _ h]
        cases c with | ret => exact hr | val | cont => exact ih.loop _ _ _ _ hr
    · intro M f vs
      rw [@call.eq_def model, @call.eq_def real]
      dsimp only
      cases M.fns.find? (·.name == f) with
      | none => exact .refl _
      | some g =>
        dsimp only
        split
        · exact .refl _
        · split
          · exact ih.loop _ _ _
          · intro r hr
            cases h : @block model n M (g.params.zip vs).reverse g.body with
            | none => rw [h] at hr; cases hr
            | some c => rw [h] at hr; rw [ih.block _ _ _ _ h]; exact hr

/-- What a file's theorem says of a function, it says of it with rt.rs and num.rs as they are. -/
theorem real_ok [J0 : JHost] {D : Types} {W : Tree.W} {fns : List Fn} {h : Nat → List Val → Option Val} {ts r vs v f}
    (H : ∀ us, AreHeld D (Tree.holds W) ts vs us → ∃ u, IsHeld D (Tree.holds W) r v u ∧ Gives (@Model.call model · ⟨fns, h⟩ f us) u) :
    ∀ us, AreHeld D (Tree.holds W) ts vs us → ∃ u, IsHeld D (Tree.holds W) r v u ∧ Gives (@Model.call real · ⟨fns, h⟩ f us) u := fun us hu =>
  let ⟨u, a, k, c⟩ := H us hu; ⟨u, a, k, fun n hn => (over n).call _ f us u (c n hn)⟩
end Leanto.Backend.Rust.Real
