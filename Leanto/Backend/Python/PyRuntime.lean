import Leanto.Backend.Python.PyModel
/-!
# What the model says of rt.py is what rt.py does

PyModel.lean says what each function of rt.py gives (`fn`, `parts`, `whole`). Here each function is copied from rt.py, and
where the model has a value for it, that is what the copy gives. (Where the model has none, it says nothing. The arithmetic is in
Python.lean, which the model uses as it is.)

Trusted, besides what Python.lean and PyModel.lean say of Python: the loops are the recursions they are copied as; `str(n)` gives the
digits of a number of no more than 4,300 of them, and raises `ValueError` for others; a `str` here has no half of a surrogate pair, so that
`x.encode()` doesn't raise; `any(map(f, xs))` calls `f` until it gives `True`.
-/
namespace Leanto.Backend.Python.Model.Runtime
open Leanto.Verification Correctness.Runtime.Python
open Check.Read hiding Lang
open Leanto.Backend.Dyn Leanto.Backend.Python.Model

/-! ## Lists -/

theorem items_ofItems (r : List Val) : ∀ vs, items (ofItems vs (ofItems r)) = some (vs ++ r)
  | [] => by induction r with | nil => rfl | cons v r ih => show items (.tup [v, ofItems r]) = _; rw [items]; simpa [ofItems] using ih
  | v :: vs => by show items (.tup [v, ofItems vs (ofItems r)]) = _; rw [items, items_ofItems r vs]; rfl
theorem ofItems_of : ∀ {l : Val} {vs}, items l = some vs → l = ofItems vs := by
  intro l vs h
  fun_induction items l generalizing vs with
  | case1 => cases h; rfl
  | case2 h' t ih => obtain ⟨us, h1, rfl⟩ := Option.map_eq_some_iff.1 h; rw [ih h1]; rfl
  | case3 => cases h
theorem ofItems_append (vs us : List Val) (r : Val) : ofItems (vs ++ us) r = ofItems vs (ofItems us r) := by simp [ofItems]
/-- `for x in reversed(xs): r = (f(x), r)` -/
def consAll (r : Val) (xs : List Val) : Val := xs.reverse.foldl (fun r x => .tup [x, r]) r
theorem consAll_eq (r : Val) (xs) : consAll r xs = ofItems xs r := by simp [consAll, ofItems]

/- source: Leanto/Backend/Python/rt.py
def chars(s: str) -> List[int]:
    """A string's characters, as numbers."""
    r: List[int] = None
    for c in reversed(s):
        r = (ord(c), r)
    return r
-/
def rt_chars (s : String) : Val := consAll .nil (s.toList.map fun c => .int c.toNat)
theorem chars (s : String) : fn "rt.chars" [.str s] = some (rt_chars s) := by rw [rt_chars, consAll_eq]; rfl

/- source: Leanto/Backend/Python/rt.py
def array[A](l: List[A]) -> tuple[A, ...]:
    """A list as a tuple."""
    r: list[A] = []
    while l is not None:
        r.append(l[0])
        l = l[1]
    return tuple(r)
-/
def rt_array (r : List Val) : Val → Option (List Val)
  | .nil => some r
  | .tup [h, t] => rt_array (r ++ [h]) t
  | _ => none
theorem array_loop : ∀ (vs r : List Val), rt_array r (ofItems vs) = some (r ++ vs)
  | [], r => by simp [ofItems, rt_array]
  | v :: vs, r => by show rt_array r (.tup [v, ofItems vs]) = _; rw [rt_array, array_loop vs]; simp
theorem array {l v : Val} (h : fn "rt.array" [l] = some v) : (rt_array [] l).map Val.tup = some v := by
  obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 (show (items l).map Val.tup = _ from h)
  rw [ofItems_of h1, array_loop]; rfl

/- source: Leanto/Backend/Python/rt.py
def string(l: List[int]) -> str:
    return "".join(map(chr, array(l)))
-/
def rt_string (l : Val) : Option Val := (rt_array [] l).bind fun vs => (chars? vs).map fun ns => .str (String.ofList (ns.map fun n => Char.ofNat (HostPyChr n)))
theorem string {l v : Val} (h : fn "rt.string" [l] = some v) : rt_string l = some v := by
  obtain ⟨vs, h1, h⟩ := Option.bind_eq_some_iff.1 (show (items l).bind _ = _ from h)
  rw [rt_string, ofItems_of h1, array_loop]; exact h

/- source: Leanto/Backend/Python/rt.py
def arr_set[A](xs: tuple[A, ...], i: int, x: A) -> tuple[A, ...]:
    r = list(xs)
    r[i] = x
    return tuple(r)
-/
/-- An index below zero counts from the end. -/
def rt_arr_set (xs : List Val) (i : Int) (x : Val) : Option (List Val) :=
  let j := if i < 0 then i + xs.length else i
  if 0 ≤ j ∧ j < xs.length then some (xs.set j.toNat x) else none
theorem arr_set {xs : List Val} {i : Int} {x v : Val} (h : fn "rt.arr_set" [.tup xs, .int i, x] = some v) : (rt_arr_set xs i x).map Val.tup = some v := by
  replace h : (if 0 ≤ i ∧ i.toNat < xs.length then some (Val.tup (xs.set i.toNat x)) else none) = some v := h
  split at h <;> cases h
  rename_i hi
  simp only [rt_arr_set, show ¬ i < 0 by omega, ite_false, show 0 ≤ i ∧ i < xs.length by omega, and_self, ite_true, Option.map_some]

/- source: Leanto/Backend/Python/rt.py
def push[A](xs: tuple[A, ...], x: A) -> tuple[A, ...]:
    return (*xs, x)
-/
theorem push (xs : List Val) (x : Val) : fn "rt.push" [.tup xs, x] = some (.tup (xs ++ [x])) := rfl

/- source: Leanto/Backend/Python/rt.py
def list_of[A](xs: Iterable[A]) -> List[A]:
    """A tuple, or anything that has elements, as a list."""
    r: List[A] = None
    for x in reversed(tuple(xs)):
        r = (x, r)
    return r
-/
theorem list_of (xs : List Val) : fn "rt.list_of" [.tup xs] = some (consAll .nil xs) := by rw [consAll_eq]; rfl

/- source: Leanto/Backend/Python/rt.py
def reverse[A](l: List[A]) -> List[A]:
    r: List[A] = None
    while l is not None:
        r = (l[0], r)
        l = l[1]
    return r
-/
/- source: Leanto/Backend/Python/rt.py
def reverse_onto[A](l: List[A], rest: List[A]) -> List[A]:
    """`l` backwards, then `rest`."""
    while l is not None:
        rest = (l[0], rest)
        l = l[1]
    return rest
-/
def rt_reverse_onto (r : Val) : Val → Option Val
  | .nil => some r
  | .tup [h, t] => rt_reverse_onto (.tup [h, r]) t
  | _ => none
theorem reverse_loop : ∀ (vs : List Val) (r : Val), rt_reverse_onto r (ofItems vs) = some (ofItems vs.reverse r)
  | [], r => rfl
  | v :: vs, r => by show rt_reverse_onto r (.tup [v, ofItems vs]) = _; rw [rt_reverse_onto, reverse_loop vs, List.reverse_cons, ofItems_append]; rfl
theorem reverse {l v : Val} (h : fn "rt.reverse" [l] = some v) : rt_reverse_onto .nil l = some v := by
  obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 (show (items l).map (fun vs => ofItems vs.reverse) = _ from h)
  rw [ofItems_of h1, reverse_loop]
theorem reverse_onto {l r v : Val} (h : fn "rt.reverse_onto" [l, r] = some v) : rt_reverse_onto r l = some v := by
  obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 (show (items l).map (fun vs => ofItems vs.reverse r) = _ from h)
  rw [ofItems_of h1, reverse_loop]

/-! ## Numbers as text -/

/-- The last `k` digits of `b`. -/
def digits : Nat → Nat → List Char | 0, _ => [] | k + 1, b => digits k (b / 10) ++ [Nat.digitChar (b % 10)]
theorem digits_zero : ∀ k, digits k 0 = List.replicate k '0'
  | 0 => rfl
  | k + 1 => by rw [digits, Nat.zero_div, digits_zero k, List.replicate_succ']; rfl
theorem toDigits_split {a : Nat} (ha : 0 < a) : ∀ (k b : Nat), b < 10 ^ k → Nat.toDigits 10 (a * 10 ^ k + b) = Nat.toDigits 10 a ++ digits k b
  | 0, b, h => by have : b = 0 := by simpa using h
                  subst this; simp [digits]
  | k + 1, b, h => by
    have e : a * 10 ^ (k + 1) + b = 10 * (a * 10 ^ k + b / 10) + b % 10 := by rw [Nat.pow_succ]; have := Nat.div_add_mod b 10; rw [Nat.mul_add, Nat.add_assoc, this, ← Nat.mul_assoc a, Nat.mul_comm 10 (a * _)]
    have hp : 0 < a * 10 ^ k + b / 10 := Nat.lt_of_lt_of_le (Nat.mul_pos ha (Nat.pow_pos (by decide))) (Nat.le_add_right _ _)
    rw [e, ← Nat.toDigits_append_toDigits (by decide) hp (Nat.mod_lt _ (by decide)), toDigits_split ha k (b / 10) (by rw [Nat.pow_succ] at h; omega), digits, List.append_assoc, Nat.toDigits_of_lt_base (Nat.mod_lt _ (by decide))]
/-- `s.rjust(k, "0")` -/
def rjust (k : Nat) (s : List Char) : List Char := List.replicate (k - s.length) '0' ++ s
theorem rjust_ok : ∀ (k b : Nat), 0 < k → b < 10 ^ k → rjust k (Nat.toDigits 10 b) = digits k b
  | 1, b, _, h => by
    rw [Nat.pow_one] at h
    rw [rjust, Nat.toDigits_of_lt_base h]; simp [digits, Nat.mod_eq_of_lt h]
  | k + 2, b, _, h => by
    by_cases hb : b < 10
    · rw [rjust, Nat.toDigits_of_lt_base hb, digits, Nat.div_eq_of_lt hb, digits_zero, Nat.mod_eq_of_lt hb]; rfl
    · have ih := rjust_ok (k + 1) (b / 10) (by omega) (by rw [Nat.pow_succ] at h; omega)
      rw [digits, ← ih, rjust, rjust, Nat.toDigits_of_base_le (by decide) (by omega), List.length_append, List.length_singleton, show k + 2 - ((Nat.toDigits 10 (b / 10)).length + 1) = k + 1 - (Nat.toDigits 10 (b / 10)).length by omega, List.append_assoc]
-- model: `str(n)` for `n` ≥ 0 (Python reference, "Integer string conversion length limitation"); `none`: `ValueError`.
def HostPyMaxDigits : Nat := 4300
def HostPyStr (n : Nat) : Option (List Char) := if n < 10 ^ HostPyMaxDigits then some (Nat.toDigits 10 n) else none
theorem max_two : 2 ≤ HostPyMaxDigits := by decide
theorem str_or (n : Nat) : HostPyStr n = some (Nat.toDigits 10 n) ∨ HostPyStr n = none ∧ 100 ≤ n :=
  if h : n < 10 ^ HostPyMaxDigits then .inl (if_pos h)
  else .inr ⟨if_neg h, Nat.le_trans (Nat.pow_le_pow_right (n := 10) (by decide) max_two) (Nat.not_lt.1 h)⟩
attribute [local irreducible] HostPyStr
-- model: `n.bit_length()` for `n` > 0 (Python reference, `int.bit_length`).
def HostPyBitLength (n : Nat) : Nat := n.log2 + 1

/- source: Leanto/Backend/Python/rt.py
def nat_repr(n: int) -> str:
    try:
        return str(n)
    except ValueError:  # Python refuses numbers of more than 4,300 digits: halve them
        half = n.bit_length() * 3 // 20
        a, b = divmod(n, 10**half)
        return nat_repr(a) + nat_repr(b).rjust(half, "0")
-/
/-- `none`: more than `fuel` calls deep. -/
def rt_nat_repr : Nat → Nat → Option (List Char)
  | 0, _ => none
  | fuel + 1, n => match HostPyStr n with
    | some s => some s
    | none =>
      let half := HostPyBitLength n * 3 / 20
      let (a, b) := (n / 10 ^ half, n % 10 ^ half)
      do some ((← rt_nat_repr fuel a) ++ rjust half (← rt_nat_repr fuel b))
/-- What the halves are. -/
theorem halves {n half : Nat} (big : 100 ≤ n) (hh : HostPyBitLength n * 3 / 20 = half) :
    0 < half ∧ n % 10 ^ half < 10 ^ half ∧ 0 < n / 10 ^ half ∧ n / 10 ^ half < n ∧ n % 10 ^ half < n := by
  have n0 : n ≠ 0 := by omega
  have l6 : 6 ≤ n.log2 := (Nat.le_log2 n0).2 (by omega)
  rw [HostPyBitLength] at hh
  have h1 : 0 < half := by omega
  have h2 : 4 * half ≤ n.log2 := by omega
  have h3 : 10 ^ half ≤ n := Nat.le_trans (Nat.pow_le_pow_left (show 10 ≤ 2 ^ 4 by decide) half) (by rw [← Nat.pow_mul]; exact (Nat.le_log2 n0).1 h2)
  have h4 : 1 < 10 ^ half := Nat.one_lt_pow (by omega) (by decide)
  have h5 : n % 10 ^ half < 10 ^ half := Nat.mod_lt _ (by omega)
  exact ⟨h1, h5, Nat.div_pos h3 (by omega), Nat.div_lt_self (by omega) h4, by omega⟩
theorem nat_repr_ok (fuel : Nat) : ∀ n : Nat, n < fuel → rt_nat_repr fuel n = some (Nat.toDigits 10 n) := by
  induction fuel with
  | zero => intro n h; omega
  | succ fuel ih =>
    intro n h
    rw [rt_nat_repr]
    rcases str_or n with e | ⟨e, big⟩
    · rw [e]
    · rw [e]
      generalize hh : HostPyBitLength n * 3 / 20 = half
      obtain ⟨h1, h2, h3, h4, h5⟩ := halves big hh
      dsimp only
      rw [ih _ (by omega), ih _ (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some, rjust_ok half _ h1 h2]
      rw [← toDigits_split h3 _ _ h2, Nat.mul_comm, Nat.div_add_mod]
theorem nat_repr (n : Nat) : ∃ fuel, fn "rt.nat_repr" [.int n] = (rt_nat_repr fuel n).map fun s => .str (String.ofList s) :=
  ⟨n + 1, by rw [nat_repr_ok _ _ (Nat.lt_succ_self n)]; exact ite_eq_left (by omega)⟩

/- source: Leanto/Backend/Python/rt.py
def int_to_nat(a: int) -> int:
    return a if a > 0 else 0
-/
theorem int_to_nat (a : Int) : fn "rt.int_to_nat" [.int a] = some (.int (if a > 0 then a else 0)) := rfl

/-! ## Checks -/

/- source: Leanto/Backend/Python/rt.py
def untyped(x: object) -> Any:
    """`x`, for a check of what a type parameter stands for."""
    return x
-/
theorem untyped (x : Val) : fn "rt.untyped" [x] = some x := rfl

/- source: Leanto/Backend/Python/rt.py
def bad_str(x: object) -> bool:
    if type(x) is not str:
        return True
    if x.isascii():
        return False
    try:
        x.encode()
    except UnicodeEncodeError:  # half of a surrogate pair
        return True
    return False
-/
def rt_bad_str (x : Val) : Bool := if !typeIs x "str" then true else false
theorem bad_str (x : Val) : fn "rt.bad_str" [x] = some (.bool (rt_bad_str x)) := by cases x <;> first | rfl | simp [fn, rt_bad_str, typeIs]

/- source: Leanto/Backend/Python/rt.py
def bad_char(x: object) -> bool:
    return type(x) is not int or x < 0 or char_of_nat(x) != x
-/
def rt_bad_char : Val → Bool
  | .int i => decide (i < 0) || rt_char_of_nat i.toNat != i.toNat
  | _ => true
theorem bad_char (x : Val) : fn "rt.bad_char" [x] = some (.bool (rt_bad_char x)) := by
  cases x <;> first | rfl | skip
  rename_i i
  show some (Val.bool !decide (0 ≤ i ∧ i.toNat.isValidChar)) = _
  congr 2
  rw [rt_bad_char, rt_char_of_nat, HostPyChr, HostPyNulChar]
  have e : i.toNat.isValidChar ↔ (i.toNat < 0xD800 ∨ 0xDFFF < i.toNat ∧ i.toNat ≤ 0x10FFFF) := by unfold Nat.isValidChar; omega
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, e]
  split <;> omega

/- source: Leanto/Backend/Python/rt.py
def bad_types(x: Any, *types: type) -> bool:
    """Not a tuple of values of these types."""
    if type(x) is not tuple:
        return True
    xs: tuple[Any, ...] = x
    return not set(map(type, xs)) <= set(types)
-/
def rt_bad_types (t : String) : Val → Bool | .tup xs => !xs.all (typeIs · t) | _ => true
theorem bad_types (x : Val) (t) : fn "rt.bad_types" [x, .str t] = some (.bool (rt_bad_types t x)) := by cases x <;> rfl

/- source: Leanto/Backend/Python/rt.py
def bad_nats(x: Any) -> bool:
    return bad_types(x, int) or (len(x) > 0 and min(x) < 0)
-/
def isNeg : Val → Bool | .int i => decide (i < 0) | _ => false
/-- `min(x) < 0`: one of them is. -/
def rt_bad_nats (x : Val) : Bool := rt_bad_types "int" x || match x with | .tup xs => xs.any isNeg | _ => false
theorem bad_nats (x : Val) : fn "rt.bad_nats" [x] = some (.bool (rt_bad_nats x)) := by
  cases x <;> first | rfl | skip
  rename_i xs
  show some (Val.bool !xs.all isNat) = _
  congr 2
  show _ = (!xs.all (typeIs · "int") || xs.any isNeg)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, List.any_cons, Bool.not_and, ih]
    cases x <;> simp [isNat, isNeg, typeIs]
    rename_i i
    by_cases h : i < 0 <;> simp [h, show (0 ≤ i ↔ ¬ i < 0) by omega]

/-- `any(map(bad, xs))`, where `bad` may give no answer. -/
def anyOf (bad : Val → Option Bool) : List Val → Option Bool
  | [] => some false
  | x :: xs => (bad x).bind fun b => if b then some true else anyOf bad xs
theorem any_ok {bad : Val → Option Bool} : ∀ {xs bs}, xs.mapM bad = some bs → anyOf bad xs = some (bs.any id)
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; rw [anyOf, h1, Option.bind_some, any_ok h2]; cases b <;> rfl
theorem bools_ok : ∀ bs : List Bool, bools? (bs.map Val.bool) = some bs
  | [] => rfl
  | b :: bs => by rw [List.map_cons, bools?, bools_ok bs]; rfl
/-- What the model has of a function that is given the check `bad`. -/
def given (f : String) (bad : Val → Option Bool) (x : Val) : Option Val := (parts f x).bind fun us => (us.mapM bad).bind fun bs => whole f x (bs.map .bool)
theorem given_some {f bad x v} (h : given f bad x = some v) : ∃ us bs, parts f x = some us ∧ us.mapM bad = some bs ∧ whole f x (bs.map .bool) = some v := by
  obtain ⟨us, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨bs, h2, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨us, bs, h1, h2, h⟩

/- source: Leanto/Backend/Python/rt.py
def bad_array(x: Any, bad: Callable[[Any], bool]) -> bool:
    if type(x) is not tuple:
        return True
    xs: tuple[Any, ...] = x
    return any(map(bad, xs))
-/
def rt_bad_array (bad : Val → Option Bool) : Val → Option Bool | .tup xs => anyOf bad xs | _ => some true
theorem bad_array {bad x v} (h : given "rt.bad_array" bad x = some v) : (rt_bad_array bad x).map Val.bool = some v := by
  obtain ⟨us, bs, h1, h2, h⟩ := given_some h
  simp only [whole, bools_ok, Option.bind_some, Option.some.injEq] at h; subst h
  cases x <;> first | rfl | skip
  cases h1
  rw [rt_bad_array, any_ok h2]; simp

/- source: Leanto/Backend/Python/rt.py
def bad_list[A](x: List[A] | None, bad: Callable[[A], bool]) -> bool:
    while x is not None:
        if type(x) is not tuple:
            return True
        cell: tuple[Any, ...] = x
        if len(cell) != 2 or bad(cell[0]):
            return True
        x = cell[1]
    return False
-/
def rt_bad_list (bad : Val → Option Bool) : Val → Option Bool
  | .nil => some false
  | .tup [h, t] => (bad h).bind fun b => if b then some true else rt_bad_list bad t
  | _ => some true
theorem bad_list {bad x v} (h : given "rt.bad_list" bad x = some v) : (rt_bad_list bad x).map Val.bool = some v := by
  obtain ⟨us, bs, h1, h2, h⟩ := given_some h
  simp only [whole, bools_ok, Option.bind_some, Option.some.injEq] at h; subst h; cases h1
  suffices rt_bad_list bad x = some (bs.any id || !(heads x).2) by rw [this]; rfl
  clear h
  fun_induction heads x generalizing bs with
  | case1 => cases h2; rfl
  | case2 h t ih =>
    rw [List.mapM_cons] at h2
    obtain ⟨b, h1, h2⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨bs, h3, h2⟩ := Option.bind_eq_some_iff.1 h2
    cases h2; rw [rt_bad_list, h1, Option.bind_some, ih _ h3]; cases b <;> rfl
  | case3 x h1 h' =>
    cases h2
    rw [rt_bad_list.eq_def]
    split <;> first | rfl | (exfalso; first | exact h1 rfl | exact h' _ _ rfl)

/- source: Leanto/Backend/Python/rt.py
def host_result[A](v: A, bad: Callable[[Any], bool], want: str) -> A:
    """What a host function returned, refused where it is not of the type it should be."""
    if bad(v):
        raise refused("a callback's result", want, v)
    return v
-/
def rt_host_result (bad : Val → Option Bool) (v : Val) : Option Val := (bad v).bind fun b => if b then none else some v
theorem host_result {bad x v} (h : given "rt.host_result" bad x = some v) : rt_host_result bad x = some v := by
  obtain ⟨us, bs, h1, h2, h⟩ := given_some h
  cases h1
  rw [List.mapM_cons] at h2
  obtain ⟨b, h1, h2⟩ := Option.bind_eq_some_iff.1 h2
  cases h2
  simp only [whole, bools_ok, Option.bind_some, List.any_cons, List.any_nil, Bool.or_false, id] at h
  rw [rt_host_result, h1, Option.bind_some]; simpa using h
end Leanto.Backend.Python.Model.Runtime
