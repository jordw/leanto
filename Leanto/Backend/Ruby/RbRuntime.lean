import Leanto.Backend.Ruby.RbModel
/-!
# What the model says of rt.rb is what rt.rb does

RbModel.lean says what each function of rt.rb gives (`fn`, `parts`, `whole`). Here each function is copied from rt.rb, and where
the model has a value for it, that is what the copy gives. (Where the model has none, it says nothing. The arithmetic is in
Ruby.lean, which the model uses as it is.)

Trusted, besides what Ruby.lean and RbModel.lean say of Ruby: the loops are the recursions they are copied as; a `String` here is one
of UTF-8 that is valid, whose `codepoints` are its characters' numbers, and `pack("U*")` makes one of them; `each` and `all?` ask each
element; `x.min` is the least of them; `names.include?(x)` and `==` between symbols are equality.
-/
namespace Leanto.Backend.Ruby.Model.Runtime
open Leanto.Verification Correctness.Runtime.Ruby
open Check.Read hiding Lang
open Leanto.Backend.Dyn Leanto.Backend.Ruby.Model

/-! ## Lists -/

theorem items_ofItems (r : List Val) : ∀ vs, items (ofItems vs (ofItems r)) = some (vs ++ r)
  | [] => by induction r with | nil => rfl | cons v r ih => show items (cons v (ofItems r)) = _; rw [cons, items]; simpa [ofItems] using ih
  | v :: vs => by show items (cons v (ofItems vs (ofItems r))) = _; rw [cons, items, items_ofItems r vs]; rfl
theorem ofItems_of : ∀ {l : Val} {vs}, items l = some vs → l = ofItems vs := by
  intro l vs h
  fun_induction items l generalizing vs with
  | case1 => cases h; rfl
  | case2 h' t ih => obtain ⟨us, h1, rfl⟩ := Option.map_eq_some_iff.1 h; rw [ih h1]; rfl
  | case3 => cases h
theorem ofItems_append (vs us : List Val) (r : Val) : ofItems (vs ++ us) r = ofItems vs (ofItems us r) := by simp [ofItems]

/- source: Leanto/Backend/Ruby/rt.rb
      # An array as a list.
      def list(xs)
        r = nil
        i = xs.length
        r = Cons.new(xs[i], r) while (i -= 1) >= 0
        r
      end
-/
/-- The loop, where `i` elements are left: the last of them goes on the front. -/
def rt_list_loop (xs : List Val) : Nat → Val → Option Val
  | 0, r => some r
  | i + 1, r => (xs[i]?).bind fun x => rt_list_loop xs i (cons x r)
def rt_list (xs : List Val) : Option Val := rt_list_loop xs xs.length .nil
theorem list_loop (xs : List Val) : ∀ i r, i ≤ xs.length → rt_list_loop xs i r = some (ofItems (xs.take i) r)
  | 0, r, _ => by simp [rt_list_loop, ofItems]
  | i + 1, r, h => by
    rw [rt_list_loop, List.getElem?_eq_getElem (by omega), Option.bind_some, list_loop xs i _ (by omega), List.take_succ_eq_append_getElem (by omega), ofItems_append]; rfl
theorem list (is) (xs : List Val) : fn is "Rt.list" [.tup xs] = rt_list xs := by rw [rt_list, list_loop xs _ _ (Nat.le_refl _), List.take_length]; rfl

/- source: Leanto/Backend/Ruby/rt.rb
      # A string's characters, as numbers.
      def chars(s) = list(s.codepoints)
-/
def rt_chars (s : String) : Option Val := rt_list (s.toList.map fun c => .int c.toNat)
theorem chars (is) (s : String) : fn is "Rt.chars" [.str s] = rt_chars s := by rw [rt_chars, ← list is]; rfl

/- source: Leanto/Backend/Ruby/rt.rb
      # A list as an array.
      def array(l)
        r = []
        until l.nil?
          r << l.head
          l = l.tail
        end
        r
      end
-/
def rt_array (r : List Val) : Val → Option (List Val)
  | .nil => some r
  | .data "Rt::Cons" [("head", h), ("tail", t)] => rt_array (r ++ [h]) t
  | _ => none
theorem array_loop : ∀ (vs r : List Val), rt_array r (ofItems vs) = some (r ++ vs)
  | [], r => by simp [ofItems, rt_array]
  | v :: vs, r => by show rt_array r (cons v (ofItems vs)) = _; rw [cons, rt_array, array_loop vs]; simp
theorem array {is} {l v : Val} (h : fn is "Rt.array" [l] = some v) : (rt_array [] l).map Val.tup = some v := by
  obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 (show (items l).map Val.tup = _ from h)
  rw [ofItems_of h1, array_loop]; rfl

/- source: Leanto/Backend/Ruby/rt.rb
      def str(l) = array(l).pack("U*")
-/
def rt_str (l : Val) : Option Val := (rt_array [] l).bind fun vs => (chars? vs).map fun ns => .str (String.ofList (ns.map Char.ofNat))
theorem str {is} {l v : Val} (h : fn is "Rt.str" [l] = some v) : rt_str l = some v := by
  obtain ⟨vs, h1, h⟩ := Option.bind_eq_some_iff.1 (show (items l).bind _ = _ from h)
  rw [rt_str, ofItems_of h1, array_loop]; exact h

/- source: Leanto/Backend/Ruby/rt.rb
      def reverse(l) = reverse_onto(l, nil)

      # `l` backwards, then `rest`.
      def reverse_onto(l, rest)
        until l.nil?
          rest = Cons.new(l.head, rest)
          l = l.tail
        end
        rest
      end
-/
def rt_reverse_onto (r : Val) : Val → Option Val
  | .nil => some r
  | .data "Rt::Cons" [("head", h), ("tail", t)] => rt_reverse_onto (cons h r) t
  | _ => none
theorem reverse_loop : ∀ (vs : List Val) (r : Val), rt_reverse_onto r (ofItems vs) = some (ofItems vs.reverse r)
  | [], r => rfl
  | v :: vs, r => by show rt_reverse_onto r (cons v (ofItems vs)) = _; rw [cons, rt_reverse_onto, reverse_loop vs, List.reverse_cons, ofItems_append]; rfl
theorem reverse {is} {l v : Val} (h : fn is "Rt.reverse" [l] = some v) : rt_reverse_onto .nil l = some v := by
  obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 (show (items l).map (fun vs => ofItems vs.reverse) = _ from h)
  rw [ofItems_of h1, reverse_loop]
theorem reverse_onto {is} {l r v : Val} (h : fn is "Rt.reverse_onto" [l, r] = some v) : rt_reverse_onto r l = some v := by
  obtain ⟨vs, h1, rfl⟩ := Option.map_eq_some_iff.1 (show (items l).map (fun vs => ofItems vs.reverse r) = _ from h)
  rw [ofItems_of h1, reverse_loop]

/-! ## Arrays -/

/- source: Leanto/Backend/Ruby/rt.rb
      def arr_set(xs, i, x)
        r = xs.dup
        r[i] = x
        r
      end
-/
/-- An index below zero counts from the end, and one past the end makes the array longer. -/
def rt_arr_set (xs : List Val) (i : Int) (x : Val) : Option (List Val) :=
  let j := if i < 0 then i + xs.length else i
  if 0 ≤ j then if j < xs.length then some (xs.set j.toNat x) else some (xs ++ List.replicate (j.toNat - xs.length) .nil ++ [x]) else none
theorem arr_set {is} {xs : List Val} {i : Int} {x v : Val} (h : fn is "Rt.arr_set" [.tup xs, .int i, x] = some v) : (rt_arr_set xs i x).map Val.tup = some v := by
  replace h : (if 0 ≤ i ∧ i.toNat < xs.length then some (Val.tup (xs.set i.toNat x)) else none) = some v := h
  split at h <;> cases h
  rename_i hi
  simp only [rt_arr_set, show ¬ i < 0 by omega, ite_false, show 0 ≤ i by omega, show i < xs.length by omega, ite_true, Option.map_some]

/- source: Leanto/Backend/Ruby/rt.rb
      # `xs` from `a` up to `b`, as far as it goes.
      def arr_slice(xs, a, b)
        b = xs.length if b > xs.length
        a >= b ? [] : xs[a, b - a]
      end
-/
def rt_arr_slice (xs : List Val) (a b : Int) : List Val :=
  let b := if b > xs.length then (xs.length : Int) else b
  if a ≥ b then [] else (xs.drop a.toNat).take (b - a).toNat
theorem arr_slice {is} {xs : List Val} {a b : Int} {v : Val} (h : fn is "Rt.arr_slice" [.tup xs, .int a, .int b] = some v) : some (.tup (rt_arr_slice xs a b)) = some v := by
  replace h : (if 0 ≤ a ∧ 0 ≤ b then some (Val.tup ((xs.drop a.toNat).take (b.toNat - a.toNat))) else none) = some v := h
  split at h <;> cases h
  rename_i hi
  congr 2
  unfold rt_arr_slice; dsimp only
  split <;> split
  · rw [List.drop_eq_nil_of_le (by omega)]; simp
  · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
  · rw [show b.toNat - a.toNat = 0 by omega]; simp
  · congr 1; omega

/-! ## Numbers -/

/- source: Leanto/Backend/Ruby/rt.rb
      def int_to_nat(a) = a.negative? ? 0 : a
-/
theorem int_to_nat (is) (a : Int) : fn is "Rt.int_to_nat" [.int a] = some (.int (if a < 0 then 0 else a)) := rfl

/-! ## Checks

`none`: `refuse`, which raises. -/

/- source: Leanto/Backend/Ruby/rt.rb
      def nat(x, place) = x.is_a?(::Integer) && x >= 0 ? x : refuse(x, "an Integer, not negative", place)
      def int(x, place) = x.is_a?(::Integer) ? x : refuse(x, "an Integer", place)
      def bool(x, place) = x == true || x == false ? x : refuse(x, "true or false", place)
      def is(x, type, place) = x.is_a?(type) ? x : refuse(x, type, place)
      def optional(x, type, place) = x.nil? || x.is_a?(type) ? x : refuse(x, "#{type} or nil", place)
      def one_of(x, names, place) = names.include?(x) ? x : refuse(x, "one of #{names.map(&:inspect).join(", ")}", place)
-/
def orRefuse (b : Bool) (x : Val) : Option Val := if b then some x else none
/-- `x >= 0`, which only a number is asked. -/
def atLeast0 : Val → Bool | .int i => decide (i ≥ 0) | _ => false
def rt_nat (x : Val) : Option Val := orRefuse (isKind x "::Integer" && atLeast0 x) x
theorem nat (is) (x : Val) (p) : fn is "Rt.nat" [x, .str p] = rt_nat x := by cases x <;> rfl
def rt_int (x : Val) : Option Val := orRefuse (isKind x "::Integer") x
theorem int (is) (x : Val) (p) : fn is "Rt.int" [x, .str p] = rt_int x := by cases x <;> rfl
def rt_bool : Val → Option Val | .bool b => orRefuse (b == true || b == false) (.bool b) | x => orRefuse false x
theorem bool (is) (x : Val) (p) : fn is "Rt.bool" [x, .str p] = rt_bool x := by cases x <;> first | rfl | (rename_i b; cases b <;> rfl)
def rt_is (is : Val → String → Bool) (x : Val) (c : String) : Option Val := orRefuse (is x c) x
theorem is_ (is) (x : Val) (c p) : fn is "Rt.is" [x, clsVal c, .str p] = rt_is is x c := rfl
def rt_optional (is : Val → String → Bool) (x : Val) (c : String) : Option Val := orRefuse (isNil x || is x c) x
theorem optional (is) (x : Val) (c p) : fn is "Rt.optional" [x, clsVal c, .str p] = rt_optional is x c := rfl
def rt_one_of (x : Val) (ns : List String) : Option Val := orRefuse (match x with | .sym s => ns.any (· == s) | _ => false) x
theorem one_of (is) (x : Val) {vs ns} (h : syms? vs = some ns) (p) : fn is "Rt.one_of" [x, .tup vs, .str p] = rt_one_of x ns := by
  show (syms? vs).bind _ = _
  rw [h, Option.bind_some]; unfold rt_one_of
  cases x <;> first | rfl | skip
  rename_i s
  show pass (ns.contains s) _ = orRefuse (ns.any (· == s)) _
  rw [List.contains_eq_any_beq]
  have : (ns.any fun x => s == x) = ns.any (· == s) := by congr 1; funext x; exact Bool.beq_comm
  rw [this]; rfl

/- source: Leanto/Backend/Ruby/rt.rb
      def unsigned(x, bits, place)
        x.is_a?(::Integer) && x >= 0 && x.bit_length <= bits ? x : refuse(x, "an Integer of #{bits} bits, not negative", place)
      end
-/
-- model: `n.bit_length` for `n` ≥ 0 (Ruby reference, `Integer#bit_length`): the least `k` for which `n < 2 ** k`.
def HostRbBitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1
theorem bits_le (n k : Nat) : HostRbBitLength n ≤ k ↔ n < 2 ^ k := by
  unfold HostRbBitLength; split
  · rename_i h; subst h; simp [Nat.pow_pos]
  · rename_i h; rw [Nat.add_one_le_iff, Nat.log2_lt h]
def rt_unsigned (x : Val) (bits : Nat) : Option Val := orRefuse (match x with | .int i => decide (i ≥ 0) && decide (HostRbBitLength i.toNat ≤ bits) | _ => false) x
theorem unsigned (is) (x : Val) (w : Nat) (p) : fn is "Rt.unsigned" [x, .int w, .str p] = rt_unsigned x w := by
  cases x <;> first | rfl | skip
  rename_i i
  show pass (decide (0 ≤ i ∧ 0 ≤ (w : Int) ∧ i.toNat < 2 ^ w)) _ = _
  unfold rt_unsigned
  congr 1
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, bits_le, ge_iff_le]
  constructor
  · rintro ⟨a, _, b⟩; exact ⟨a, b⟩
  · rintro ⟨a, b⟩; exact ⟨a, by omega, b⟩

/- source: Leanto/Backend/Ruby/rt.rb
      def char(x, place)
        x.is_a?(::Integer) && x >= 0 && char_of_nat(x) == x ? x : refuse(x, "a character's number", place)
      end
-/
def rt_char (x : Val) : Option Val := orRefuse (match x with | .int i => decide (i ≥ 0) && decide (rb_char_of_nat i.toNat = i.toNat) | _ => false) x
theorem char (is) (x : Val) (p) : fn is "Rt.char" [x, .str p] = rt_char x := by
  cases x <;> first | rfl | skip
  rename_i i
  show pass (decide (0 ≤ i ∧ i.toNat.isValidChar)) _ = _
  unfold rt_char
  congr 1
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, ge_iff_le]
  refine and_congr_right fun _ => ?_
  rw [rb_char_of_nat, HostRbChr, HostRbNulChar, Nat.isValidChar]
  split <;> omega

/- source: Leanto/Backend/Ruby/rt.rb
      def string(x, place)
        return x if x.is_a?(::String) && (x.encoding == ::Encoding::UTF_8 || x.encoding == ::Encoding::US_ASCII) && x.valid_encoding?

        refuse(x, "a String of UTF-8", place)
      end
-/
def rt_string (x : Val) : Option Val := orRefuse (isKind x "::String") x
theorem string (is) (x : Val) (p) : fn is "Rt.string" [x, .str p] = rt_string x := by cases x <;> rfl

/-- What the model has of a method that is given the block `f`. -/
def given (g : String) (f : Val → Option Val) (x : Val) : Option Val := (parts g x).bind fun us => (us.mapM f).bind (rbDy.whole g x)
/-- `xs.each { … }`: the block is called on each, and what it gives is dropped. -/
def each (f : Val → Option Val) : List Val → Option Unit | [] => some () | x :: xs => (f x).bind fun _ => each f xs
theorem each_ok {f : Val → Option Val} : ∀ {xs}, each f xs = (xs.mapM f).map fun _ => ()
  | [] => rfl
  | x :: xs => by
    rw [each, List.mapM_cons]
    cases f x with
    | none => rfl
    | some y => show each f xs = _; rw [each_ok (xs := xs)]; cases xs.mapM f <;> rfl
theorem given_some {g f x v} (h : given g f x = some v) : ∃ us, parts g x = some us ∧ each f us = some () ∧ v = x := by
  obtain ⟨us, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rs, h2, h⟩ := Option.bind_eq_some_iff.1 h
  cases h; exact ⟨us, h1, by rw [each_ok, h2]; rfl, rfl⟩

/- source: Leanto/Backend/Ruby/rt.rb
      # An Array of two, which the block is given.
      def pair(x, place)
        refuse(x, "an Array of 2", place) unless x.is_a?(::Array) && x.length == 2
        yield x
        x
      end
-/
def rt_pair (f : Val → Option Val) : Val → Option Val | .tup xs => if xs.length = 2 then (f (.tup xs)).map fun _ => .tup xs else none | _ => none
theorem pair {f x v} (h : given "Rt.pair" f x = some v) : rt_pair f x = some v := by
  obtain ⟨us, h1, h2, rfl⟩ := given_some h
  cases v <;> first | (cases h1; done) | skip
  rename_i xs
  replace h1 : (if xs.length = 2 then some [Val.tup xs] else none) = some us := h1
  split at h1 <;> cases h1
  rename_i hl
  rw [rt_pair, ite_eq_left hl]
  rw [each] at h2
  cases h : f (.tup xs) with
  | none => rw [h] at h2; cases h2
  | some y => rfl

/- source: Leanto/Backend/Ruby/rt.rb
      def array_of(x, place, &)
        is(x, ::Array, place).each(&)
        x
      end
-/
def rt_array_of (f : Val → Option Val) : Val → Option Val | .tup xs => (each f xs).map fun _ => .tup xs | _ => none
theorem array_of {f x v} (h : given "Rt.array_of" f x = some v) : rt_array_of f x = some v := by
  obtain ⟨us, h1, h2, rfl⟩ := given_some h
  cases v <;> cases h1
  rw [rt_array_of, h2]; rfl

/- source: Leanto/Backend/Ruby/rt.rb
      def all(x, type, place)
        return x if x.is_a?(::Array) && x.all?(type)

        array_of(x, place) { |v| is(v, type, place) }
      end
-/
def rt_all (is : Val → String → Bool) (x : Val) (c : String) : Option Val :=
  if (match x with | .tup vs => vs.all (is · c) | _ => false) then some x else rt_array_of (fun v => rt_is is v c) x
theorem all (is) {x c p v} (h : fn is "Rt.all" [x, clsVal c, .str p] = some v) : rt_all is x c = some v := by
  cases x <;> first | (cases h; done) | skip
  rename_i vs
  replace h : (if vs.all (is · c) then some (Val.tup vs) else none) = some v := h
  by_cases e : vs.all (is · c) = true
  · rw [rt_all, ite_eq_left (show (match Val.tup vs with | .tup vs => vs.all (is · c) | _ => false) = true from e)]; rwa [ite_eq_left e] at h
  · rw [ite_eq_right e] at h; cases h

/- source: Leanto/Backend/Ruby/rt.rb
      def nats(x, place)
        return x if x.is_a?(::Array) && x.all?(::Integer) && (x.empty? || x.min >= 0)

        array_of(x, place) { |v| nat(v, place) }
      end
-/
/-- `x.min >= 0`: each of them is. -/
def rt_nats (x : Val) : Option Val := if (match x with | .tup vs => vs.all (isKind · "::Integer") && (vs.isEmpty || vs.all atLeast0) | _ => false) then some x else rt_array_of rt_nat x
theorem nats (is) {x p v} (h : fn is "Rt.nats" [x, .str p] = some v) : rt_nats x = some v := by
  cases x <;> first | (cases h; done) | skip
  rename_i vs
  replace h : (if vs.all isNat then some (Val.tup vs) else none) = some v := h
  by_cases e : vs.all isNat = true
  · rw [ite_eq_left e] at h; cases h
    rw [rt_nats, ite_eq_left]
    have h1 : ∀ v ∈ vs, isKind v "::Integer" = true ∧ atLeast0 v = true := fun v hv => by
      have := List.all_eq_true.1 e v hv
      cases v <;> first | (cases this; done) | exact ⟨rfl, this⟩
    show (vs.all _ && (vs.isEmpty || vs.all atLeast0)) = true
    rw [List.all_eq_true.2 fun v hv => (h1 v hv).1, List.all_eq_true.2 fun v hv => (h1 v hv).2]; simp
  · rw [ite_eq_right e] at h; cases h

/- source: Leanto/Backend/Ruby/rt.rb
      def list_of(x, place)
        l = x
        until l.nil?
          is(l, Cons, place)
          yield l.head
          l = l.tail
        end
        x
      end
-/
def rt_list_loop_of (f : Val → Option Val) : Val → Option Unit
  | .nil => some ()
  | .data "Rt::Cons" [("head", h), ("tail", t)] => (f h).bind fun _ => rt_list_loop_of f t
  | _ => none
def rt_list_of (f : Val → Option Val) (x : Val) : Option Val := (rt_list_loop_of f x).map fun _ => x
theorem list_of {f x v} (h : given "Rt.list_of" f x = some v) : rt_list_of f x = some v := by
  obtain ⟨us, h1, h2, rfl⟩ := given_some h
  replace h1 : items v = some us := h1
  suffices rt_list_loop_of f v = some () by rw [rt_list_of, this]; rfl
  rw [ofItems_of h1]; clear h h1
  induction us with
  | nil => rfl
  | cons u us ih =>
    show rt_list_loop_of f (cons u (ofItems us)) = _
    rw [cons, rt_list_loop_of]
    rw [each] at h2
    cases h : f u with
    | none => rw [h] at h2; cases h2
    | some y => rw [h] at h2; exact ih h2
end Leanto.Backend.Ruby.Model.Runtime
