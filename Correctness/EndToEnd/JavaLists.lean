import Correctness.EndToEnd.JavaModels

/-!
# Java links: lists and arrays without a closure, and `Nat`'s bitwise operations

Each `JL…` below is one primitive's link (link 4), the arm of `JavaLink`
(Correctness/EndToEnd/JavaPrims.lean) for it: whenever `evalPrim` returns `v`,
what the generated Java calls returns `v`.

* `array_size`: `BigInteger.valueOf(xs.size())`, as `list_length`;
* `list_head`, `list_last`: `Rt.head`, `Rt.last`;
* `list_take`, `list_dropn`, `list_erase_idx`, `array_set`: `Rt.take`, `Rt.drop`,
  `Rt.eraseIdx`, `Rt.set`; `list_range`: `Rt.range`; `list_zip`: `Rt.zip`;
* `nat_land`, `nat_lor`, `nat_xor`: `a.and(b)`, `a.or(b)`, `a.xor(b)`;
* `string_singleton`: `Character.toString(c)`; `string_intercalate`: `String.join(sep, xs)`.

A link that reads a size or an index as an `int` assumes the lists have at most
`Integer.MAX_VALUE` elements (`JHostLen`).
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval

/-! ## Models -/

-- model: `new ArrayList<>(xs)` is a list of the elements of `xs` in their order (javadoc of
-- `ArrayList(Collection)`).
def jArrayListCopy (xs : List Val) : List Val := xs

-- model: `List.getLast()` is the last element of a nonempty list (javadoc of `SequencedCollection`).
def jGetLast (xs : List Val) : Option Val := xs.getLast?

-- model: `ArrayList.remove(int index)` removes the element at `index`, for
-- `0 <= index < size()`, and shifts the later ones left (javadoc).
def jRemove (xs : List Val) (i : Int) : List Val := xs.eraseIdx i.toNat

-- model: `List.set(int index, E e)` replaces the element at `index`, for
-- `0 <= index < size()` (javadoc).
def jListSet (xs : List Val) (i : Int) (v : Val) : List Val := xs.set i.toNat v

-- model: for nonnegative operands (a `Nat`'s `BigInteger`), `and`, `or`, `xor` are the
-- bitwise operations on the binary expansions (BigInteger javadoc: two's-complement, whose
-- expansion of a nonnegative number is its binary one).
def bigAnd (a b : Int) : Int := ((a.toNat &&& b.toNat : Nat) : Int)
def bigOr (a b : Int) : Int := ((a.toNat ||| b.toNat : Nat) : Int)
def bigXor (a b : Int) : Int := ((a.toNat ^^^ b.toNat : Nat) : Int)

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> Optional<A> head(List<A> xs) {
    return xs.isEmpty() ? Optional.empty() : Optional.of(xs.getFirst());
  }
-/
def jHead (xs : List Val) : Option Val :=
  if jIsEmpty xs then jOptEmpty else match jGetFirst xs with | some x => jOptOf x | none => jOptEmpty

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> Optional<A> last(List<A> xs) {
    return xs.isEmpty() ? Optional.empty() : Optional.of(xs.getLast());
  }
-/
def jLast (xs : List Val) : Option Val :=
  if jIsEmpty xs then jOptEmpty else match jGetLast xs with | some x => jOptOf x | none => jOptEmpty

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> take(BigInteger n, List<A> xs) {
    return n.compareTo(BigInteger.valueOf(xs.size())) >= 0 ? xs : xs.subList(0, n.intValue());
  }
-/
def jTake (n : Int) (xs : List Val) : List Val :=
  if jLe 0 (bigCompareTo n (bigValueOf (jSize xs))) then xs else jSubList xs 0 (jIntValue n)

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> drop(BigInteger n, List<A> xs) {
    return n.compareTo(BigInteger.valueOf(xs.size())) >= 0 ? List.of() : xs.subList(n.intValue(), xs.size());
  }
-/
def jDrop (n : Int) (xs : List Val) : List Val :=
  if jLe 0 (bigCompareTo n (bigValueOf (jSize xs))) then jListOf else jSubList xs (jIntValue n) (jSize xs)

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> eraseIdx(List<A> xs, BigInteger i) {
    if (i.compareTo(BigInteger.valueOf(xs.size())) >= 0) return xs;
    List<A> out = new ArrayList<>(xs);
    out.remove(i.intValue());
    return frozen(out);
  }
-/
def jEraseIdx (xs : List Val) (i : Int) : List Val :=
  if jLe 0 (bigCompareTo i (bigValueOf (jSize xs))) then xs
  else frozen (jRemove (jArrayListCopy xs) (jIntValue i))

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> set(List<A> xs, BigInteger i, A v) {
    if (i.compareTo(BigInteger.valueOf(xs.size())) >= 0) return xs;
    List<A> out = new ArrayList<>(xs);
    out.set(i.intValue(), v);
    return frozen(out);
  }
-/
def jSet (xs : List Val) (i : Int) (v : Val) : List Val :=
  if jLe 0 (bigCompareTo i (bigValueOf (jSize xs))) then xs
  else frozen (jListSet (jArrayListCopy xs) (jIntValue i) v)

/- source: runtime/java/leanto/rt/Rt.java
  public static List<BigInteger> range(BigInteger n) {
    int k = smallCount(n);
    List<BigInteger> out = new ArrayList<>(k);
    for (int i = 0; i < k; i++) out.add(BigInteger.valueOf(i));
    return frozen(out);
  }
-/
/-- The loop of `Rt.range`, from `i` below `k`. -/
def jRangeLoop (k : Int) : Int → List Int → List Int
  | i, out => if i < k then jRangeLoop k (i + 1) (jArrayListAdd out (bigValueOf i)) else out
termination_by i => (k - i).toNat

/-- `Rt.range`: `none` where `smallCount` throws (`OutOfMemoryError`). -/
def jRange (n : Int) : Option (List Int) :=
  (jSmallCount n).map fun k => frozen (jRangeLoop k 0 jListOf)

/- source: runtime/java/leanto/rt/Rt.java
  public static <A, B> List<Pair<A, B>> zip(List<A> xs, List<B> ys) {
    return zipWith(xs, ys, Pair::new);
  }
-/
/- source: runtime/java/leanto/rt/Rt.java
  public static <A, B, C> List<C> zipWith(List<A> xs, List<B> ys, BiFunction<A, B, C> f) {
    int n = Math.min(xs.size(), ys.size());
    List<C> out = new ArrayList<>(n);
    for (int i = 0; i < n; i++) out.add(f.apply(xs.get(i), ys.get(i)));
    return frozen(out);
  }
-/
/-- The loop of `Rt.zipWith` with a host function `f` (`Pair::new` for `zip`); the `none`
arm is never reached, since `i < n` and `n` is the shorter size. -/
def jZipLoop (f : Val → Val → Val) (xs ys : List Val) (n : Int) : Int → List Val → List Val
  | i, out =>
    if i < n then
      match jGet? xs i.toNat, jGet? ys i.toNat with
      | some a, some b => jZipLoop f xs ys n (i + 1) (jArrayListAdd out (f a b))
      | _, _ => out
    else out
termination_by i => (n - i).toNat

-- model: `Math.min(int, int)` is the smaller argument (javadoc).
def jMathMin (a b : Int) : Int := min a b

/-- `Rt.zip`. -/
def jZip (xs ys : List Val) : List Val :=
  frozen (jZipLoop jPair xs ys (jMathMin (jSize xs) (jSize ys)) 0 jListOf)

-- model: `String.join(delimiter, elements)` is the elements in order with `delimiter` between
-- each two (javadoc of `String.join(CharSequence, Iterable)`).
def jJoin (sep : String) (xs : List String) : String := String.intercalate sep xs

/-! ## Statements -/

def JLStringSingleton : Prop := ∀ (c : Char) v, Ran .string_singleton [.char c] v → v = .str (jCharToString c)
def JLStringIntercalate : Prop := ∀ (sep : String) (xs : List String) v,
  Ran .string_intercalate [.str sep, .list (xs.map .str)] v → v = .str (jJoin sep xs)

def JLArraySize : Prop := ∀ (a : Val) (xs : List Val) v, (a = .array xs.toArray ∨ a = .list xs) →
  JHostLen xs.length → Ran .array_size [a] v → ∃ n : Nat, v = .nat n ∧ (n : Int) = bigValueOf (jSize xs)
def JLListHead : Prop := ∀ (xs : List Val) v, Ran .list_head [.list xs] v → v = .opt (jHead xs)
def JLListLast : Prop := ∀ (xs : List Val) v, Ran .list_last [.list xs] v → v = .opt (jLast xs)
def JLListTake : Prop := ∀ (n : Nat) (xs : List Val) v, JHostLen xs.length →
  Ran .list_take [.nat n, .list xs] v → v = .list (jTake n xs)
def JLListDropn : Prop := ∀ (n : Nat) (xs : List Val) v, JHostLen xs.length →
  Ran .list_dropn [.nat n, .list xs] v → v = .list (jDrop n xs)
def JLListEraseIdx : Prop := ∀ (xs : List Val) (i : Nat) v, JHostLen xs.length →
  Ran .list_erase_idx [.list xs, .nat i] v → v = .list (jEraseIdx xs i)
def JLArraySet : Prop := ∀ (a : Val) (xs : List Val) (i : Nat) x v, (a = .array xs.toArray ∨ a = .list xs) →
  JHostLen xs.length → Ran .array_set [a, .nat i, x] v → v = .array (jSet xs i x).toArray
def JLListRange : Prop := ∀ (n : Nat) v, Ran .list_range [.nat n] v → ∀ r, jRange n = some r →
  ∃ ns : List Nat, v = .list (ns.map .nat) ∧ ns.map (fun k : Nat => (k : Int)) = r
def JLListZip : Prop := ∀ (xs ys : List Val) v, JHostLen xs.length → JHostLen ys.length →
  Ran .list_zip [.list xs, .list ys] v → v = .list (jZip xs ys)

/-! ## Proofs -/

section
variable {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v : Val}

theorem jlink_array_size : JLArraySize := by
  rintro a xs v ha - ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rcases ha with rfl | rfl
  all_goals
    unfold evalPrimArms at h; dsimp only [arrayOf] at h
    simp only [pure_bind] at h
    exact ⟨_, (runM_pure_ok' h).1, by simp [bigValueOf, jSize]⟩

theorem jlink_list_head : JLListHead := by
  rintro xs v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1]
  cases xs <;> rfl

theorem jlink_list_last : JLListLast := by
  rintro xs v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1]
  unfold jLast jGetLast jIsEmpty jOptEmpty jOptOf
  cases hl : xs.getLast? with
  | none => simp_all
  | some x =>
    have : xs ≠ [] := by intro e; simp [e] at hl
    simp [this]

theorem jlink_list_take : JLListTake := by
  rintro n xs v hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf, natOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1]
  unfold JHostLen at hx
  simp only [seqVal, Bool.false_eq_true, ↓reduceIte, jTake, compare_ge, bigValueOf, jSize]
  congr 1
  by_cases hn : xs.length ≤ n
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega)), List.take_of_length_le hn]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)), jIntValue_small (by omega) (by omega)]
    simp [jSubList]

theorem jlink_list_dropn : JLListDropn := by
  rintro n xs v hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf, natOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1]
  unfold JHostLen at hx
  simp only [seqVal, Bool.false_eq_true, ↓reduceIte, jDrop, compare_ge, bigValueOf, jSize]
  congr 1
  by_cases hn : xs.length ≤ n
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega)), List.drop_of_length_le hn]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)), jIntValue_small (by omega) (by omega)]
    simp only [jSubList, Int.toNat_natCast]
    rw [List.take_of_length_le]
    simp

theorem jlink_list_erase_idx : JLListEraseIdx := by
  rintro xs i v hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf, natOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1]
  unfold JHostLen at hx
  simp only [seqVal, Bool.false_eq_true, ↓reduceIte, jEraseIdx, compare_ge, bigValueOf, jSize]
  congr 1
  by_cases hn : xs.length ≤ i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega)), List.eraseIdx_of_length_le hn]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)), jIntValue_small (by omega) (by omega)]
    simp [frozen, jRemove, jArrayListCopy]

theorem jlink_array_set : JLArraySet := by
  rintro a xs i x v ha hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have hv : v = .array (if i < xs.toArray.size then xs.toArray.set! i x else xs.toArray) := by
    rcases ha with rfl | rfl
    all_goals
      unfold evalPrimArms at h; dsimp only [arrayOf, natOf] at h
      simp only [pure_bind] at h
      exact (runM_pure_ok' h).1
  rw [hv]
  unfold JHostLen at hx
  by_cases hn : xs.length ≤ i
  · have c1 : ¬ i < xs.length := by omega
    have c2 : ((xs.length : Int) ≤ i) := by omega
    simp [jSet, compare_ge, bigValueOf, jSize, c1, c2]
  · have c1 : i < xs.length := by omega
    have c2 : ¬ ((xs.length : Int) ≤ i) := by omega
    simp [jSet, compare_ge, bigValueOf, jSize, c1, c2, jIntValue_small (k := (i : Int)) (by omega) (by omega),
      frozen, jListSet, jArrayListCopy]

theorem jRangeLoop_eq (k : Nat) : ∀ (n i : Nat) (out : List Int), k - i = n →
    jRangeLoop k i out = out ++ (List.range' i (k - i)).map (fun j : Nat => (j : Int))
  | 0, i, out, hn => by
    rw [jRangeLoop, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show k - i = 0 by omega]; simp
  | n + 1, i, out, hn => by
    rw [jRangeLoop, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have := jRangeLoop_eq k n (i + 1) (jArrayListAdd out (bigValueOf i)) (by omega)
    rw [show ((i : Int) + 1) = ((i + 1 : Nat) : Int) by omega, this, show k - i = (k - (i + 1)) + 1 by omega,
      List.range'_succ]
    simp [jArrayListAdd, bigValueOf]

theorem jlink_list_range : JLListRange := by
  rintro n v ⟨ap, p, s, s', h⟩ r hr
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1]
  unfold jRange at hr
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨rfl, -⟩ := jSmallCount_some hk
  refine ⟨List.range n, rfl, ?_⟩
  have := jRangeLoop_eq n n 0 jListOf (by omega)
  simp only [Int.natCast_zero] at this
  rw [frozen, this]
  simp [jListOf, List.range_eq_range']

theorem jZipLoop_eq (f : Val → Val → Val) (xs ys : List Val) (m : Nat) (hm : m ≤ xs.length)
    (hm' : m ≤ ys.length) : ∀ (n i : Nat) (out : List Val), m - i = n →
    jZipLoop f xs ys m i out =
      out ++ (((xs.drop i).zip (ys.drop i)).take (m - i)).map fun (a, b) => f a b
  | 0, i, out, hn => by
    rw [jZipLoop, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show m - i = 0 by omega]; simp
  | n + 1, i, out, hn => by
    rw [jZipLoop, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hx : i < xs.length := by omega
    have hy : i < ys.length := by omega
    simp only [jGet?, Int.toNat_natCast, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy]
    have := jZipLoop_eq f xs ys m hm hm' n (i + 1) (jArrayListAdd out (f xs[i] ys[i])) (by omega)
    rw [show ((i : Int) + 1) = ((i + 1 : Nat) : Int) by omega, this, List.drop_eq_getElem_cons hx,
      List.drop_eq_getElem_cons hy, show m - i = (m - (i + 1)) + 1 by omega]
    simp only [jArrayListAdd, List.zip_cons_cons, List.take_succ_cons, List.map_cons, List.append_assoc,
      List.singleton_append]

theorem jlink_list_zip : JLListZip := by
  rintro xs ys v hx hy ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1]
  unfold jZip frozen jMathMin jSize
  have := jZipLoop_eq jPair xs ys _ (Nat.min_le_left _ _) (Nat.min_le_right _ _) _ 0 jListOf rfl
  simp only [Int.natCast_zero] at this
  rw [show min (xs.length : Int) ys.length = ((min xs.length ys.length : Nat) : Int) by omega, this]
  simp only [jListOf, List.nil_append, List.drop_zero, Nat.sub_zero]
  rw [List.take_of_length_le (by simp)]
  rfl

theorem jlink_nat_land : JNatBin .nat_land bigAnd := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, by simp only [bigAnd, Int.toNat_natCast]; rfl⟩

theorem jlink_nat_lor : JNatBin .nat_lor bigOr := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, by simp only [bigOr, Int.toNat_natCast]; rfl⟩

theorem jlink_nat_xor : JNatBin .nat_xor bigXor := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, by simp only [bigXor, Int.toNat_natCast]; rfl⟩

end

theorem jlink_string_singleton : JLStringSingleton := by
  rintro c v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [charOf] at h
  simp only [pure_bind] at h
  exact (runM_pure_ok' h).1

theorem mapM_strOf (xs : List String) : (xs.map Val.str).mapM strOf = (pure xs : EvalM (List String)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.mapM_cons, ih]; rfl

theorem jlink_string_intercalate : JLStringIntercalate := by
  rintro sep xs v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [listOf, strOf] at h
  simp only [pure_bind, mapM_strOf] at h
  exact (runM_pure_ok' h).1

end Correctness.EndToEnd
