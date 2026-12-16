import Correctness.Runtime.Java
import Correctness.Target.TS.IRInv
import Correctness.EndToEnd.RustUInt
import Leanto.EndToEnd.JavaPrims

/-!
# Java link 4: the host and runtime models, and the shapes of the links

The models of the JDK methods and `Rt` functions the generated Java calls,
each `-- model:` with its javadoc or JLS citation or quoted from Rt.java, and
the statement shapes (`Ran`, `JNatBin`, ...) that `JavaLink`
(Correctness/EndToEnd/JavaPrims.lean) and its per-family files use.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open Correctness.EndToEnd.UInt (wOk)
open Correctness.Runtime.HostJava (jlong)
open Lean (Name)

/-! ## The host and runtime models -/

-- model: `BigInteger.add`, `subtract`, `multiply` return `this + val`, `this - val`,
-- `this * val` exactly (BigInteger javadoc; J5 of Correctness/Runtime/HostJava.lean).
def bigAdd (a b : Int) : Int := a + b
def bigSub (a b : Int) : Int := a - b
def bigMul (a b : Int) : Int := a * b

-- model: `BigInteger.equals(x)` is true iff `x` is a BigInteger numerically equal to
-- this one (BigInteger javadoc, `equals`).
def bigEquals (a b : Int) : Bool := decide (a = b)

-- model: `BigInteger.compareTo(val)` returns -1, 0 or 1 as this BigInteger is
-- numerically less than, equal to, or greater than `val` (BigInteger javadoc).
def bigCompareTo (a b : Int) : Int := if a < b then -1 else if a = b then 0 else 1

-- model: `<`, `<=`, `>=`, `>` on `int` are the numerical comparisons (JLS §15.20.1).
def jLt (a b : Int) : Bool := decide (a < b)
def jLe (a b : Int) : Bool := decide (a ≤ b)
def jGe (a b : Int) : Bool := decide (a ≥ b)
def jGt (a b : Int) : Bool := decide (a > b)

-- model: `BigInteger.max(val)` is the larger of the two, `abs()` the absolute value
-- (BigInteger javadoc).
def bigMax (a b : Int) : Int := max a b
def bigMin (a b : Int) : Int := min a b
-- model: `BigInteger.negate()` is `-this` (BigInteger javadoc).
def bigNeg (a : Int) : Int := -a
-- model: `Optional.orElse(other)` is the value if present, otherwise `other`
-- (javadoc of `java.util.Optional`).
def jOrElse (o : Option Val) (d : Val) : Val := o.getD d
def bigAbs (a : Int) : Int := if a < 0 then -a else a

-- model: `!`, `&&`, `||` on `boolean` are negation, conditional-and and
-- conditional-or (JLS §15.15.6, §15.23, §15.24).
def jNot (a : Bool) : Bool := !a
def jAnd (a b : Bool) : Bool := a && b
def jOr (a b : Bool) : Bool := a || b

-- model: `+` on two `String`s is their concatenation (JLS §15.18.1); a Java string
-- is its characters, Lean's `String` (the generated code reads and writes strings
-- by code point: docs/end-to-end.md, Java).
def jConcat (a b : String) : String := a ++ b

-- model: `List.of()` is the immutable list of zero elements (javadoc of `List.of`).
def jListOf {α : Type} : List α := []

-- model: `new ArrayList<>(n)` is an empty list (n is a capacity), `add(x)` appends `x`,
-- `addAll(xs)` appends the elements of `xs` in their order (javadoc of ArrayList,
-- `add`, `addAll`).
def jArrayListAdd {α : Type} (out : List α) (x : α) : List α := out ++ [x]
def jArrayListAddAll {α : Type} (out xs : List α) : List α := out ++ xs

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> cons(A x, List<A> xs) {
    List<A> out = new ArrayList<>(xs.size() + 1);
    out.add(x);
    out.addAll(xs);
    return frozen(out);
  }
-/
/- source: runtime/java/leanto/rt/Rt.java
  static <A> List<A> frozen(List<A> out) {
    return new Frozen<>(out);
  }
-/
/- source: runtime/java/leanto/rt/Rt.java
    @Override
    public A get(int i) {
      return xs.get(i);
    }

    @Override
    public int size() {
      return xs.size();
    }
-/
/-- `Frozen` is a view: its elements (`get`) and length (`size`) are its list's. -/
def frozen {α : Type} (out : List α) : List α := out

/-- `Rt.cons`, line by line. -/
def jCons {α : Type} (x : α) (xs : List α) : List α :=
  let out : List α := []
  let out := jArrayListAdd out x
  let out := jArrayListAddAll out xs
  frozen out

/- source: runtime/java/leanto/rt/Pair.java
public record Pair<A, B>(A fst, B snd) {}
-/
/- source: runtime/java/leanto/rt/Result.java
  record Ok<E, A>(A value) implements Result<E, A> {}
-/
/- source: runtime/java/leanto/rt/Result.java
  record Err<E, A>(E error) implements Result<E, A> {}
-/
-- model: a record's canonical constructor stores its arguments in its components and
-- each accessor returns its component (JLS §8.10.3, §8.10.4). The runtime's records
-- `Pair`, `Result.Ok`, `Result.Err` are the IR's pair and `Except` values.
def jPair (a b : Val) : Val := .prod a b
def jPairFst : Val → Option Val
  | .prod a _ => some a
  | _ => none
def jPairSnd : Val → Option Val
  | .prod _ b => some b
  | _ => none
def jOk (a : Val) : Val := .exc (.ok a)
def jErr (e : Val) : Val := .exc (.error e)

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> append(List<A> xs, List<A> ys) {
    if (xs.isEmpty()) return ys;
    if (ys.isEmpty()) return xs;
    List<A> out = new ArrayList<>(xs.size() + ys.size());
    out.addAll(xs);
    out.addAll(ys);
    return frozen(out);
  }
-/
-- model: `List.isEmpty()` is true iff the list has no elements (javadoc of `List`).
def jIsEmpty {α : Type} (xs : List α) : Bool := xs.isEmpty

/-- `Rt.append`, line by line. -/
def jAppend {α : Type} (xs ys : List α) : List α :=
  if jIsEmpty xs then ys
  else if jIsEmpty ys then xs
  else
    let out : List α := []
    let out := jArrayListAddAll out xs
    let out := jArrayListAddAll out ys
    frozen out

-- model: `f.apply(a, …)` on a function value the generated code holds (a lambda it
-- wrote, or a method reference) runs the function on those arguments: the Java
-- semantics' application of the closure (Correctness/Target/Java/Sem.lean, JLS
-- §15.27.4), which is the `apply` the IR evaluator passes to `evalPrim`.
def jApply (ap : Val → List Val → EvalM Val) (f : Val) (args : List Val) : EvalM Val := ap f args

/- source: runtime/java/leanto/rt/Rt.java
  public static <A, B> B foldl(List<A> xs, B init, BiFunction<B, A, B> f) {
    B acc = init;
    for (A x : xs) acc = f.apply(acc, x);
    return acc;
  }
-/
/-- `Rt.foldl`: the loop, from the accumulator so far (the enhanced `for` visits the
list in order, JLS §14.14.2). -/
def jFoldl (ap : Val → List Val → EvalM Val) (f : Val) : Val → List Val → EvalM Val
  | acc, [] => pure acc
  | acc, x :: xs => do
    let acc ← jApply ap f [acc, x]
    jFoldl ap f acc xs

/- source: runtime/java/leanto/rt/Rt.java
  public static <A, B> List<B> map(List<A> xs, Function<A, B> f) {
    List<B> out = new ArrayList<>(xs.size());
    for (A x : xs) out.add(f.apply(x));
    return frozen(out);
  }
-/
/-- `Rt.map`: the loop, from the list built so far. -/
def jMapLoop (ap : Val → List Val → EvalM Val) (f : Val) : List Val → List Val → EvalM (List Val)
  | out, [] => pure (frozen out)
  | out, x :: xs => do
    let y ← jApply ap f [x]
    jMapLoop ap f (jArrayListAdd out y) xs

def jMap (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) : EvalM (List Val) :=
  jMapLoop ap f [] xs

-- model: `Optional.of(x)` is the present optional holding `x` (the generated code
-- never holds `null`), `Optional.empty()` the empty one, `isPresent()`/`isEmpty()`
-- whether it holds a value (javadoc of `java.util.Optional`).
def jOptOf (a : Val) : Option Val := some a
def jOptEmpty : Option Val := none
def jOptIsPresent (o : Option Val) : Bool := o.isSome
def jOptIsEmpty (o : Option Val) : Bool := o.isNone

-- model: `String.equals(s)` is true iff `s` is a string of the same characters
-- (javadoc of `String.equals`).
def jStrEquals (a b : String) : Bool := decide (a = b)

-- model: `List.reversed()` is the list's elements in reverse order (javadoc of
-- `List.reversed`, Java 21: a reverse-ordered view).
def jReversed {α : Type} (xs : List α) : List α := xs.reverse


-- model: `BigInteger.toString()` is the decimal representation: a minus sign for a
-- negative value, then the digits of its magnitude, with no leading zeros (javadoc of
-- `BigInteger.toString`, `Character.forDigit`).
def bigToString (a : Int) : String := Int.repr a

-- model: `BigInteger.valueOf(long)` is the `BigInteger` of that value (javadoc); a code
-- point or an `int` size widens to `long` exactly (JLS §5.1.2).
def bigValueOf (a : Int) : Int := a

-- model: a `Char` is its code point as an `int` (docs/end-to-end.md, Java); `==`, `<`,
-- `<=` on `int` compare the numbers (JLS §15.20.1, §15.21.1).
def jCodePoint (c : Char) : Int := c.toNat

/- source: runtime/java/leanto/rt/Rt.java
  public static BigInteger stringLength(String s) {
    return BigInteger.valueOf(s.codePointCount(0, s.length()));
  }
-/
-- model: `s.codePointCount(0, s.length())` is the number of Unicode code points of the
-- whole string (javadoc of `String.codePointCount`), Lean's `String.length` (a Lean
-- `Char` is a Unicode scalar value).
def jCodePointCount (t : String) : Int := t.length

/-- `Rt.stringLength`. -/
def jStringLength (t : String) : Int := bigValueOf (jCodePointCount t)

-- model: `List.size()` is the number of elements when there are at most
-- `Integer.MAX_VALUE` of them (javadoc of `Collection.size`); `JHostLen n` is that
-- bound, the host's: a link that reads a size holds on lists within it.
def JHostLen (n : Nat) : Prop := n ≤ 2147483647
def jSize {α : Type} (xs : List α) : Int := xs.length

-- model: `List.get(i)` is the element at index `i`, for `0 <= i < size()` (javadoc).
def jGet? {α : Type} (xs : List α) (i : Nat) : Option α := xs[i]?

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> A arrayGetD(List<A> xs, BigInteger i, A d) {
    return i.compareTo(BigInteger.valueOf(xs.size())) < 0 ? xs.get(i.intValue()) : d;
  }
-/
/-- `Rt.arrayGetD` (`i.intValue()` is `i` when `i < size() <= Integer.MAX_VALUE`). -/
def jArrayGetD (xs : List Val) (i : Nat) (d : Val) : Val :=
  if jLt (bigCompareTo i (bigValueOf (jSize xs))) 0 then (jGet? xs i).getD d else d


-- model: the `Boolean` a `Function<A, Boolean>` returns, in an `if` or under `!`, is
-- unboxed (JLS §5.1.8): the IR's `boolOf` of the closure's result.
def jApplyBool (ap : Val → List Val → EvalM Val) (f : Val) (x : Val) : EvalM Bool := do
  boolOf (← jApply ap f [x])

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> boolean any(List<A> xs, Function<A, Boolean> p) {
    for (A x : xs) if (p.apply(x)) return true;
    return false;
  }
-/
/-- `Rt.any`: the loop, which returns at the first element `p` accepts. -/
def jAny (ap : Val → List Val → EvalM Val) (f : Val) : List Val → EvalM Bool
  | [] => pure false
  | x :: xs => do
    if (← jApplyBool ap f x) then pure true else jAny ap f xs

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> boolean all(List<A> xs, Function<A, Boolean> p) {
    for (A x : xs) if (!p.apply(x)) return false;
    return true;
  }
-/
/-- `Rt.all`: the loop, which returns at the first element `p` rejects. -/
def jAll (ap : Val → List Val → EvalM Val) (f : Val) : List Val → EvalM Bool
  | [] => pure true
  | x :: xs => do
    if jNot (← jApplyBool ap f x) then pure false else jAll ap f xs

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> filter(List<A> xs, Function<A, Boolean> p) {
    List<A> out = new ArrayList<>();
    for (A x : xs) if (p.apply(x)) out.add(x);
    return frozen(out);
  }
-/
/-- `Rt.filter`: the loop, from the list kept so far. -/
def jFilterLoop (ap : Val → List Val → EvalM Val) (f : Val) : List Val → List Val → EvalM (List Val)
  | out, [] => pure (frozen out)
  | out, x :: xs => do
    if (← jApplyBool ap f x) then jFilterLoop ap f (jArrayListAdd out x) xs
    else jFilterLoop ap f out xs

/- source: runtime/java/leanto/rt/Rt.java
  public static BigInteger sum(List<BigInteger> xs) {
    BigInteger acc = BigInteger.ZERO;
    for (BigInteger x : xs) acc = acc.add(x);
    return acc;
  }
-/
/-- `Rt.sum`. -/
def jSum : List Int → Int
  | xs => xs.foldl bigAdd 0


/- source: runtime/java/leanto/rt/Rt.java
  public static <A> A headD(List<A> xs, A d) {
    return xs.isEmpty() ? d : xs.getFirst();
  }
-/
-- model: `List.getFirst()` is the first element of a non-empty list (javadoc of
-- `SequencedCollection.getFirst`; it throws on an empty one, which `headD` never reaches).
def jGetFirst (xs : List Val) : Option Val := xs.head?

/-- `Rt.headD`. -/
def jHeadD (xs : List Val) (d : Val) : Val := if jIsEmpty xs then d else (jGetFirst xs).getD d

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> push(List<A> xs, A x) {
    List<A> out = new ArrayList<>(xs.size() + 1);
    out.addAll(xs);
    out.add(x);
    return frozen(out);
  }
-/
-- model: `addAll(xs)` on an empty `ArrayList` makes it `xs`, in order, and `add(x)` appends
-- `x` (javadoc of `ArrayList`); `frozen` returns an unmodifiable view of the same elements.
def jAddAllAdd (xs : List Val) (x : Val) : List Val := xs ++ [x]

/-- `Rt.push`. -/
def jPush (xs : List Val) (x : Val) : List Val := jAddAllAdd xs x

-- model: `Character.toString(int codePoint)` is the string of that one code point (javadoc).
def jCharToString (c : Char) : String := String.singleton c

/- source: runtime/java/leanto/rt/Rt.java
  public static int charOfNat(BigInteger n) {
    if (n.bitLength() > 31) return 0;
    int c = n.intValue();
    return c < 0xD800 || (c > 0xDFFF && c <= 0x10FFFF) ? c : 0;
  }
-/
-- model: `bitLength()` of a non-negative `BigInteger` is the number of bits of its value
-- (javadoc: the minimal two's-complement representation, sign bit excluded), so it is above
-- 31 exactly when `n >= 2^31`.
def jBitLengthGt31 (n : Int) : Bool := decide (2147483648 ≤ n)
-- model: `intValue()` is the low 32 bits read as an `int` (javadoc; JLS §5.1.3).
def jIntValue (n : Int) : Int := (n + 2147483648) % 4294967296 - 2147483648

/-- `Rt.charOfNat`, the code point it returns. -/
def jCharOfNat (n : Int) : Int :=
  if jBitLengthGt31 n then 0
  else
    let c := jIntValue n
    if c < 0xD800 ∨ (c > 0xDFFF ∧ c ≤ 0x10FFFF) then c else 0


-- model: `Optional.map(f)` applies `f` to the value when one is present and holds the
-- result (`Optional.ofNullable`: the generated functions never return `null`), and is
-- empty otherwise (javadoc of `java.util.Optional`).
def jOptMap (ap : Val → List Val → EvalM Val) (f : Val) : Option Val → EvalM (Option Val)
  | some a => do return jOptOf (← jApply ap f [a])
  | none => pure jOptEmpty


/-! ### Shifts and powers on `BigInteger`

A count is an `int`: the generated code writes `a.shiftLeft(k)`, `a.shiftRight(k)`,
`a.pow(k)` for a literal `k < 2^31`, and otherwise calls `Rt.shiftLeft`, `shiftRight`,
`natPow`, which go through `smallCount` (out of memory past an `int`, where Lean runs out
too). A link states both spellings. -/

-- model: `shiftLeft(n)` is `this * 2^n`, `shiftRight(n)` is `floor(this / 2^n)`, `pow(n)`
-- is `this^n`, for `n >= 0` (javadoc of `BigInteger`).
def bigShiftLeft (a : Int) (n : Nat) : Int := a * 2 ^ n
def bigShiftRight (a : Int) (n : Nat) : Int := a / 2 ^ n
def bigPow (a : Int) (n : Nat) : Int := a ^ n
-- model: `signum()` is -1, 0 or 1 as the value is negative, zero or positive (javadoc).
def bigSignum (a : Int) : Int := if a < 0 then -1 else if a = 0 then 0 else 1

-- model: a `BigInteger` is below `2^Integer.MAX_VALUE` (javadoc of `BigInteger`: it "must
-- support values in the range -2^Integer.MAX_VALUE (exclusive) to +2^Integer.MAX_VALUE
-- (exclusive)", and the JDK's throws `ArithmeticException` beyond it). `JHostBits n` is
-- that bound: a link that relies on it holds on values within it.
def JHostBits (n : Nat) : Prop := n < 2 ^ 2147483647

/- source: runtime/java/leanto/rt/Rt.java
  static int smallCount(BigInteger k) {
    if (k.compareTo(INT_MAX) > 0) throw new OutOfMemoryError("leanto: a result of 2^" + k + " bits or elements");
    return k.intValue();
  }
-/
/-- `Rt.smallCount`: `none` is the `OutOfMemoryError`. -/
def jSmallCount (k : Int) : Option Int :=
  if jLt 0 (bigCompareTo k 2147483647) then none else some (jIntValue k)

/- source: runtime/java/leanto/rt/Rt.java
  public static BigInteger shiftRight(BigInteger a, BigInteger k) {
    return k.compareTo(INT_MAX) > 0 ? BigInteger.ZERO : a.shiftRight(k.intValue());
  }
-/
def jRtShiftRight (a k : Int) : Int :=
  if jLt 0 (bigCompareTo k 2147483647) then 0 else bigShiftRight a (jIntValue k).toNat

/- source: runtime/java/leanto/rt/Rt.java
  public static BigInteger shiftLeft(BigInteger a, BigInteger k) {
    if (a.signum() == 0) return a;
    return a.shiftLeft(smallCount(k));
  }
-/
def jRtShiftLeft (a k : Int) : Option Int :=
  if bigSignum a = 0 then some a else (jSmallCount k).map fun n => bigShiftLeft a n.toNat

/- source: runtime/java/leanto/rt/Rt.java
  public static BigInteger natPow(BigInteger a, BigInteger b) {
    if (b.signum() == 0) return BigInteger.ONE;
    if (a.signum() == 0 || a.equals(BigInteger.ONE)) return a;
    return a.pow(smallCount(b));
  }
-/
def jRtNatPow (a b : Int) : Option Int :=
  if bigSignum b = 0 then some 1
  else if bigSignum a = 0 ∨ a = 1 then some a
  else (jSmallCount b).map fun n => bigPow a n.toNat


/-! ### `Array.foldl` on a range -/

/- source: runtime/java/leanto/rt/Rt.java
  private static int clampStop(List<?> xs, BigInteger stop) {
    return stop.compareTo(BigInteger.valueOf(xs.size())) >= 0 ? xs.size() : stop.intValue();
  }
-/
def jClampStop (xs : List Val) (stop : Int) : Int :=
  if jLe 0 (bigCompareTo stop (bigValueOf (jSize xs))) then jSize xs else jIntValue stop

/- source: runtime/java/leanto/rt/Rt.java
  public static <A, B> B arrayFoldl(BiFunction<B, A, B> f, B init, List<A> xs, BigInteger start, BigInteger stop) {
    int end = clampStop(xs, stop);
    B acc = init;
    for (int i = clampStop(xs, start); i < end; i++) acc = f.apply(acc, xs.get(i));
    return acc;
  }
-/
/-- The loop of `Rt.arrayFoldl`, from index `i` to `fin` (`xs.get(i)` for `i < size()`; the
`getD` is never reached past the end, since `fin` is clamped to the size). -/
def jArrayFoldlLoop (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) (fin : Int) :
    Int → Val → EvalM Val
  | i, acc =>
    if i < fin then do
      let acc ← jApply ap f [acc, (jGet? xs i.toNat).getD acc]
      jArrayFoldlLoop ap f xs fin (i + 1) acc
    else pure acc
termination_by i => (fin - i).toNat

/-- `Rt.arrayFoldl`. -/
def jArrayFoldl (ap : Val → List Val → EvalM Val) (f init : Val) (xs : List Val) (start stop : Int) :
    EvalM Val :=
  jArrayFoldlLoop ap f xs (jClampStop xs stop) (jClampStop xs start) init


/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> extract(List<A> xs, BigInteger start, BigInteger stop) {
    int end = clampStop(xs, stop);
    int from = clampStop(xs, start);
    return from >= end ? List.of() : xs.subList(from, end);
  }
-/
-- model: `subList(from, to)` is the elements at indices `from` (inclusive) to `to`
-- (exclusive), for `0 <= from <= to <= size()` (javadoc of `List.subList`).
def jSubList (xs : List Val) (i j : Int) : List Val := (xs.drop i.toNat).take (j - i).toNat

/-- `Rt.extract`. -/
def jExtract (xs : List Val) (start stop : Int) : List Val :=
  let fin := jClampStop xs stop
  let lo := jClampStop xs start
  if jLe fin lo then jListOf else jSubList xs lo fin

/-! ## The links -/

/-- Arguments the IR accepts, the run that returned. -/
abbrev Ran (op : Prim) (args : List Val) (v : Val) : Prop :=
  ∃ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState),
    runM (evalPrim ap op args) p s = .ok (v, s')

/-- A list of IR integers (each a `Nat` or an `Int`) and the `BigInteger`s they are. -/
inductive IntVs : List Val → List Int → Prop
  | nil : IntVs [] []
  | cons {a : Val} {x : Int} {as : List Val} {xs : List Int} : IntV a x → IntVs as xs → IntVs (a :: as) (x :: xs)

/-- A binary `Nat` primitive is `rt` on the `BigInteger`s. -/
def JNatBin (op : Prim) (rt : Int → Int → Int) : Prop :=
  ∀ (a b : Nat) (v : Val), Ran op [.nat a, .nat b] v → ∃ n : Nat, v = .nat n ∧ (n : Int) = rt a b

/-- A binary `Int` primitive (a `Nat` operand is the same `BigInteger`) is `rt`. -/
def JIntBin (op : Prim) (rt : Int → Int → Int) : Prop :=
  ∀ (a b : Val) (x y : Int) (v : Val), IntV a x → IntV b y → Ran op [a, b] v → v = .int (rt x y)

/-- A `Nat` comparison is `rt` on the `BigInteger`s. -/
def JNatRel (op : Prim) (rt : Int → Int → Bool) : Prop :=
  ∀ (a b : Nat) (v : Val), Ran op [.nat a, .nat b] v → v = .bool (rt a b)

/-- An `Int` comparison is `rt` on the `BigInteger`s. -/
def JIntRel (op : Prim) (rt : Int → Int → Bool) : Prop :=
  ∀ (a b : Val) (x y : Int) (v : Val), IntV a x → IntV b y → Ran op [a, b] v → v = .bool (rt x y)

/-! ## Lemmas the link files share -/

theorem compare_lt (a b : Int) : jLt (bigCompareTo a b) 0 = decide (a < b) := by
  unfold jLt bigCompareTo; split <;> (try split) <;> simp_all <;> omega

theorem compare_le (a b : Int) : jLe (bigCompareTo a b) 0 = decide (a ≤ b) := by
  unfold jLe bigCompareTo; split <;> (try split) <;> simp_all <;> omega

theorem compare_lt_rev (a b : Int) : jLt 0 (bigCompareTo a b) = decide (b < a) := by
  unfold jLt bigCompareTo; split <;> (try split) <;> simp_all <;> omega

theorem compare_ge (a b : Int) : jLe 0 (bigCompareTo a b) = decide (b ≤ a) := by
  unfold jLe bigCompareTo; split <;> (try split) <;> simp_all <;> omega

theorem intV_fun {a : Val} {x y : Int} (hx : IntV a x) (hy : IntV a y) : x = y := by
  rcases hx with hx | ⟨n, hn, hxn⟩ <;> rcases hy with hy | ⟨m, hm, hym⟩
  · subst hx; cases hy; rfl
  · subst hx; cases hm
  · subst hn; cases hy
  · subst hn; cases hm; omega

theorem jIntValue_small {k : Int} (h0 : 0 ≤ k) (h1 : k ≤ 2147483647) : jIntValue k = k := by
  rw [jIntValue.eq_1]; omega

theorem jSmallCount_some {k : Nat} {n : Int} (h : jSmallCount k = some n) : n = k ∧ k ≤ 2147483647 := by
  rw [jSmallCount.eq_1, compare_lt_rev] at h
  split at h
  · cases h
  · rename_i hk
    simp at hk
    rw [← Option.some.inj h]
    exact ⟨jIntValue_small (by omega) (by omega), by omega⟩

theorem jClampStop_eq (xs : List Val) (hx : JHostLen xs.length) (k : Nat) :
    jClampStop xs k = (min k xs.length : Nat) := by
  rw [jClampStop.eq_1, compare_ge, bigValueOf, jSize]
  unfold JHostLen at hx
  by_cases hk : xs.length ≤ k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega))]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)), jIntValue_small (by omega) (by omega)]
    omega

theorem decideAll_cons_inv {ap : Val → List Val → EvalM Val} {f x : Val} {xs : List Val} {p : Program}
    {s s' : EvalState} {bs : List Bool}
    (h : runM (decideAll ap f (x :: xs)) p s = .ok (bs, s')) :
    ∃ b rest s1, runM (jApplyBool ap f x) p s = .ok (b, s1) ∧
      runM (decideAll ap f xs) p s1 = .ok (rest, s') ∧ bs = b :: rest := by
  unfold decideAll at h
  rw [List.mapM_cons] at h
  obtain ⟨b, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rest, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
  exact ⟨b, rest, s1, h1, h3, rfl⟩

theorem decideAll_nil_inv {ap : Val → List Val → EvalM Val} {f : Val} {p : Program}
    {s s' : EvalState} {bs : List Bool}
    (h : runM (decideAll ap f []) p s = .ok (bs, s')) : bs = [] ∧ s' = s := by
  unfold decideAll at h
  exact runM_pure_ok' h

/-- `Rt.any` runs a prefix of the applications the evaluator runs, and decides the same. -/
theorem jAny_prefix (ap : Val → List Val → EvalM Val) (f : Val) (p : Program) :
    ∀ (xs : List Val) (s : EvalState) (bs : List Bool) (s' : EvalState),
      runM (decideAll ap f xs) p s = .ok (bs, s') → ∃ s'', runM (jAny ap f xs) p s = .ok (bs.any id, s'')
  | [], s, bs, s', h => by
    obtain ⟨rfl, -⟩ := decideAll_nil_inv h
    exact ⟨s, rfl⟩
  | x :: xs, s, bs, s', h => by
    obtain ⟨b, rest, s1, h1, h2, rfl⟩ := decideAll_cons_inv h
    simp only [jAny]
    rw [runM_bind_ok _ _ _ _ _ _ h1]
    cases b
    · obtain ⟨s'', h3⟩ := jAny_prefix ap f p xs s1 rest s' h2
      exact ⟨s'', by simpa using h3⟩
    · exact ⟨s1, by simp; rfl⟩

/-- `Rt.all` likewise. -/
theorem jAll_prefix (ap : Val → List Val → EvalM Val) (f : Val) (p : Program) :
    ∀ (xs : List Val) (s : EvalState) (bs : List Bool) (s' : EvalState),
      runM (decideAll ap f xs) p s = .ok (bs, s') → ∃ s'', runM (jAll ap f xs) p s = .ok (bs.all id, s'')
  | [], s, bs, s', h => by
    obtain ⟨rfl, -⟩ := decideAll_nil_inv h
    exact ⟨s, rfl⟩
  | x :: xs, s, bs, s', h => by
    obtain ⟨b, rest, s1, h1, h2, rfl⟩ := decideAll_cons_inv h
    simp only [jAll]
    rw [runM_bind_ok _ _ _ _ _ _ h1]
    cases b
    · exact ⟨s1, by simp [jNot]; rfl⟩
    · obtain ⟨s'', h3⟩ := jAll_prefix ap f p xs s1 rest s' h2
      exact ⟨s'', by simpa [jNot] using h3⟩

/-- `Rt.filter` runs the evaluator's applications, in order, and keeps the same elements. -/
theorem jFilterLoop_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (out xs : List Val), jFilterLoop ap f out xs =
      (do let keep ← decideAll ap f xs; pure (out ++ ((xs.zip keep).filter (·.2) |>.map (·.1))))
  | out, [] => by simp [jFilterLoop, frozen, decideAll]
  | out, x :: xs => by
    simp only [jFilterLoop, decideAll, List.mapM_cons, bind_assoc, jApplyBool, jApply]
    congr 1; funext fv
    congr 1; funext b
    cases b
    · rw [jFilterLoop_eq ap f out xs]; simp [decideAll]
    · rw [jFilterLoop_eq ap f (jArrayListAdd out x) xs]; simp [decideAll, jArrayListAdd]

theorem range_sub (xs : List Val) (i j : Nat) :
    (xs.drop (min i xs.length)).take (min j xs.length - min i xs.length) = (xs.drop i).take (j - i) := by
  by_cases hi : xs.length ≤ i
  · rw [List.drop_of_length_le (by omega), List.drop_of_length_le hi]; simp
  · rw [Nat.min_eq_left (by omega : i ≤ xs.length), List.take_eq_take_iff, List.length_drop]
    omega

end Correctness.EndToEnd
