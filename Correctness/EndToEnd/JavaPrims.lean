import Correctness.Runtime.Java
import Correctness.Target.TS.IRInv
import Correctness.EndToEnd.JavaUIntCmp
import Correctness.EndToEnd.JavaUIntDiv
import Correctness.EndToEnd.JavaSInt
import Leanto.EndToEnd.JavaPrims

/-!
# Java primitives: what the generated Java calls returns what `evalPrim` returns (link 4)

The Java semantics (Correctness/Target/Java/Sem.lean) evaluates a primitive as
the IR evaluator does, `evalPrim`; the generated Java spells it with a runtime
method, a JDK method or a Java operator (`Leanto/Backend/Java.lean`, `bPrim`).
`JavaLink op` states, for one primitive, that the two agree: whenever
`evalPrim` returns a value `v`, what the Java spelling computes on the Java
values the arguments are denotes `v`.

Java's values mirror the IR's (docs/end-to-end.md, Java): a `Nat` or an `Int`
is a `BigInteger` (modelled as `Int`, HostJava.lean J5), a `List` an immutable
`java.util.List` (modelled as Lean's `List`), a `String` a `java.lang.String`
(its characters, Lean's `String`), a pair the runtime's record `Pair`, an
`Except` the runtime's records `Result.Ok`/`Result.Err`.

What each primitive's spelling calls:
* `nat_add`, `int_add`, `nat_mul`, `int_mul`, `int_sub`: `BigInteger.add`,
  `multiply`, `subtract` (exact, J5);
* `nat_sub`, `nat_div`, `nat_mod`, `int_div`, `int_mod`: the runtime's
  `Rt.natSub` … `Rt.intMod`, transcribed and proved in
  Correctness/Runtime/Java.lean (`natSub_correct` …);
* `nat_eq`, `int_eq`: `BigInteger.equals`; `_lt`, `_le`: `a.compareTo(b) < 0`,
  `<= 0` (and, under a `!`, the printer's `>= 0`, `> 0`: `not_compare_lt`,
  `not_compare_le`);
* `int_of_nat`: nothing (a `Nat` is already a `BigInteger`); `int_to_nat`:
  `a.max(BigInteger.ZERO)`; `int_nat_abs`: `a.abs()`;
* `list_nil`: `List.of()`; `list_cons`, `list_append`, `list_foldl`, `list_map`:
  `Rt.cons`, `Rt.append`, `Rt.foldl`, `Rt.map` (quoted below; `foldl` and `map`
  are stated as the same run of the evaluator's monad, the function applied by
  the evaluator's `apply`); `list_reverse`, `list_is_empty`: `xs.reversed()`,
  `xs.isEmpty()`;
* `option_none`, `option_some`, `option_is_some`, `option_is_none`:
  `Optional.empty()`, `Optional.of(x)`, `o.isPresent()`, `o.isEmpty()`;
  `string_eq`: `a.equals(b)`; `nat_max`, `nat_min`, `int_neg`, `option_get_d`:
  `a.max(b)`, `a.min(b)`, `a.negate()`, `o.orElse(d)`;
* `nat_repr`, `int_repr`: `a.toString()`; `char_to_nat`: `BigInteger.valueOf(c)`;
  `char_eq`, `char_lt`, `char_le`: `==`, `<`, `<=` on code points;
  `string_length`: `Rt.stringLength`; `list_length`, `array_get_d`:
  `BigInteger.valueOf(xs.size())`, `Rt.arrayGetD`, on lists of at most
  `Integer.MAX_VALUE` elements (`JHostLen`, as Rust's `HostLen`);
* `!`, `&&`, `||`, string `+`: the operators (`-- model:` below);
* `prod_mk`/`fst`/`snd`: `new Pair<>(a, b)`, `p.fst()`, `p.snd()`;
  `except_ok`/`error`: `new Result.Ok<>(x)`, `new Result.Err<>(e)`.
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

/-- The link of each primitive (`False` for one not linked). -/
def JavaLink : Prim → Prop
  | .nat_add => JNatBin .nat_add bigAdd
  | .nat_sub => JNatBin .nat_sub Correctness.Runtime.Java.natSub
  | .nat_mul => JNatBin .nat_mul bigMul
  | .nat_div => JNatBin .nat_div Correctness.Runtime.Java.natDiv
  | .nat_mod => JNatBin .nat_mod Correctness.Runtime.Java.natMod
  | .nat_eq => JNatRel .nat_eq bigEquals
  | .nat_lt => JNatRel .nat_lt fun a b => jLt (bigCompareTo a b) 0
  | .nat_le => JNatRel .nat_le fun a b => jLe (bigCompareTo a b) 0
  | .int_add => JIntBin .int_add bigAdd
  | .int_sub => JIntBin .int_sub bigSub
  | .int_mul => JIntBin .int_mul bigMul
  | .int_div => JIntBin .int_div Correctness.Runtime.Java.intDiv
  | .int_mod => JIntBin .int_mod Correctness.Runtime.Java.intMod
  | .int_eq => JIntRel .int_eq bigEquals
  | .int_lt => JIntRel .int_lt fun a b => jLt (bigCompareTo a b) 0
  | .int_le => JIntRel .int_le fun a b => jLe (bigCompareTo a b) 0
  | .int_of_nat => ∀ (a : Nat) (v : Val), Ran .int_of_nat [.nat a] v → v = .int (a : Int)
  | .int_to_nat => ∀ (a : Val) (x : Int) (v : Val), IntV a x → Ran .int_to_nat [a] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = bigMax x 0
  | .int_nat_abs => ∀ (a : Val) (x : Int) (v : Val), IntV a x → Ran .int_nat_abs [a] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = bigAbs x
  | .list_nil => ∀ v, Ran .list_nil [] v → v = .list jListOf
  | .list_cons => ∀ (h : Val) (t : List Val) (v : Val), Ran .list_cons [h, .list t] v →
      v = .list (jCons h t)
  | .bool_not => ∀ (a : Bool) v, Ran .bool_not [.bool a] v → v = .bool (jNot a)
  | .bool_and => ∀ (a b : Bool) v, Ran .bool_and [.bool a, .bool b] v → v = .bool (jAnd a b)
  | .bool_or => ∀ (a b : Bool) v, Ran .bool_or [.bool a, .bool b] v → v = .bool (jOr a b)
  | .string_append => ∀ (a b : String) v, Ran .string_append [.str a, .str b] v →
      v = .str (jConcat a b)
  | .prod_mk => ∀ a b v, Ran .prod_mk [a, b] v → v = jPair a b
  | .prod_fst => ∀ a v, Ran .prod_fst [a] v → jPairFst a = some v
  | .prod_snd => ∀ a v, Ran .prod_snd [a] v → jPairSnd a = some v
  | .except_ok => ∀ a v, Ran .except_ok [a] v → v = jOk a
  | .except_error => ∀ a v, Ran .except_error [a] v → v = jErr a
  | .list_append => ∀ (xs ys : List Val) v, Ran .list_append [.list xs, .list ys] v →
      v = .list (jAppend xs ys)
  | .list_foldl => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f init : Val)
      (xs : List Val) (v : Val), runM (evalPrim ap .list_foldl [f, init, .list xs]) p s = .ok (v, s') →
      runM (jFoldl ap f init xs) p s = .ok (v, s')
  | .list_map => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f : Val)
      (xs : List Val) (v : Val), runM (evalPrim ap .list_map [f, .list xs]) p s = .ok (v, s') →
      runM (do return Val.list (← jMap ap f xs)) p s = .ok (v, s')
  | .list_reverse => ∀ (xs : List Val) v, Ran .list_reverse [.list xs] v → v = .list (jReversed xs)
  | .list_is_empty => ∀ (xs : List Val) v, Ran .list_is_empty [.list xs] v → v = .bool (jIsEmpty xs)
  | .option_none => ∀ v, Ran .option_none [] v → v = .opt jOptEmpty
  | .option_some => ∀ a v, Ran .option_some [a] v → v = .opt (jOptOf a)
  | .option_is_some => ∀ o v, Ran .option_is_some [.opt o] v → v = .bool (jOptIsPresent o)
  | .option_is_none => ∀ o v, Ran .option_is_none [.opt o] v → v = .bool (jOptIsEmpty o)
  | .nat_max => JNatBin .nat_max bigMax
  | .nat_min => JNatBin .nat_min bigMin
  | .int_neg => ∀ (a : Val) (x : Int) (v : Val), IntV a x → Ran .int_neg [a] v → v = .int (bigNeg x)
  | .option_get_d => ∀ o d v, Ran .option_get_d [.opt o, d] v → v = jOrElse o d
  | .string_eq => ∀ (a b : String) v, Ran .string_eq [.str a, .str b] v → v = .bool (jStrEquals a b)
  | .nat_repr => ∀ (a : Nat) v, Ran .nat_repr [.nat a] v → v = .str (bigToString a)
  | .int_repr => ∀ (a : Val) (x : Int) v, IntV a x → Ran .int_repr [a] v → v = .str (bigToString x)
  | .char_to_nat => ∀ (c : Char) v, Ran .char_to_nat [.char c] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = bigValueOf (jCodePoint c)
  | .char_eq => ∀ (a b : Char) v, Ran .char_eq [.char a, .char b] v →
      v = .bool (decide (jCodePoint a = jCodePoint b))
  | .char_lt => ∀ (a b : Char) v, Ran .char_lt [.char a, .char b] v →
      v = .bool (jLt (jCodePoint a) (jCodePoint b))
  | .char_le => ∀ (a b : Char) v, Ran .char_le [.char a, .char b] v →
      v = .bool (jLe (jCodePoint a) (jCodePoint b))
  | .string_length => ∀ (t : String) v, Ran .string_length [.str t] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = jStringLength t
  | .list_length => ∀ (xs : List Val) v, JHostLen xs.length → Ran .list_length [.list xs] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = bigValueOf (jSize xs)
  | .array_get_d => ∀ (a : Val) (xs : List Val) (i : Nat) d v, (a = .array xs.toArray ∨ a = .list xs) →
      JHostLen xs.length → Ran .array_get_d [a, .nat i, d] v → v = jArrayGetD xs i d
  | .array_push => ∀ (a : Val) (xs : List Val) x v, (a = .array xs.toArray ∨ a = .list xs) →
      Ran .array_push [a, x] v → v = .array (jPush xs x).toArray
  | .option_map => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f : Val)
      (o : Option Val) (v : Val), runM (evalPrim ap .option_map [f, .opt o]) p s = .ok (v, s') →
      runM (do return Val.opt (← jOptMap ap f o)) p s = .ok (v, s')
  | .nat_shl => ∀ (a b : Nat) v, Ran .nat_shl [.nat a, .nat b] v →
      (∀ r, jRtShiftLeft a b = some r → ∃ n : Nat, v = .nat n ∧ (n : Int) = r) ∧
      (b < 2147483648 → ∃ n : Nat, v = .nat n ∧ (n : Int) = bigShiftLeft a b)
  | .nat_shr => ∀ (a b : Nat) v, JHostBits a → Ran .nat_shr [.nat a, .nat b] v →
      (∃ n : Nat, v = .nat n ∧ (n : Int) = jRtShiftRight a b) ∧
      (b < 2147483648 → ∃ n : Nat, v = .nat n ∧ (n : Int) = bigShiftRight a b)
  | .nat_pow => ∀ (a b : Nat) v, Ran .nat_pow [.nat a, .nat b] v →
      (∀ r, jRtNatPow a b = some r → ∃ n : Nat, v = .nat n ∧ (n : Int) = r) ∧
      (b < 2147483648 → ∃ n : Nat, v = .nat n ∧ (n : Int) = bigPow a b)
  | .array_foldl => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f init a : Val)
      (xs : List Val) (i j : Nat) (v : Val), (a = .array xs.toArray ∨ a = .list xs) → JHostLen xs.length →
      runM (evalPrim ap .array_foldl [f, init, a, .nat i, .nat j]) p s = .ok (v, s') →
      runM (jArrayFoldl ap f init xs i j) p s = .ok (v, s') ∧
      (i = 0 → j = xs.length → runM (jFoldl ap f init xs) p s = .ok (v, s'))
  | .array_extract => ∀ (a : Val) (xs : List Val) (i j : Nat) v, (a = .array xs.toArray ∨ a = .list xs) →
      JHostLen xs.length → Ran .array_extract [a, .nat i, .nat j] v →
      v = .array (jExtract xs i j).toArray ∧ (i = 0 → j = xs.length → v = .array xs.toArray)
  | .list_head_d => ∀ (xs : List Val) d v, Ran .list_head_d [.list xs, d] v → v = jHeadD xs d
  | .string_push => ∀ (a : String) (c : Char) v, Ran .string_push [.str a, .char c] v →
      v = .str (jConcat a (jCharToString c))
  | .char_of_nat => ∀ (n : Nat) v, Ran .char_of_nat [.nat n] v →
      ∃ c, v = .char c ∧ jCodePoint c = jCharOfNat n
  | .list_any => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f : Val)
      (xs : List Val) (v : Val), runM (evalPrim ap .list_any [.list xs, f]) p s = .ok (v, s') →
      ∃ s'', runM (do return Val.bool (← jAny ap f xs)) p s = .ok (v, s'')
  | .list_all => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f : Val)
      (xs : List Val) (v : Val), runM (evalPrim ap .list_all [.list xs, f]) p s = .ok (v, s') →
      ∃ s'', runM (do return Val.bool (← jAll ap f xs)) p s = .ok (v, s'')
  | .list_filter => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f : Val)
      (xs : List Val) (v : Val), runM (evalPrim ap .list_filter [f, .list xs]) p s = .ok (v, s') →
      runM (do return Val.list (← jFilterLoop ap f [] xs)) p s = .ok (v, s')
  | .list_sum => ∀ (xs : List Val) (zs : List Int) v, IntVs xs zs →
      Ran .list_sum [.list xs] v → IntV v (jSum zs)
  -- `UInt8`..`UInt64` (Correctness/EndToEnd/JavaUInt*.lean)
  | .uint w "add" => JUBin "add" w fun x y => jUWrap w (jLAdd x y)
  | .uint w "sub" => JUBin "sub" w fun x y => jUWrap w (jLSub x y)
  | .uint w "mul" => JUBin "mul" w fun x y => jUWrap w (jLMul x y)
  | .uint w "div" => JUBin "div" w (jUDiv w)
  | .uint w "mod" => JUBin "mod" w (jUMod w)
  | .uint w "eq" => JURel "eq" w fun x y => decide (x = y)
  | .uint w "lt" => JURel "lt" w (jULt w)
  | .uint w "le" => JURel "le" w (jULe w)
  | .uint w "to_nat" => wOk w → ∀ (a : Nat), a < 2 ^ w → ∀ v, URan (.uint w "to_nat") [.uint w a] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = jUToNat w (jlong a)
  | .uint w "of_nat" => wOk w → ∀ (n : Nat) v, URan (.uint w "of_nat") [.nat n] v →
      ∃ r, v = .uint w r ∧ jlong r = jUWrap w (jLongValue n)
  -- `Int64` (Correctness/EndToEnd/JavaSInt.lean)
  | .sint 64 "add" => JSBin "add" fun x y => jSintSignExtend (jLAdd x y) 64
  | .sint 64 "sub" => JSBin "sub" fun x y => jSintSignExtend (jLSub x y) 64
  | .sint 64 "mul" => JSBin "mul" fun x y => jSintSignExtend (jLMul x y) 64
  | .sint 64 "eq" => JSRel "eq" jLEq
  | .sint 64 "lt" => JSRel "lt" jULtL
  | .sint 64 "le" => JSRel "le" jULeL
  | _ => False

/-- Under a `!`, the printer writes `a.compareTo(b) < 0` as `a.compareTo(b) >= 0`. -/
theorem not_compare_lt (a b : Int) : jNot (jLt (bigCompareTo a b) 0) = jGe (bigCompareTo a b) 0 := by
  unfold jNot jLt jGe; by_cases h : bigCompareTo a b < 0 <;> simp [h] <;> omega

/-- Under a `!`, the printer writes `a.compareTo(b) <= 0` as `a.compareTo(b) > 0`. -/
theorem not_compare_le (a b : Int) : jNot (jLe (bigCompareTo a b) 0) = jGt (bigCompareTo a b) 0 := by
  unfold jNot jLe jGt; by_cases h : bigCompareTo a b ≤ 0 <;> simp [h] <;> omega

theorem compare_lt (a b : Int) : jLt (bigCompareTo a b) 0 = decide (a < b) := by
  unfold jLt bigCompareTo; split <;> (try split) <;> simp_all <;> omega

theorem compare_le (a b : Int) : jLe (bigCompareTo a b) 0 = decide (a ≤ b) := by
  unfold jLe bigCompareTo; split <;> (try split) <;> simp_all <;> omega

theorem intV_fun {a : Val} {x y : Int} (hx : IntV a x) (hy : IntV a y) : x = y := by
  rcases hx with hx | ⟨n, hn, hxn⟩ <;> rcases hy with hy | ⟨m, hm, hym⟩
  · subst hx; cases hy; rfl
  · subst hx; cases hm
  · subst hn; cases hy
  · subst hn; cases hm; omega

section
variable {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v : Val}

theorem jv_arms_list_cons {h : Val} {t : List Val}
    (hr : runM (evalPrimArms ap .list_cons [h, .list t]) p s = .ok (v, s')) : v = .list (h :: t) := by
  unfold evalPrimArms at hr
  dsimp only at hr
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
  have h1' : (Except.ok ((t, false), s) : Res (List Val × Bool)) = .ok ((xs, arr), s1) := h1
  cases h1'
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  rfl

theorem jv_arms_bool_bin {op : Prim} {f : Bool → Bool → Bool} {x y : Bool}
    (hbody : ∀ {a b : Val}, runM (evalPrimArms ap op [a, b]) p s =
      runM (do let x ← boolOf a; let y ← boolOf b; pure (Val.bool (f x y)) : EvalM Val) p s)
    (hr : runM (evalPrimArms ap op [.bool x, .bool y]) p s = .ok (v, s')) : v = .bool (f x y) := by
  rw [hbody] at hr
  obtain ⟨x', y', s1, s2, hx, hy, rfl, -⟩ := bin_arm hr
  obtain ⟨hx', rfl⟩ := boolOf_ok' hx
  obtain ⟨hy', rfl⟩ := boolOf_ok' hy
  cases hx'; cases hy'
  rfl

end

/-! ## The table, entry by entry -/

theorem jlink_nat_bin {op : Prim} {rt : Int → Int → Int} {f : Nat → Nat → Nat}
    (harm : ∀ {ap p s s' v} {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (f x y) ∧ s' = s)
    (hspec : ∀ a b : Nat, rt a b = ((f a b : Nat) : Int)) : JNatBin op rt := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact ⟨_, hv, (hspec a b).symm⟩

theorem jlink_int_bin {op : Prim} {rt : Int → Int → Int} {f : Int → Int → Int}
    (harm : ∀ {ap p s s' v} {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (f x y) ∧ s' = s)
    (hspec : ∀ a b : Int, rt a b = f a b) : JIntBin op rt := by
  rintro a b x y v hx hy ⟨ap, p, s, s', h⟩
  obtain ⟨x', y', hx', hy', hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_fun hx hx', intV_fun hy hy', hspec, hv]

theorem jlink_nat_rel {op : Prim} {rt : Int → Int → Bool} {f : Nat → Nat → Bool}
    (harm : ∀ {ap p s s' v} {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .bool (f x y) ∧ s' = s)
    (hspec : ∀ a b : Nat, rt a b = f a b) : JNatRel op rt := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv, hspec]

theorem jlink_int_rel {op : Prim} {rt : Int → Int → Bool} {f : Int → Int → Bool}
    (harm : ∀ {ap p s s' v} {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, IntV a x ∧ IntV b y ∧ v = .bool (f x y) ∧ s' = s)
    (hspec : ∀ a b : Int, rt a b = f a b) : JIntRel op rt := by
  rintro a b x y v hx hy ⟨ap, p, s, s', h⟩
  obtain ⟨x', y', hx', hy', hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_fun hx hx', intV_fun hy hy', hspec, hv]

theorem jlink_nat_add : JavaLink .nat_add :=
  jlink_nat_bin arms_nat_add (fun a b => by simp [bigAdd])
theorem jlink_nat_sub : JavaLink .nat_sub :=
  jlink_nat_bin arms_nat_sub Correctness.Runtime.Java.natSub_correct
theorem jlink_nat_mul : JavaLink .nat_mul :=
  jlink_nat_bin arms_nat_mul (fun a b => by simp [bigMul])
theorem jlink_nat_div : JavaLink .nat_div :=
  jlink_nat_bin arms_nat_div Correctness.Runtime.Java.natDiv_correct
theorem jlink_nat_mod : JavaLink .nat_mod :=
  jlink_nat_bin arms_nat_mod Correctness.Runtime.Java.natMod_correct
theorem jlink_nat_eq : JavaLink .nat_eq :=
  jlink_nat_rel arms_nat_eq (fun a b => by simp [bigEquals]; omega)
theorem jlink_nat_lt : JavaLink .nat_lt :=
  jlink_nat_rel (rt := fun a b => jLt (bigCompareTo a b) 0) arms_nat_lt
    (fun a b => by simp only [compare_lt]; simp)
theorem jlink_nat_le : JavaLink .nat_le :=
  jlink_nat_rel (rt := fun a b => jLe (bigCompareTo a b) 0) arms_nat_le
    (fun a b => by simp only [compare_le]; simp)
theorem jlink_int_add : JavaLink .int_add := jlink_int_bin arms_int_add (fun _ _ => rfl)
theorem jlink_int_sub : JavaLink .int_sub := jlink_int_bin arms_int_sub (fun _ _ => rfl)
theorem jlink_int_mul : JavaLink .int_mul := jlink_int_bin arms_int_mul (fun _ _ => rfl)
theorem jlink_int_div : JavaLink .int_div :=
  jlink_int_bin arms_int_div Correctness.Runtime.Java.intDiv_correct
theorem jlink_int_mod : JavaLink .int_mod :=
  jlink_int_bin arms_int_mod Correctness.Runtime.Java.intMod_correct
theorem jlink_int_eq : JavaLink .int_eq := jlink_int_rel arms_int_eq (fun _ _ => rfl)
theorem jlink_int_lt : JavaLink .int_lt := jlink_int_rel arms_int_lt compare_lt
theorem jlink_int_le : JavaLink .int_le := jlink_int_rel arms_int_le compare_le

theorem jlink_int_of_nat : JavaLink .int_of_nat := by
  rintro a v ⟨ap, p, s, s', h⟩
  obtain ⟨x, hx, hv, -⟩ := arms_int_of_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; exact hv

theorem jlink_int_to_nat : JavaLink .int_to_nat := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  obtain ⟨y, hy, hv, -⟩ := arms_int_to_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_fun hx hy]
  exact ⟨_, hv, by simp [bigMax]⟩

theorem jlink_int_nat_abs : JavaLink .int_nat_abs := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  obtain ⟨y, hy, hv, -⟩ := arms_int_nat_abs (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_fun hx hy]
  exact ⟨_, hv, by unfold bigAbs; split <;> omega⟩

theorem jlink_list_nil : JavaLink .list_nil := by
  rintro v ⟨ap, p, s, s', h⟩
  exact (arms_list_nil (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem jlink_list_cons : JavaLink .list_cons := by
  rintro hd t v ⟨ap, p, s, s', h⟩
  rw [jv_arms_list_cons (evalPrim_ok _ _ _ _ _ _ _ h)]
  rfl

theorem jlink_bool_not : JavaLink .bool_not := by
  rintro a v ⟨ap, p, s, s', h⟩
  obtain ⟨x, hx, hv, -⟩ := arms_bool_not (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx
  exact hv

theorem jlink_bool_and : JavaLink .bool_and := by
  rintro a b v ⟨ap, p, s, s', h⟩
  exact jv_arms_bool_bin (f := jAnd) (fun {_ _} => by unfold evalPrimArms; rfl) (evalPrim_ok _ _ _ _ _ _ _ h)

theorem jlink_bool_or : JavaLink .bool_or := by
  rintro a b v ⟨ap, p, s, s', h⟩
  exact jv_arms_bool_bin (f := jOr) (fun {_ _} => by unfold evalPrimArms; rfl) (evalPrim_ok _ _ _ _ _ _ _ h)

theorem jlink_string_append : JavaLink .string_append := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_string_append (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact hv

theorem jlink_prod_mk : JavaLink .prod_mk := by
  rintro a b v ⟨ap, p, s, s', h⟩
  exact (arms_prod_mk (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem jlink_prod_fst : JavaLink .prod_fst := by
  rintro a v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, rfl, rfl, -⟩ := arms_prod_fst (evalPrim_ok _ _ _ _ _ _ _ h)
  rfl

theorem jlink_prod_snd : JavaLink .prod_snd := by
  rintro a v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, rfl, rfl, -⟩ := arms_prod_snd (evalPrim_ok _ _ _ _ _ _ _ h)
  rfl

theorem jlink_except_ok : JavaLink .except_ok := by
  rintro a v ⟨ap, p, s, s', h⟩
  exact (arms_except_ok (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem jlink_except_error : JavaLink .except_error := by
  rintro a v ⟨ap, p, s, s', h⟩
  exact (arms_except_error (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem jAppend_eq {α : Type} (xs ys : List α) : jAppend xs ys = xs ++ ys := by
  unfold jAppend jIsEmpty jArrayListAddAll frozen
  cases xs <;> cases ys <;> simp

theorem jFoldl_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (acc : Val) (xs : List Val), jFoldl ap f acc xs = xs.foldlM (fun acc x => ap f [acc, x]) acc
  | _, [] => rfl
  | acc, x :: xs => by
    simp only [jFoldl, jApply, List.foldlM_cons]
    congr 1; funext a; exact jFoldl_eq ap f a xs

theorem jMapLoop_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (out xs : List Val), jMapLoop ap f out xs = (do let ys ← xs.mapM (fun x => ap f [x]); pure (out ++ ys))
  | out, [] => by simp [jMapLoop, frozen]
  | out, x :: xs => by
    simp only [jMapLoop, jApply, List.mapM_cons, bind_assoc, pure_bind, jArrayListAdd]
    congr 1; funext y
    rw [jMapLoop_eq ap f (out ++ [y]) xs]
    congr 1; funext ys
    simp

theorem jlink_list_append : JavaLink .list_append := by
  rintro xs ys v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf, seqVal] at h
  rw [jAppend_eq]
  exact (runM_pure_ok' h).1

theorem jlink_list_foldl : JavaLink .list_foldl := by
  intro ap p s s' f init xs v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf] at h
  rw [jFoldl_eq]
  simpa using h

theorem jlink_list_map : JavaLink .list_map := by
  intro ap p s s' f xs v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf, seqVal] at h
  unfold jMap
  rw [jMapLoop_eq]
  simpa using h

theorem jlink_list_reverse : JavaLink .list_reverse := by
  rintro xs v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf, seqVal] at h
  exact (runM_pure_ok' h).1

theorem jlink_list_is_empty : JavaLink .list_is_empty := by
  rintro xs v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf] at h
  exact (runM_pure_ok' h).1

theorem jlink_option_none : JavaLink .option_none := by
  rintro v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  exact (runM_pure_ok' h).1

theorem jlink_option_some : JavaLink .option_some := by
  rintro a v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  exact (runM_pure_ok' h).1

theorem jlink_option_is_some : JavaLink .option_is_some := by
  rintro o v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [optOf] at h
  exact (runM_pure_ok' h).1

theorem jlink_option_is_none : JavaLink .option_is_none := by
  rintro o v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [optOf] at h
  exact (runM_pure_ok' h).1

theorem jlink_string_eq : JavaLink .string_eq := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_string_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact hv

theorem jlink_nat_max : JavaLink .nat_max := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, by simp only [bigMax, Nat.max_def]; split <;> omega⟩

theorem jlink_nat_min : JavaLink .nat_min := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, by simp only [bigMin, Nat.min_def]; split <;> omega⟩

theorem jlink_int_neg : JavaLink .int_neg := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨y, s1, hy, rfl, -⟩ := un_arm h
  obtain ⟨hy, -⟩ := intOf_ok hy
  rw [intV_fun hx hy]; rfl

theorem jlink_option_get_d : JavaLink .option_get_d := by
  rintro o d v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [optOf] at h
  exact (runM_pure_ok' h).1

theorem jlink_nat_repr : JavaLink .nat_repr := by
  rintro a v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1]; rfl

theorem jlink_int_repr : JavaLink .int_repr := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨y, s1, hy, rfl, -⟩ := un_arm h
  obtain ⟨hy, -⟩ := intOf_ok hy
  rw [intV_fun hx hy]; rfl

theorem jlink_char_to_nat : JavaLink .char_to_nat := by
  rintro c v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [charOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, rfl⟩

theorem char_eq_iff (a b : Char) : decide (a = b) = decide (jCodePoint a = jCodePoint b) := by
  unfold jCodePoint
  by_cases h : a = b
  · simp [h]
  · have : a.toNat ≠ b.toNat := fun e => h (Char.ext (UInt32.toNat_inj.mp e))
    simp only [h, decide_false]
    symm; simp only [decide_eq_false_iff_not]; omega

theorem jlink_char_eq : JavaLink .char_eq := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_char_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv, char_eq_iff]

theorem jlink_char_lt : JavaLink .char_lt := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [charOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1]
  unfold jLt jCodePoint
  congr 2
  simp only [Char.lt_def, UInt32.lt_iff_toNat_lt, Char.toNat, Int.ofNat_lt]

theorem jlink_char_le : JavaLink .char_le := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [charOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1]
  unfold jLe jCodePoint
  congr 2
  simp only [Char.le_def, UInt32.le_iff_toNat_le, Char.toNat, Int.ofNat_le]

theorem jlink_string_length : JavaLink .string_length := by
  rintro t v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [strOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, rfl⟩

theorem jlink_list_length : JavaLink .list_length := by
  rintro xs v - ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, rfl⟩

theorem jlink_array_get_d : JavaLink .array_get_d := by
  rintro a xs i d v ha - ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rcases ha with rfl | rfl
  all_goals
    unfold evalPrimArms at h; dsimp only [arrayOf, natOf] at h
    simp only [pure_bind] at h
    rw [(runM_pure_ok' h).1]
    unfold jArrayGetD jGet? jSize bigValueOf
    rw [compare_lt]
    by_cases hi : i < xs.length
    · have : decide ((i : Int) < (xs.length : Int)) = true := by simp; omega
      simp only [this, ↓reduceIte]; simp
    · have : decide ((i : Int) < (xs.length : Int)) = false := by simp; omega
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      simp [List.getElem?_eq_none (show xs.length ≤ i by omega)]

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

theorem jlink_list_any : JavaLink .list_any := by
  intro ap p s s' f xs v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf] at h
  simp only [pure_bind] at h
  obtain ⟨bs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h2
  obtain ⟨s'', h3⟩ := jAny_prefix ap f p xs s bs _ h1
  exact ⟨s'', by rw [runM_bind_ok _ _ _ _ _ _ h3]; rfl⟩

theorem jlink_list_all : JavaLink .list_all := by
  intro ap p s s' f xs v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf] at h
  simp only [pure_bind] at h
  obtain ⟨bs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h2
  obtain ⟨s'', h3⟩ := jAll_prefix ap f p xs s bs _ h1
  exact ⟨s'', by rw [runM_bind_ok _ _ _ _ _ _ h3]; rfl⟩

theorem jlink_list_filter : JavaLink .list_filter := by
  intro ap p s s' f xs v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf, seqVal] at h
  rw [jFilterLoop_eq]
  simpa using h

theorem mapM_natOf_inv {p : Program} : ∀ (xs : List Val) (s s' : EvalState) (ns : List Nat),
    runM (xs.mapM natOf) p s = .ok (ns, s') → xs = ns.map Val.nat ∧ s' = s
  | [], s, s', ns, h => by
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h; exact ⟨rfl, rfl⟩
  | x :: xs, s, s', ns, h => by
    rw [List.mapM_cons] at h
    obtain ⟨n, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rest, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
    obtain ⟨rfl, rfl⟩ := natOf_ok h1
    obtain ⟨rfl, rfl⟩ := mapM_natOf_inv xs _ _ rest h3
    exact ⟨rfl, rfl⟩

theorem mapM_intOf_inv {p : Program} : ∀ (xs : List Val) (s s' : EvalState) (ys : List Int),
    runM (xs.mapM intOf) p s = .ok (ys, s') → IntVs xs ys
  | [], s, s', ys, h => by
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h; exact .nil
  | x :: xs, s, s', ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨n, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rest, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
    exact .cons (intOf_ok h1).1 (mapM_intOf_inv xs _ _ rest h3)

theorem forall2_intV_eq : ∀ {xs : List Val} {ys zs : List Int},
    IntVs xs ys → IntVs xs zs → ys = zs
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [intV_fun h1 h2, forall2_intV_eq t1 t2]

theorem forall2_intV_nat : ∀ (ns : List Nat), IntVs (ns.map Val.nat) (ns.map (fun n : Nat => (n : Int)))
  | [] => .nil
  | n :: ns => .cons (Or.inr ⟨n, rfl, rfl⟩) (forall2_intV_nat ns)

theorem foldl_add_cast : ∀ (ns : List Nat) (acc : Nat),
    ((ns.foldl (· + ·) acc : Nat) : Int) = (ns.map (fun n : Nat => (n : Int))).foldl bigAdd (acc : Int)
  | [], _ => rfl
  | n :: ns, acc => by
    simp only [List.foldl_cons, List.map_cons]
    rw [foldl_add_cast ns (acc + n)]; rfl

theorem foldl_add_int : ∀ (zs : List Int) (acc : Int), zs.foldl (· + ·) acc = zs.foldl bigAdd acc
  | [], _ => rfl
  | z :: zs, acc => by simp only [List.foldl_cons]; exact foldl_add_int zs (acc + z)

theorem jlink_list_sum : JavaLink .list_sum := by
  rintro xs zs v hz ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf] at h
  simp only [pure_bind] at h
  cases hz with
  | nil =>
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    exact Or.inr ⟨0, rfl, rfl⟩
  | @cons a x rest xs' ha hr =>
    rcases ha with rfl | ⟨n, rfl, rfl⟩
    · simp only at h
      obtain ⟨ys, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨rfl, -⟩ := runM_pure_ok' h2
      rw [forall2_intV_eq (.cons (Or.inl rfl) hr) (mapM_intOf_inv _ _ _ ys h1)]
      exact Or.inl (by rw [jSum, foldl_add_int])
    · simp only at h
      obtain ⟨ns, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨rfl, -⟩ := runM_pure_ok' h2
      obtain ⟨hxs, -⟩ := mapM_natOf_inv _ _ _ ns h1
      have hz : IntVs (Val.nat n :: rest) ((n : Int) :: xs') := .cons (Or.inr ⟨n, rfl, rfl⟩) hr
      rw [hxs] at hz
      rw [forall2_intV_eq hz (forall2_intV_nat ns)]
      exact Or.inr ⟨_, rfl, by rw [jSum]; simpa using (foldl_add_cast ns 0).symm⟩

theorem charOfNat_toNat (n : Nat) : (Char.ofNat n).toNat = if n.isValidChar then n else 0 := by
  unfold Char.ofNat
  by_cases h : n.isValidChar
  · simp only [h, ↓reduceDIte, ↓reduceIte]; rfl
  · simp only [h, ↓reduceDIte, ↓reduceIte]; rfl

theorem jlink_char_of_nat : JavaLink .char_of_nat := by
  rintro n v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  refine ⟨_, (runM_pure_ok' h).1, ?_⟩
  rw [jCodePoint.eq_1, charOfNat_toNat, jCharOfNat.eq_1, jBitLengthGt31.eq_1, jIntValue.eq_1]
  by_cases hv : n.isValidChar
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)]
    simp only [Nat.isValidChar] at hv
    have h1 : decide (2147483648 ≤ (n : Int)) = false := by simp; omega
    rw [h1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
    simp only [Nat.isValidChar] at hv
    split
    · rfl
    · rename_i hb
      have : (n : Int) < 2147483648 := by simpa using hb
      simp only
      split <;> omega

theorem jlink_string_push : JavaLink .string_push := by
  rintro a c v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [strOf, charOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1, jConcat.eq_1, jCharToString.eq_1, String.push_eq_append]

theorem jlink_list_head_d : JavaLink .list_head_d := by
  rintro xs d v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1, jHeadD.eq_1, jIsEmpty.eq_1, jGetFirst.eq_1]
  cases xs <;> rfl

theorem jlink_array_push : JavaLink .array_push := by
  rintro a xs x v ha ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rcases ha with rfl | rfl <;>
  · unfold evalPrimArms at h; dsimp only [arrayOf] at h
    simp only [pure_bind] at h
    rw [(runM_pure_ok' h).1, jPush.eq_1, jAddAllAdd.eq_1]
    simp

theorem jlink_option_map : JavaLink .option_map := by
  intro ap p s s' f o v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [optOf] at h
  cases o <;> simpa [jOptMap, jOptOf, jOptEmpty, jApply] using h

theorem compare_lt_rev (a b : Int) : jLt 0 (bigCompareTo a b) = decide (b < a) := by
  unfold jLt bigCompareTo; split <;> (try split) <;> simp_all <;> omega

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

theorem run_nat_shl {a b : Nat} {v : Val} (h : Ran .nat_shl [.nat a, .nat b] v) : v = .nat (a * 2 ^ b) := by
  obtain ⟨ap, p, s, s', h⟩ := h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1, show a.shiftLeft b = a <<< b from rfl, Nat.shiftLeft_eq]

theorem run_nat_shr {a b : Nat} {v : Val} (h : Ran .nat_shr [.nat a, .nat b] v) : v = .nat (a / 2 ^ b) := by
  obtain ⟨ap, p, s, s', h⟩ := h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1, show a.shiftRight b = a >>> b from rfl, Nat.shiftRight_eq_div_pow]

theorem run_nat_pow {a b : Nat} {v : Val} (h : Ran .nat_pow [.nat a, .nat b] v) : v = .nat (a ^ b) := by
  obtain ⟨ap, p, s, s', h⟩ := h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1]; rfl

theorem jlink_nat_shl : JavaLink .nat_shl := by
  intro a b v h
  rw [run_nat_shl h]
  refine ⟨fun r hr => ⟨_, rfl, ?_⟩, fun _ => ⟨_, rfl, by rw [bigShiftLeft.eq_1]; push_cast; rfl⟩⟩
  rw [jRtShiftLeft.eq_1, bigSignum.eq_1] at hr
  by_cases ha : a = 0
  · subst ha; simp at hr; rw [← hr]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by split <;> (try split) <;> simp_all <;> omega))] at hr
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨rfl, -⟩ := jSmallCount_some hn
    rw [bigShiftLeft.eq_1]; push_cast; rfl

theorem jlink_nat_shr : JavaLink .nat_shr := by
  intro a b v ha h
  rw [run_nat_shr h]
  refine ⟨⟨_, rfl, ?_⟩, fun _ => ⟨_, rfl, by rw [bigShiftRight.eq_1]; push_cast; rfl⟩⟩
  rw [jRtShiftRight.eq_1, compare_lt_rev]
  by_cases hb : 2147483647 < b
  · have hd : decide ((2147483647 : Int) < (b : Int)) = true := by simp; omega
    rw [hd, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show 2147483647 ≤ b by omega)
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha hp)]; rfl
  · have hd : decide ((2147483647 : Int) < (b : Int)) = false := by simp; omega
    rw [hd, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
      jIntValue_small (by omega) (by omega), bigShiftRight.eq_1]
    push_cast; rfl

theorem jlink_nat_pow : JavaLink .nat_pow := by
  intro a b v h
  rw [run_nat_pow h]
  refine ⟨fun r hr => ⟨_, rfl, ?_⟩, fun _ => ⟨_, rfl, by rw [bigPow.eq_1]; push_cast; rfl⟩⟩
  rw [jRtNatPow.eq_1, bigSignum.eq_1, bigSignum.eq_1] at hr
  by_cases hb : b = 0
  · subst hb; simp at hr; rw [← hr]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by split <;> (try split) <;> simp_all <;> omega))] at hr
    by_cases ha : a = 0 ∨ a = 1
    · rcases ha with rfl | rfl
      · simp at hr; rw [← hr]; simp [Nat.zero_pow (Nat.pos_of_ne_zero hb)]
      · simp at hr; rw [← hr]; simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by split <;> (try split) <;> simp_all <;> omega))] at hr
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨rfl, -⟩ := jSmallCount_some hn
      rw [bigPow.eq_1]; push_cast; rfl

theorem compare_ge (a b : Int) : jLe 0 (bigCompareTo a b) = decide (b ≤ a) := by
  unfold jLe bigCompareTo; split <;> (try split) <;> simp_all <;> omega

theorem jClampStop_eq (xs : List Val) (hx : JHostLen xs.length) (k : Nat) :
    jClampStop xs k = (min k xs.length : Nat) := by
  rw [jClampStop.eq_1, compare_ge, bigValueOf, jSize]
  unfold JHostLen at hx
  by_cases hk : xs.length ≤ k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega))]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)), jIntValue_small (by omega) (by omega)]
    omega

theorem jArrayFoldlLoop_eq (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) (fin : Nat)
    (hf : fin ≤ xs.length) : ∀ (n i : Nat) (acc : Val), fin - i = n →
    jArrayFoldlLoop ap f xs fin i acc = ((xs.drop i).take (fin - i)).foldlM (fun acc x => ap f [acc, x]) acc
  | 0, i, acc, hn => by
    rw [jArrayFoldlLoop, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      show fin - i = 0 by omega, List.take_zero]
    rfl
  | n + 1, i, acc, hn => by
    rw [jArrayFoldlLoop, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hi : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons hi, show fin - i = (fin - (i + 1)) + 1 by omega, List.take_succ_cons,
      List.foldlM_cons]
    simp only [jApply, jGet?, Int.toNat_natCast, List.getElem?_eq_getElem hi, Option.getD_some]
    congr 1; funext a
    have := jArrayFoldlLoop_eq ap f xs fin hf n (i + 1) a (by omega)
    rw [← this]; rfl

theorem range_sub (xs : List Val) (i j : Nat) :
    (xs.drop (min i xs.length)).take (min j xs.length - min i xs.length) = (xs.drop i).take (j - i) := by
  by_cases hi : xs.length ≤ i
  · rw [List.drop_of_length_le (by omega), List.drop_of_length_le hi]; simp
  · rw [Nat.min_eq_left (by omega : i ≤ xs.length), List.take_eq_take_iff, List.length_drop]
    omega

theorem jlink_array_foldl : JavaLink .array_foldl := by
  intro ap p s s' f init a xs i j v ha hx h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have hsub : runM (((xs.drop i).take (j - i)).foldlM (fun acc x => ap f [acc, x]) init) p s = .ok (v, s') := by
    rcases ha with rfl | rfl
    all_goals
      unfold evalPrimArms at h; dsimp only [arrayOf, natOf] at h
      simpa using h
  refine ⟨?_, ?_⟩
  · rw [jArrayFoldl.eq_1, jClampStop_eq xs hx, jClampStop_eq xs hx,
      jArrayFoldlLoop_eq ap f xs _ (Nat.min_le_right _ _) _ _ _ rfl]
    rw [range_sub]; exact hsub
  · rintro rfl rfl
    rw [jFoldl_eq]
    simpa using hsub

theorem jlink_array_extract : JavaLink .array_extract := by
  rintro a xs i j v ha hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have hv : v = .array (xs.toArray.extract i j) := by
    rcases ha with rfl | rfl
    all_goals
      unfold evalPrimArms at h; dsimp only [arrayOf, natOf] at h
      simp only [pure_bind] at h
      exact (runM_pure_ok' h).1
  subst hv
  have hl : (xs.toArray.extract i j).toList = (xs.drop i).take (j - i) := by
    simp
  refine ⟨?_, ?_⟩
  · congr 1; apply Array.ext'
    rw [hl, List.toList_toArray, jExtract.eq_1, jClampStop_eq xs hx, jClampStop_eq xs hx, ← range_sub]
    simp only [jLe, jListOf, jSubList, Int.toNat_natCast]
    by_cases hle : min j xs.length ≤ min i xs.length
    · have hd : decide (((min j xs.length : Nat) : Int) ≤ ((min i xs.length : Nat) : Int)) = true := by
        simp only [decide_eq_true_eq]; omega
      simp only [hd, ↓reduceIte]
      rw [show min j xs.length - min i xs.length = 0 by omega, List.take_zero]
    · have hd : decide (((min j xs.length : Nat) : Int) ≤ ((min i xs.length : Nat) : Int)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      congr 1
      omega
  · rintro rfl rfl
    congr 1; apply Array.ext'
    rw [hl]; simp

/-- **Every primitive of the table is linked.** -/
theorem javaLink_of_linked {op : Prim} (h : javaLinked op = true) : JavaLink op := by
  cases op
  case nat_add => exact jlink_nat_add
  case nat_sub => exact jlink_nat_sub
  case nat_mul => exact jlink_nat_mul
  case nat_div => exact jlink_nat_div
  case nat_mod => exact jlink_nat_mod
  case nat_eq => exact jlink_nat_eq
  case nat_lt => exact jlink_nat_lt
  case nat_le => exact jlink_nat_le
  case int_add => exact jlink_int_add
  case int_sub => exact jlink_int_sub
  case int_mul => exact jlink_int_mul
  case int_div => exact jlink_int_div
  case int_mod => exact jlink_int_mod
  case int_eq => exact jlink_int_eq
  case int_lt => exact jlink_int_lt
  case int_le => exact jlink_int_le
  case int_of_nat => exact jlink_int_of_nat
  case int_to_nat => exact jlink_int_to_nat
  case int_nat_abs => exact jlink_int_nat_abs
  case list_nil => exact jlink_list_nil
  case list_cons => exact jlink_list_cons
  case bool_not => exact jlink_bool_not
  case bool_and => exact jlink_bool_and
  case bool_or => exact jlink_bool_or
  case string_append => exact jlink_string_append
  case prod_mk => exact jlink_prod_mk
  case prod_fst => exact jlink_prod_fst
  case prod_snd => exact jlink_prod_snd
  case except_ok => exact jlink_except_ok
  case except_error => exact jlink_except_error
  case list_append => exact jlink_list_append
  case list_foldl => exact jlink_list_foldl
  case list_map => exact jlink_list_map
  case list_reverse => exact jlink_list_reverse
  case list_is_empty => exact jlink_list_is_empty
  case option_none => exact jlink_option_none
  case option_some => exact jlink_option_some
  case option_is_some => exact jlink_option_is_some
  case option_is_none => exact jlink_option_is_none
  case string_eq => exact jlink_string_eq
  case nat_max => exact jlink_nat_max
  case nat_min => exact jlink_nat_min
  case int_neg => exact jlink_int_neg
  case option_get_d => exact jlink_option_get_d
  case nat_repr => exact jlink_nat_repr
  case int_repr => exact jlink_int_repr
  case char_to_nat => exact jlink_char_to_nat
  case char_eq => exact jlink_char_eq
  case char_lt => exact jlink_char_lt
  case char_le => exact jlink_char_le
  case string_length => exact jlink_string_length
  case list_length => exact jlink_list_length
  case array_get_d => exact jlink_array_get_d
  case list_any => exact jlink_list_any
  case list_all => exact jlink_list_all
  case list_filter => exact jlink_list_filter
  case list_sum => exact jlink_list_sum
  case char_of_nat => exact jlink_char_of_nat
  case string_push => exact jlink_string_push
  case list_head_d => exact jlink_list_head_d
  case array_push => exact jlink_array_push
  case option_map => exact jlink_option_map
  case nat_shl => exact jlink_nat_shl
  case nat_shr => exact jlink_nat_shr
  case nat_pow => exact jlink_nat_pow
  case array_foldl => exact jlink_array_foldl
  case array_extract => exact jlink_array_extract
  case uint w op =>
    have hop : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "div" ∨ op = "mod" ∨ op = "eq" ∨
        op = "lt" ∨ op = "le" ∨ op = "to_nat" ∨ op = "of_nat" := by
      simp [javaLinked, javaLinkedPrims] at h
      grind
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact jlink_uint_add w
    · exact jlink_uint_sub w
    · exact jlink_uint_mul w
    · exact jlink_uint_div w
    · exact jlink_uint_mod w
    · exact jlink_uint_eq w
    · exact jlink_uint_lt w
    · exact jlink_uint_le w
    · exact jlink_uint_to_nat w
    · exact jlink_uint_of_nat w
  case sint w op =>
    have hop : w = 64 ∧ (op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "eq" ∨ op = "lt" ∨ op = "le") := by
      simp [javaLinked, javaLinkedPrims] at h <;> grind
    obtain ⟨rfl, hop⟩ := hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
    · exact jlink_sint64_add
    · exact jlink_sint64_sub
    · exact jlink_sint64_mul
    · exact jlink_sint64_eq
    · exact jlink_sint64_lt
    · exact jlink_sint64_le
  all_goals first | exact absurd h (by decide) | simp [javaLinked, javaLinkedPrims] at h

end Correctness.EndToEnd

/-- info: 'Correctness.EndToEnd.javaLink_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.javaLink_of_linked
