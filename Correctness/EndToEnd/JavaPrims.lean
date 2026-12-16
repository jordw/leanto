import Correctness.EndToEnd.JavaModels
import Correctness.Target.TS.IRInv
import Correctness.EndToEnd.JavaUIntCmp
import Correctness.EndToEnd.JavaUIntDiv
import Correctness.EndToEnd.JavaSInt
import Correctness.EndToEnd.JavaSort
import Correctness.EndToEnd.JavaUBits
import Correctness.EndToEnd.JavaSIntConv
import Correctness.EndToEnd.JavaFloat
import Correctness.EndToEnd.JavaMisc
import Correctness.EndToEnd.JavaIndex
import Correctness.EndToEnd.JavaString
import Correctness.EndToEnd.JavaBounded
import Correctness.EndToEnd.JavaMore
import Correctness.EndToEnd.JavaFloatInt
import Correctness.EndToEnd.JavaFloatSci
import Correctness.EndToEnd.JavaMaps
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
  | .map_empty => JLMapEmpty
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
  | .array_size => JLArraySize
  | .list_head => JLListHead
  | .list_last => JLListLast
  | .list_take => JLListTake
  | .list_dropn => JLListDropn
  | .list_erase_idx => JLListEraseIdx
  | .array_set => JLArraySet
  | .list_range => JLListRange
  | .list_zip => JLListZip
  | .nat_land => JNatBin .nat_land bigAnd
  | .nat_lor => JNatBin .nat_lor bigOr
  | .nat_xor => JNatBin .nat_xor bigXor
  | .list_find => JLListFind
  | .list_zip_with => JLListZipWith
  | .list_foldr => JLListFoldr
  | .list_partition => JLListPartition
  | .list_filter_map => JLListFilterMap
  | .array_modify => JLArrayModify
  | .array_any => JLArrayAny
  | .array_all => JLArrayAll
  | .array_filter => JLArrayFilter
  | .list_merge_sort => JLListMergeSort
  | .string_singleton => JLStringSingleton
  | .string_intercalate => JLStringIntercalate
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
  | .uint w "and" => JUBin "and" w jLAnd
  | .uint w "or" => JUBin "or" w jLOr
  | .uint w "xor" => JUBin "xor" w jLXor
  | .uint w "shl" => JUBin "shl" w fun x y => jUWrap w (jLShl x (jUCount w y))
  | .uint w "shr" => JUBin "shr" w fun x y => jLUShr x (jUCount w y)
  | .uint w "not" => wOk w → ∀ (a : Nat), a < 2 ^ w → ∀ v, URan (.uint w "not") [.uint w a] v →
      ∃ r, v = .uint w r ∧ jlong r = jUWrap w (jLNot (jlong a))
  -- `Int64` (Correctness/EndToEnd/JavaSInt.lean)
  | .sint 64 "add" => JSBin "add" fun x y => jSintSignExtend (jLAdd x y) 64
  | .sint 64 "sub" => JSBin "sub" fun x y => jSintSignExtend (jLSub x y) 64
  | .sint 64 "mul" => JSBin "mul" fun x y => jSintSignExtend (jLMul x y) 64
  | .sint 64 "eq" => JSRel "eq" jLEq
  | .sint 64 "lt" => JSRel "lt" jULtL
  | .sint 64 "le" => JSRel "le" jULeL
  | .sint 64 "div" => JSBin "div" fun x y => jSintSignExtend (jSintDiv x y 64) 64
  | .sint 64 "mod" => JSBin "mod" fun x y => jSintSignExtend (jSintMod x y 64) 64
  -- `Int8`..`Int32` (Correctness/EndToEnd/JavaSIntW.lean), conversions (JavaSIntConv.lean)
  | .sint w "add" => JSBinW w "add" fun x y => jSintSignExtend (jLAdd x y) w
  | .sint w "sub" => JSBinW w "sub" fun x y => jSintSignExtend (jLSub x y) w
  | .sint w "mul" => JSBinW w "mul" fun x y => jSintSignExtend (jLMul x y) w
  | .sint w "div" => JSBinW w "div" fun x y => jSintSignExtend (jSintDiv x y w) w
  | .sint w "mod" => JSBinW w "mod" fun x y => jSintSignExtend (jSintMod x y w) w
  | .sint w "eq" => JSRelW w "eq" jLEq
  | .sint w "lt" => JSRelW w "lt" jULtL
  | .sint w "le" => JSRelW w "le" jULeL
  | .sint w "to_int" => JSToInt w
  | .sint w "to_nat" => JSToNat w
  | .sint w "of_nat" => JSOfNat w
  | .sint w "of_int" => JSOfInt w
  | .sint s "to_sint8" => JSConv s 8 "to_sint8"
  | .sint s "to_sint16" => JSConv s 16 "to_sint16"
  | .sint s "to_sint32" => JSConv s 32 "to_sint32"
  | .sint s "to_sint64" => JSConv s 64 "to_sint64"
  | .sint w "neg" => JSNeg w
  -- Correctness/EndToEnd/JavaMisc.lean
  | .enum_eq => JLEnumEq
  | .bool_eq => JLBoolEq
  | .array_get => JLArrayGet
  | .list_get_bang => JLListGetBang
  | .panic_unless => JLPanicUnless
  | .string_to_list => JLStringToList
  | .string_of_list => JLStringOfList
  | .string_to_utf8 => JLStringToUtf8
  | .char_val => JLCharVal
  | .array_empty => JLArrayEmpty
  -- Correctness/EndToEnd/JavaIndex.lean
  | .array_erase_idx_bang => JLArrayEraseIdxBang
  | .index_zero => JLIndexZero
  | .index_add => JLIndexAdd
  | .index_lt => JLIndexLt
  | .list_done => JLListDone
  | .list_at => JLListAt
  | .n53_to_nat => JLN53ToNat
  | .string_lt => JLStringLt
  | .n53_add => JN53Bin .n53_add jAddN53
  | .n53_sub => JN53Bin .n53_sub jSubN53
  | .n53_min => JN53Bin .n53_min jMathMin
  | .n53_max => JN53Bin .n53_max jMathMax
  | .n53_eq => JN53Rel .n53_eq jLEq
  | .n53_lt => JN53Rel .n53_lt jULtL
  | .n53_le => JN53Rel .n53_le jULeL
  | .i53_add => JI53Bin .i53_add jAddI53
  | .i53_sub => JI53Bin .i53_sub jSubI53
  | .i53_min => JI53Bin .i53_min jMathMin
  | .i53_max => JI53Bin .i53_max jMathMax
  | .i53_eq => JI53Rel .i53_eq jLEq
  | .i53_lt => JI53Rel .i53_lt jULtL
  | .i53_le => JI53Rel .i53_le jULeL
  | .n53_lit => JLN53Lit
  | .i53_lit => JLI53Lit
  | .n53_of_nat => JLN53OfNat
  | .i53_of_int => JLI53OfInt
  | .i53_of_nat => JLI53OfNat
  | .n53_to_i53 => JLN53ToI53
  | .i53_to_n53 => JLI53ToN53
  | .i53_to_int => JLI53ToInt
  | .i53_neg => JLI53Neg
  | .panic => JLPanic
  | .list_replicate => JLListReplicate
  | .array_to_list => JLArrayToList
  | .list_zip_idx => JLListZipIdx
  -- `double` (Correctness/EndToEnd/JavaFloat.lean)
  | .float .add => JFBin .add jFloatAdd
  | .float .sub => JFBin .sub jFloatSub
  | .float .mul => JFBin .mul jFloatMul
  | .float .div => JFBin .div jFloatDiv
  | .float .neg => (∀ x : Float, x.isNaN = true → (Float.neg x).isNaN = true) → JFUn .neg jFloatNeg
  | .float .floor => JFUn .floor jFloatFloor
  | .float .ceil => JFUn .ceil jFloatCeil
  | .float .abs => JFUn .abs jFloatAbs
  | .float .sqrt => JFUn .sqrt jFloatSqrt
  | .float .eq => JFRel .eq jDEq
  | .float .lt => JFRel .lt jDLt
  | .float .le => JFRel .le jDLe
  | .float .is_nan => JFPred .is_nan Float.isNaN
  | .float .is_inf => JFPred .is_inf Float.isInf
  | .float .is_finite => JFPred .is_finite Float.isFinite
  | .float .to_bits => JFToBits
  | .float .of_bits => JFOfBits
  | .float .from_uint8 => JFFromU 8 .from_uint8 jFloatFromUint8
  | .float .from_uint16 => JFFromU 16 .from_uint16 jFloatFromUint16
  | .float .from_uint32 => JFFromU 32 .from_uint32 jFloatFromUint32
  | .float .from_uint64 => JFFromU 64 .from_uint64 jFloatFromUint64
  | .float .from_int8 => JFFromS 8 .from_int8
  | .float .from_int16 => JFFromS 16 .from_int16
  | .float .from_int32 => JFFromS 32 .from_int32
  | .float .from_int64 => JFFromS 64 .from_int64
  | .float .to_int8 => JFToInt .to_int8 8
  | .float .to_int16 => JFToInt .to_int16 16
  | .float .to_int32 => JFToInt .to_int32 32
  | .float .to_int64 => JFToInt .to_int64 64
  | .float .of_scientific => JLFloatOfScientific
  | _ => False

/-- Under a `!`, the printer writes `a.compareTo(b) < 0` as `a.compareTo(b) >= 0`. -/
theorem not_compare_lt (a b : Int) : jNot (jLt (bigCompareTo a b) 0) = jGe (bigCompareTo a b) 0 := by
  unfold jNot jLt jGe; by_cases h : bigCompareTo a b < 0 <;> simp [h] <;> omega

/-- Under a `!`, the printer writes `a.compareTo(b) <= 0` as `a.compareTo(b) > 0`. -/
theorem not_compare_le (a b : Int) : jNot (jLe (bigCompareTo a b) 0) = jGt (bigCompareTo a b) 0 := by
  unfold jNot jLe jGt; by_cases h : bigCompareTo a b ≤ 0 <;> simp [h] <;> omega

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

set_option maxRecDepth 10000 in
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
  case map_empty => exact jlink_map_empty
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
  case array_size => exact jlink_array_size
  case list_head => exact jlink_list_head
  case list_last => exact jlink_list_last
  case list_take => exact jlink_list_take
  case list_dropn => exact jlink_list_dropn
  case list_erase_idx => exact jlink_list_erase_idx
  case array_set => exact jlink_array_set
  case list_range => exact jlink_list_range
  case list_zip => exact jlink_list_zip
  case nat_land => exact jlink_nat_land
  case nat_lor => exact jlink_nat_lor
  case nat_xor => exact jlink_nat_xor
  case list_find => exact jlink_list_find
  case list_zip_with => exact jlink_list_zip_with
  case list_foldr => exact jlink_list_foldr
  case list_partition => exact jlink_list_partition
  case list_filter_map => exact jlink_list_filter_map
  case array_modify => exact jlink_array_modify
  case array_any => exact jlink_array_any
  case array_all => exact jlink_array_all
  case array_filter => exact jlink_array_filter
  case list_merge_sort => exact jlink_list_merge_sort
  case string_singleton => exact jlink_string_singleton
  case string_intercalate => exact jlink_string_intercalate
  case enum_eq => exact jlink_enum_eq
  case bool_eq => exact jlink_bool_eq
  case array_get => exact jlink_array_get
  case list_get_bang => exact jlink_list_get_bang
  case panic_unless => exact jlink_panic_unless
  case string_to_list => exact jlink_string_to_list
  case string_of_list => exact jlink_string_of_list
  case string_to_utf8 => exact jlink_string_to_utf8
  case char_val => exact jlink_char_val
  case array_empty => exact jlink_array_empty
  case array_erase_idx_bang => exact jlink_array_erase_idx_bang
  case index_zero => exact jlink_index_zero
  case index_add => exact jlink_index_add
  case index_lt => exact jlink_index_lt
  case list_done => exact jlink_list_done
  case list_at => exact jlink_list_at
  case n53_to_nat => exact jlink_n53_to_nat
  case string_lt => exact jlink_string_lt
  case n53_add => exact jlink_n53_add
  case n53_sub => exact jlink_n53_sub
  case n53_min => exact jlink_n53_min
  case n53_max => exact jlink_n53_max
  case n53_eq => exact jlink_n53_eq
  case n53_lt => exact jlink_n53_lt
  case n53_le => exact jlink_n53_le
  case i53_add => exact jlink_i53_add
  case i53_sub => exact jlink_i53_sub
  case i53_min => exact jlink_i53_min
  case i53_max => exact jlink_i53_max
  case i53_eq => exact jlink_i53_eq
  case i53_lt => exact jlink_i53_lt
  case i53_le => exact jlink_i53_le
  case n53_lit => exact jlink_n53_lit
  case i53_lit => exact jlink_i53_lit
  case n53_of_nat => exact jlink_n53_of_nat
  case i53_of_int => exact jlink_i53_of_int
  case i53_of_nat => exact jlink_i53_of_nat
  case n53_to_i53 => exact jlink_n53_to_i53
  case i53_to_n53 => exact jlink_i53_to_n53
  case i53_to_int => exact jlink_i53_to_int
  case i53_neg => exact jlink_i53_neg
  case panic => exact jlink_panic
  case list_replicate => exact jlink_list_replicate
  case array_to_list => exact jlink_array_to_list
  case list_zip_idx => exact jlink_list_zip_idx
  case float fop =>
    cases fop
    case add => exact jlink_float_add
    case sub => exact jlink_float_sub
    case mul => exact jlink_float_mul
    case div => exact jlink_float_div
    case neg => exact jlink_float_neg
    case floor => exact jlink_float_floor
    case ceil => exact jlink_float_ceil
    case abs => exact jlink_float_abs
    case sqrt => exact jlink_float_sqrt
    case eq => exact jlink_float_eq
    case lt => exact jlink_float_lt
    case le => exact jlink_float_le
    case is_nan => exact jlink_float_is_nan
    case is_inf => exact jlink_float_is_inf
    case is_finite => exact jlink_float_is_finite
    case to_bits => exact jlink_float_to_bits
    case of_bits => exact jlink_float_of_bits
    case from_uint8 => exact jlink_float_from_uint8
    case from_uint16 => exact jlink_float_from_uint16
    case from_uint32 => exact jlink_float_from_uint32
    case from_uint64 => exact jlink_float_from_uint64
    case from_int8 => exact jlink_float_from_int8
    case from_int16 => exact jlink_float_from_int16
    case from_int32 => exact jlink_float_from_int32
    case from_int64 => exact jlink_float_from_int64
    case to_int8 => exact jlink_float_to_int8
    case to_int16 => exact jlink_float_to_int16
    case to_int32 => exact jlink_float_to_int32
    case to_int64 => exact jlink_float_to_int64
    case of_scientific => exact jlink_float_of_scientific
    all_goals simp [javaLinked, javaLinkedPrims] at h
  case uint w op =>
    have hop : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "div" ∨ op = "mod" ∨ op = "eq" ∨
        op = "lt" ∨ op = "le" ∨ op = "to_nat" ∨ op = "of_nat" ∨ op = "and" ∨ op = "or" ∨ op = "xor" ∨
        op = "shl" ∨ op = "shr" ∨ op = "not" := by
      simp [javaLinked, javaLinkedPrims] at h
      grind
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact jlink_uint_and w
    · exact jlink_uint_or w
    · exact jlink_uint_xor w
    · exact jlink_uint_shl w
    · exact jlink_uint_shr w
    · exact jlink_uint_not w
  case sint w op =>
    have hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := by
      simp [javaLinked, javaLinkedPrims] at h <;> grind
    have hop : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "div" ∨ op = "mod" ∨ op = "eq" ∨ op = "lt" ∨ op = "le" ∨ op = "to_int" ∨ op = "to_nat" ∨ op = "of_nat" ∨ op = "of_int" ∨ op = "to_sint8" ∨ op = "to_sint16" ∨ op = "to_sint32" ∨ op = "to_sint64" ∨ op = "neg" := by
      simp [javaLinked, javaLinkedPrims] at h <;> grind
    rcases hw with rfl | rfl | rfl | rfl <;>
      rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact jlink_sint8_add
    · exact jlink_sint8_sub
    · exact jlink_sint8_mul
    · exact jlink_sint8_div
    · exact jlink_sint8_mod
    · exact jlink_sint8_eq
    · exact jlink_sint8_lt
    · exact jlink_sint8_le
    · exact jlink_sint8_to_int
    · exact jlink_sint8_to_nat
    · exact jlink_sint8_of_nat
    · exact jlink_sint8_of_int
    · exact jlink_sint8_to_sint8
    · exact jlink_sint8_to_sint16
    · exact jlink_sint8_to_sint32
    · exact jlink_sint8_to_sint64
    · exact jlink_sint8_neg
    · exact jlink_sint16_add
    · exact jlink_sint16_sub
    · exact jlink_sint16_mul
    · exact jlink_sint16_div
    · exact jlink_sint16_mod
    · exact jlink_sint16_eq
    · exact jlink_sint16_lt
    · exact jlink_sint16_le
    · exact jlink_sint16_to_int
    · exact jlink_sint16_to_nat
    · exact jlink_sint16_of_nat
    · exact jlink_sint16_of_int
    · exact jlink_sint16_to_sint8
    · exact jlink_sint16_to_sint16
    · exact jlink_sint16_to_sint32
    · exact jlink_sint16_to_sint64
    · exact jlink_sint16_neg
    · exact jlink_sint32_add
    · exact jlink_sint32_sub
    · exact jlink_sint32_mul
    · exact jlink_sint32_div
    · exact jlink_sint32_mod
    · exact jlink_sint32_eq
    · exact jlink_sint32_lt
    · exact jlink_sint32_le
    · exact jlink_sint32_to_int
    · exact jlink_sint32_to_nat
    · exact jlink_sint32_of_nat
    · exact jlink_sint32_of_int
    · exact jlink_sint32_to_sint8
    · exact jlink_sint32_to_sint16
    · exact jlink_sint32_to_sint32
    · exact jlink_sint32_to_sint64
    · exact jlink_sint32_neg
    · exact jlink_sint64_add
    · exact jlink_sint64_sub
    · exact jlink_sint64_mul
    · exact jlink_sint64_div
    · exact jlink_sint64_mod
    · exact jlink_sint64_eq
    · exact jlink_sint64_lt
    · exact jlink_sint64_le
    · exact jlink_sint64_to_int
    · exact jlink_sint64_to_nat
    · exact jlink_sint64_of_nat
    · exact jlink_sint64_of_int
    · exact jlink_sint64_to_sint8
    · exact jlink_sint64_to_sint16
    · exact jlink_sint64_to_sint32
    · exact jlink_sint64_to_sint64
    · exact jlink_sint64_neg
  all_goals first | exact absurd h (by decide) | simp [javaLinked, javaLinkedPrims] at h

end Correctness.EndToEnd

/-- info: 'Correctness.EndToEnd.javaLink_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.javaLink_of_linked
