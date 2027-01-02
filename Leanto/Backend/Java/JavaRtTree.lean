import Leanto.Backend.Java.JavaAst
/-!
# The runtime of Java, as a tree

What generated Java calls: a method for each operation that has no operator of its own, the types that hold something, and the checks. Rt.java is the
text of it (JavaAst.lean). JavaRt.lean has what the proofs say something of.
-/
namespace Leanto.Backend.Java.Rt
namespace Source
open Ast

/-! ## Words for it -/

def int : Ty := .name "int"
def bool : Ty := .name "boolean"
def long : Ty := .name "long"
def string : Ty := .name "String"
def big : Ty := .name "BigInteger"
def object : Ty := .name "Object"
def objects : Ty := .arr object
def A : Ty := .name "A"
def listT (t : Ty) : Ty := .app "List" [t]
def arrayT (t : Ty) : Ty := .app "Array" [t]
def mapT (k v : Ty) : Ty := .app "Map" [k, v]
def testT (t : Ty) : Ty := .app "Predicate" [t]
/-- A variable, or what a class has: `Math.min`. -/
def v (x : String) : E := .id x
def null : E := .id "null"
def no : E := .id "false"
def yes : E := .id "true"
def zero : E := .id "BigInteger.ZERO"
def one : E := .id "BigInteger.ONE"
/-- `f(es)`, `e.m(es)` -/
def call (f : String) (es : List E) : E := .call (.id f) es
def on (e : E) (m : String) (es : List E := []) : E := .call (.mem e m) es
def newArray (e : E) : E := .new "Array" true [e]
def newList (a l : E) : E := .new "List" true [a, l]
def isNull (e : E) : E := .bin "==" e null
def notNull (e : E) : E := .bin "!=" e null
def or (a b : E) : E := .bin "||" a b
def and (a b : E) : E := .bin "&&" a b
def not (e : E) : E := .un "!" e
def set (x : String) (e : E) : S := .set (.id x) e
/-- `x = x + e` -/
def add (x : String) (e : E) : S := set x (.bin "+" (v x) e)
def when_ (q : E) (e : E) : S := .ifS q [.ret e] []
/-- `while (l != null) { b l = l.tail; }` -/
def down (l : String) (b : List S) : S := .whileS (notNull (v l)) (b ++ [set l (.mem (v l) "tail")])
def method (name : String) (gives : Ty) (params : List (String × Ty)) (body : List S) (doc : List String := []) (generics : List String := []) (mods := "public static") (notes : List String := []) : Item :=
  .method { doc, notes, mods, generics, gives, name, params, body }
/-- One that a class of Java's has. -/
def own (name : String) (gives : Ty) (params : List (String × Ty)) (body : List S) (notes : List String := []) : Item := method name gives params body (mods := "public") (notes := "@Override" :: notes)
/-- Of any number of arguments. -/
def many : List String := ["@SafeVarargs", "@SuppressWarnings(\"varargs\")"]

/-! ## What it has -/

def types : List Item := [
  .record ["A list that is not empty; `null` is the empty list."] "public record" "List" ["A"] [("head", A), ("tail", listT A)] [.app "Iterable" [A]] [
    method "of" (listT A) [("xs", .dots A)] [.ret (call "copyOf" [call "Arrays.asList" [v "xs"]])] (doc := ["The elements as a list."]) (generics := ["A"]) (notes := many),
    method "copyOf" (listT A) [("xs", .app "Collection" [.sub A])] [.ret (call "listOf" [call "Array.copyOf" [v "xs"]])] (doc := ["The elements of `xs` as a list."]) (generics := ["A"]),
    own "iterator" (.app "Iterator" [A]) [] [.ret (on (call "array" [v "this"]) "iterator")],
    -- (a record's own versions would call themselves once for each element)
    own "equals" bool [("o", object)] [
      .ifS (not (.is (v "o") (.app "List" [.any]) (some "b"))) [.ret no] [],
      .decl "a" (.app "List" [.any]) (some (v "this")),
      .whileS (and (notNull (v "a")) (notNull (v "b"))) [
        when_ (.bin "==" (v "a") (v "b")) yes,
        when_ (not (call "Objects.equals" [.mem (v "a") "head", .mem (v "b") "head"])) no,
        set "a" (.mem (v "a") "tail"), set "b" (.mem (v "b") "tail")],
      .ret (.bin "==" (v "a") (v "b"))],
    own "hashCode" int [] [.ret (on (call "array" [v "this"]) "hashCode")],
    own "toString" string [] [.ret (on (call "array" [v "this"]) "toString")]],
  .cls ["An array that never changes."] "public static final class" "Array" ["A"] (some (.app "AbstractList" [A])) [.name "RandomAccess"] [
    .field [] "private final" objects "xs" none,
    .ctor [] "private" "Array" (some [("xs", objects)]) [.set (.mem (v "this") "xs") (v "xs")],
    method "of" (arrayT A) [("xs", .dots A)] [.ret (newArray (call "Arrays.copyOf" [v "xs", .mem (v "xs") "length", .type objects]))] (generics := ["A"]) (notes := many),
    method "copyOf" (arrayT A) [("xs", .app "Collection" [.sub A])] [
      .ifS (.is (v "xs") (.app "Array" [.any]) (some "a")) [.ret (.cast (arrayT A) (v "a"))] [],
      .ret (newArray (call "Arrays.copyOf" [on (v "xs") "toArray", on (v "xs") "size", .type objects]))]
      (doc := ["The elements of `xs`, as they are now; an array is never changed, so it is not copied."]) (generics := ["A"]) (notes := ["@SuppressWarnings(\"unchecked\")"]),
    own "get" A [("i", int)] [.ret (.cast A (.idx (v "xs") (v "i")))] (notes := ["@SuppressWarnings(\"unchecked\")"]),
    own "size" int [] [.ret (.mem (v "xs") "length")]],
  .record [] "public record" "Pair" ["A", "B"] [("first", A), ("second", .name "B")] [] [],
  .record ["An optional value that is there, when the value itself can be `null`."] "public record" "Some" ["A"] [("val", A)] [] [],
  let self := mapT (.name "K") (.name "V")
  let fields : List (String × Ty) := [("size", big), ("key", .name "K"), ("val", .name "V"), ("left", self), ("right", self)]
  .cls ["A map that is not empty, a balanced tree; `null` is the empty map."] "public static final class" "Map" ["K", "V"] none [] (
    fields.map (fun (x, t) => .field [] "private final" t x none) ++
    [.field ["What `badMap` remembers, which is no part of the value (and why this is no record)."] "private" string "passed" none,
     .ctor [] "public" "Map" (some fields) (fields.map fun (x, _) => .set (.mem (v "this") x) (v x))] ++
    fields.map (fun (x, t) => method x t [] [.ret (v x)] (mods := "public")) ++
    [own "equals" bool [("o", object)] [
       when_ (.bin "==" (v "this") (v "o")) yes,
       .ifS (not (.is (v "o") (.app "Map" [.any, .any]) (some "m"))) [.ret no] [],
       .ret (fields.tail.foldl (fun q (x, _) => and q (call "Objects.equals" [v x, .mem (v "m") x])) (call "Objects.equals" [v "size", .mem (v "m") "size"]))],
     own "hashCode" int [] [.ret (call "Objects.hash" (fields.map (v ·.1)))],
     own "toString" string [] [.ret (.bin "+" (fields.tail.foldl (fun e (x, _) => .bin "+" (.bin "+" e (.str s!", {x}=")) (v x)) (.bin "+" (.str "Map[size=") (v "size"))) (.str "]"))]]),
  .record ["A set: a map's keys, in order."] "public record" "Set" ["A"] [("tree", mapT A (.name "Boolean"))] [] []]

/-- 2 ^ 64 -/
def two64 : Item := .field [] "private static final" big "TWO_64" (some (on one "shiftLeft" [.int 64]))

def numbers : List Item :=
  let two : List (String × Ty) := [("a", big), ("b", big)]
  let isZero : E := .bin "==" (on (v "b") "signum") (.int 0)
  let small (o : String) : S := .ifS (and (.bin "<" (on (v "a") "bitLength") (.int 64)) (.bin "<" (on (v "b") "bitLength") (.int 64)))
    [.ret (call "BigInteger.valueOf" [.bin o (on (v "a") "longValue") (on (v "b") "longValue")])] []
  let qr (i : Nat) : E := .idx (v "qr") (.int i)
  [method "natSub" big two [.ret (.cond (.bin ">" (on (v "a") "compareTo" [v "b"]) (.int 0)) (on (v "a") "subtract" [v "b"]) zero)],
   method "natDiv" big two [when_ isZero zero, small "/", .ret (on (v "a") "divide" [v "b"])]
     (doc := ["`Nat` division by zero is zero (`BigInteger.divide` throws). Of two below 2^63 it is that of `long`: BigInteger's", "allocates a MutableBigInteger each time."]),
   method "natMod" big two [when_ isZero (v "a"), small "%", .ret (on (v "a") "mod" [v "b"])] (doc := ["`Nat` modulo zero is the dividend."]),
   method "intDiv" big two [when_ isZero zero, .decl "qr" (.arr big) (some (on (v "a") "divideAndRemainder" [v "b"])), when_ (.bin ">=" (on (qr 1) "signum") (.int 0)) (qr 0),
       .ret (.cond (.bin ">" (on (v "b") "signum") (.int 0)) (on (qr 0) "subtract" [one]) (on (qr 0) "add" [one]))]
     (doc := ["`Int` division is Euclidean (`Int.ediv`): the remainder is never negative. `BigInteger.divide` truncates toward zero", "instead, and its remainder has the sign of `a`. Division by zero is zero."]),
   method "intMod" big two [.ret (.cond isZero (v "a") (on (v "a") "mod" [on (v "b") "abs"]))] (doc := ["`Int` modulo (`Int.emod`): in `[0, |b|)`; modulo zero is the dividend."]),
   method "intToNat" big [("a", big)] [.ret (.cond (.bin "<" (on (v "a") "signum") (.int 0)) zero (v "a"))],
   two64,
   method "ofU64" big [("a", long)] [.decl "n" big (some (call "BigInteger.valueOf" [v "a"])), .ret (.cond (.bin "<" (v "a") (.int 0)) (on (v "n") "add" [v "TWO_64"]) (v "n"))]
     (doc := ["The number that the 64 bits of `a` are, without a sign."])]

def strings : List Item :=
  let chars := listT (.name "Integer")
  [method "charOfNat" int [("n", big)] [when_ (.bin ">" (on (v "n") "bitLength") (.int 21)) (.int 0), .decl "c" int (some (on (v "n") "intValue")), .ret (.cond (call "isChar" [v "c"]) (v "c") (.int 0))]
     (doc := ["Not a character: the character 0."]),
   method "isChar" bool [("c", int)] [.ret (or (and (.bin "<=" (.int 0) (v "c")) (.bin "<" (v "c") (.int 0xD800))) (and (.bin "<" (.int 0xDFFF) (v "c")) (.bin "<=" (v "c") (.int 0x10FFFF))))]
     (doc := ["No half of a surrogate pair, and no more than 0x10FFFF."]) (mods := "private static"),
   method "strLt" bool [("a", string), ("b", string)] [
       .decl "i" int (some (.int 0)), .decl "j" int (some (.int 0)),
       .whileS (and (.bin "<" (v "i") (on (v "a") "length")) (.bin "<" (v "j") (on (v "b") "length"))) [
         .decl "c" int (some (on (v "a") "codePointAt" [v "i"])), .decl "d" int (some (on (v "b") "codePointAt" [v "j"])),
         when_ (.bin "!=" (v "c") (v "d")) (.bin "<" (v "c") (v "d")),
         add "i" (call "Character.charCount" [v "c"]), add "j" (call "Character.charCount" [v "d"])],
       .ret (and (.bin ">=" (v "i") (on (v "a") "length")) (.bin "<" (v "j") (on (v "b") "length")))]
     (doc := ["`a < b`, character by character; `compareTo` would go by UTF-16 units."]),
   method "chars" chars [("s", string)] [
       .decl "r" chars (some null), .decl "i" int (some (on (v "s") "length")),
       .whileS (.bin ">" (v "i") (.int 0)) [.decl "c" int (some (on (v "s") "codePointBefore" [v "i"])), set "r" (newList (v "c") (v "r")), set "i" (.bin "-" (v "i") (call "Character.charCount" [v "c"]))],
       .ret (v "r")]
     (doc := ["A string's characters."]),
   method "string" string [("l", chars)] [.decl "b" (.name "StringBuilder") (some (.new "StringBuilder" false [])), down "l" [.run (on (v "b") "appendCodePoint" [.mem (v "l") "head"])], .ret (on (v "b") "toString")]]

def arrays : List Item :=
  let r (e : E) : S := .decl "r" objects (some e)
  let inside (x : String) : E := .mem (v x) "xs"
  let size (x : String) : E := .mem (inside x) "length"
  let put (i e : E) : S := .set (.idx (v "r") i) e
  let of (name : String) (gives : Ty) (params : List (String × Ty)) (body : List S) (doc : List String := []) : Item := method name gives params body (doc := doc) (generics := ["A"])
  [of "empty" (arrayT A) [] [.ret (newArray (.array object (.int 0)))],
   of "set" (arrayT A) [("xs", arrayT A), ("i", big), ("x", A)] [r (on (inside "xs") "clone"), put (on (v "i") "intValue") (v "x"), .ret (newArray (v "r"))],
   of "push" (arrayT A) [("xs", arrayT A), ("x", A)] [r (call "Arrays.copyOf" [inside "xs", .bin "+" (size "xs") (.int 1)]), put (size "xs") (v "x"), .ret (newArray (v "r"))],
   of "append" (arrayT A) [("xs", arrayT A), ("ys", arrayT A)] [r (call "Arrays.copyOf" [inside "xs", .bin "+" (size "xs") (size "ys")]),
     .run (call "System.arraycopy" [inside "ys", .int 0, v "r", size "xs", size "ys"]), .ret (newArray (v "r"))],
   of "slice" (arrayT A) [("xs", arrayT A), ("i", big), ("j", big)] [.decl "n" int (some (size "xs")), .decl "b" int (some (call "index" [v "j", v "n"])),
       .ret (newArray (call "Arrays.copyOfRange" [inside "xs", call "Math.min" [call "index" [v "i", v "n"], v "b"], v "b"]))]
     (doc := ["From `i` up to `j`, or to the end."]),
   method "index" int [("i", big), ("n", int)] [.ret (.cond (.bin "<" (on (v "i") "bitLength") (.int 32)) (call "Math.min" [on (v "i") "intValue", v "n"]) (v "n"))] (mods := "private static"),
   of "array" (arrayT A) [("l", listT A)] [.decl "n" int (some (.int 0)), .decl "t" (listT A) (some (v "l")), down "t" [add "n" (.int 1)],
       r (.array object (v "n")), set "n" (.int 0), down "l" [put (v "n") (.mem (v "l") "head"), add "n" (.int 1)], .ret (newArray (v "r"))]
     (doc := ["A list as an array."]),
   of "listOf" (listT A) [("xs", arrayT A)] [.decl "r" (listT A) (some null), .decl "i" int (some (.bin "-" (on (v "xs") "size") (.int 1))),
       .whileS (.bin ">=" (v "i") (.int 0)) [set "r" (newList (on (v "xs") "get" [v "i"]) (v "r")), set "i" (.bin "-" (v "i") (.int 1))], .ret (v "r")]
     (doc := ["An array as a list."]),
   of "reverse" (listT A) [("l", listT A)] [.ret (call "reverseOnto" [v "l", null])],
   of "reverseOnto" (listT A) [("l", listT A), ("rest", listT A)] [down "l" [set "rest" (newList (.mem (v "l") "head") (v "rest"))], .ret (v "rest")] (doc := ["`l` backwards, then `rest`."])]

/-- Of what other code passes in: whether `x` is not what it should be. -/
def checks : List Item :=
  let test (e : E) : E := on (v "bad") "test" [e]
  let isBad (e : E) : S := when_ (test e) yes
  /- `for (int i = 0; i < n; i++)` -/
  let upTo (n : E) (b : List S) : List S := [.decl "i" int (some (.int 0)), .whileS (.bin "<" (v "i") n) (b ++ [add "i" (.int 1)])]
  let charAt : E := on (v "x") "charAt" [v "i"]
  let node := mapT (.name "K") (.name "V")
  let below (f : String) : S := .ifS (and (notNull (.mem (v "n") f)) (not (on (v "type") "equals" [.mem (.mem (v "n") f) "passed"]))) [.run (on (v "nodes") "add" [.mem (v "n") f])] []
  [method "badNat" bool [("x", big)] [.ret (or (isNull (v "x")) (.bin "<" (on (v "x") "signum") (.int 0)))] (doc := ["Of what other code passes in, as all of these: whether `x` is not what it should be."]),
   method "badChar" bool [("x", .name "Integer")] [.ret (or (isNull (v "x")) (not (call "isChar" [v "x"])))],
   method "badString" bool [("x", string)] (when_ (isNull (v "x")) yes :: upTo (on (v "x") "length") [
       .decl "c" (.name "char") (some charAt),
       .ifS (call "Character.isSurrogate" [v "c"]) [
         when_ (not (call "Character.isHighSurrogate" [v "c"])) yes, add "i" (.int 1),
         when_ (.bin "==" (v "i") (on (v "x") "length")) yes,
         when_ (not (call "Character.isLowSurrogate" [charAt])) yes] []] ++ [.ret no])
     (doc := ["`null`, or a string with half of a surrogate pair."]),
   method "badArray" bool [("xs", arrayT A), ("bad", testT A)] (when_ (isNull (v "xs")) yes :: upTo (on (v "xs") "size") [isBad (on (v "xs") "get" [v "i"])] ++ [.ret no]) (generics := ["A"]),
   method "badList" bool [("l", listT A), ("bad", testT A)] [down "l" [isBad (.mem (v "l") "head")], .ret no] (generics := ["A"]),
   method "badMap" bool [("x", node), ("bad", testT node), ("type", string)] ([
       when_ (or (isNull (v "x")) (on (v "type") "equals" [.mem (v "x") "passed"])) no,
       .decl "nodes" (.app "ArrayList" [node]) (some (.new "ArrayList" true [])), .run (on (v "nodes") "add" [v "x"])] ++
       upTo (on (v "nodes") "size") [.decl "n" node (some (on (v "nodes") "get" [v "i"])), isBad (v "n"), below "left", below "right"] ++
       [.forS node "n" (v "nodes") [.set (.mem (v "n") "passed") (v "type")], .ret no])
     (doc := ["Not a map, each node of which `bad` lets pass. One that has passed as `type`, with all below it, isn't looked at", "again: a map that differs from another in an entry has most of its nodes. (They pass only when all are seen:",
       "one below may be bad.)"]) (generics := ["K", "V"]),
   method "refused" (.name "IllegalArgumentException") [("place", string), ("want", string), ("x", object)] [
     .decl "s" string (some (call "String.valueOf" [v "x"])),
     .ret (.new "IllegalArgumentException" false [[E.str ": expected ", v "want", .str ", got ",
       .cond (.bin ">" (on (v "s") "length") (.int 80)) (.bin "+" (on (v "s") "substring" [.int 0, .int 80]) (.str "...")) (v "s")].foldl (.bin "+") (v "place")])],
   method "hostResult" A [("v", A), ("bad", testT A), ("want", string)] [.ifS (test (v "v")) [.throw (call "refused" [.str "a callback's result", v "want", v "v"])] [], .ret (v "v")]
     (doc := ["What a host function returned, refused where it is not of the type it should be."]) (generics := ["A"])]

end Source

/-- Rt.java. -/
def file : Ast.File where
  package := "leanto"
  imports := ["java.math.BigInteger", "java.util.AbstractList", "java.util.ArrayList", "java.util.Arrays", "java.util.Collection", "java.util.Iterator", "java.util.Objects", "java.util.RandomAccess", "java.util.function.Predicate"]
  doc := ["What generated Java calls.", "", "<p>`javaop` (Leanto/Backend/Java/JavaOps.lean) says what each function does, and is proved equal to the operation", "of Leanto/Core/Core.lean."]
  name := "Rt"
  has := .ctor [] "private" "Rt" (some []) [] :: Source.types ++ Source.numbers ++ Source.strings ++ Source.arrays ++ Source.checks
/-- The runtime, as gen writes it. -/
def rtText : String := file.text

end Leanto.Backend.Java.Rt
