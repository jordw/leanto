import Leanto.Backend.Java.JavaRt
/-!
# The model of Rt.java, against Java

As RandomRt.lean: each method that leanto reads from Rt.java is called on values made at random, and the program that this writes fails
if Java gives anything but what the model says. (By their names, since two of them are private.)
-/
open Leanto.Backend.Java Leanto.Backend.Java.Rt Leanto.Backend.Dyn

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

inductive T where | nat | int | small | long | i32 | size | code | str | strNull | list | codes | tup | tupNull | other | any | natNull | codeNull | fn deriving BEq, Inhabited
def nats : List Nat := [0, 1, 2, 3, 7, 10, 255, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10ffff, 0x110000, 2 ^ 21 - 1, 2 ^ 21, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 + 1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 10 ^ 40 + 7]
partial def value : T → G Val
  | .nat => do return .int (← pick nats)
  | .int => do let n ← pick nats; return .int (if (← upto 2) == 0 then n else -n)
  | .small => do return .int (← pick [0, 1, 2, 3, 4, 2 ^ 32 + 1])
  | .long => do return .fix 64 ((← pick nats) % 2 ^ 64)
  | .i32 => do return .fix 32 (← pick [0, 1, 97, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10ffff, 0x110000, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1])
  | .size => do return .fix 32 (← pick [0, 1, 5, 2 ^ 31 - 1])
  | .code => do return .fix 32 (← pick [0, 1, 97, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x1f600, 0x10ffff])
  | .str => do return .str (← pick ["", "a", "ab", "é", "a😀b", "a😀", "a\uffff", "\ue000", "😀", "\n\"\\", "\ud7ff"])
  | .strNull => do if (← upto 4) == 0 then return .nil else value .str
  | .list => do return Model.ofItems (← few 5 (value .any))
  | .codes => do return Model.ofItems (← few 5 (value .code))
  | .tup | .other => do return .tup (← few 5 (value .any))
  | .tupNull => do if (← upto 4) == 0 then return .nil else value .tup
  | .any => do match ← upto 6 with | 0 => return .nil | 1 => value .str | 2 => value .tup | 3 => value .list | 4 => value .code | _ => value .int
  | .natNull => do if (← upto 4) == 0 then return .nil else value .int
  | .codeNull => do if (← upto 4) == 0 then return .nil else value .i32
  | .fn => do return .fn (← upto 3)

/-- What `Main.CHECKS` are. -/
def host (k : Nat) (vs : List Val) : Option Val := match k, vs with
  | 0, [v] => some (.bool (v matches .nil)) | 1, [_] => some (.bool false) | 2, [v] => some (.bool (v matches .int _)) | _, _ => none
def args : List (String × List T) := [("natSub", [.int, .int]), ("natDiv", [.nat, .nat]), ("natMod", [.nat, .nat]), ("intDiv", [.int, .int]), ("intMod", [.int, .int]), ("intToNat", [.int]), ("ofU64", [.long]),
  ("charOfNat", [.nat]), ("isChar", [.i32]), ("strLt", [.str, .str]), ("chars", [.str]), ("string", [.codes]), ("empty", []), ("set", [.tup, .small, .any]), ("push", [.tup, .any]), ("append", [.tup, .tup]),
  ("slice", [.tup, .small, .small]), ("index", [.nat, .size]), ("array", [.list]), ("listOf", [.tup]), ("reverse", [.list]), ("reverseOnto", [.list, .list]), ("badNat", [.natNull]), ("badChar", [.codeNull]),
  ("badString", [.strNull]), ("badArray", [.tupNull, .fn]), ("badList", [.list, .fn]), ("hostResult", [.any, .fn, .str]), ("Array.copyOf", [.tup]), ("Array.copyOf", [.other])]
/-- It makes an exception, of which nothing is said. -/
def notCalled : List String := ["refused"]

def quote (s : String) := "\"" ++ String.join ((Correctness.Runtime.TSString.enc s.toList).map fun u =>
  if u == 10 then "\\n" else if u == 34 || u == 92 then s!"\\{Char.ofNat u}" else if 32 ≤ u && u < 127 then toString (Char.ofNat u) else "\\u" ++ String.ofList (List.leftpad 4 '0' (Nat.toDigits 16 u))) ++ "\""
/-- Java that gives a value; `other`: an array is another list than an `Array`. -/
partial def shown (other : Bool) : Val → Option String
  | .int i => some s!"new BigInteger(\"{i}\")" | .bool b => some s!"{b}" | .str s => some (quote s) | .nil => some "null" | .fn k => some s!"CHECKS.get({k})"
  | .fix 64 n => some s!"{Model.signed 64 n}L" | .fix 32 n => some s!"(int) {n}L"
  | .tup vs => return s!"{if other then "other" else "array"}(new Object[] \{{", ".intercalate (← vs.mapM (shown false))}})"
  | .data "Rt.List" [(_, a), (_, .nil)] => return s!"new Rt.List<Object>({← shown false a}, null)"
  | .data "Rt.List" [(_, a), (_, b)] => return s!"new Rt.List<Object>({← shown false a}, {← shown false b})"
  | _ => none

def start := "import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.math.BigInteger;
import java.util.Arrays;
import java.util.List;
import java.util.Objects;
import java.util.function.Predicate;
import leanto.Rt;

@SuppressWarnings(\"unchecked\")
public class Main {
  static final List<Predicate<Object>> CHECKS = List.of(x -> x == null, x -> false, x -> x instanceof BigInteger);
  static int wrong = 0;

  static Object array(Object[] xs) {
    return Rt.Array.of(xs);
  }

  static Object other(Object[] xs) {
    return Arrays.asList(xs);
  }

  static void is(String name, Object want, Object... xs) throws Exception {
    Class<?> in = name.startsWith(\"Array.\") ? Rt.Array.class : Rt.class;
    Object got = null;
    boolean found = false;
    for (Method m : in.getDeclaredMethods()) {
      if (!m.getName().equals(name.replace(\"Array.\", \"\")) || m.isSynthetic()) continue;
      if (found) throw new IllegalStateException(\"two of \" + name);
      found = true;
      m.setAccessible(true);
      try {
        got = m.invoke(null, xs);
      } catch (InvocationTargetException e) {
        got = e.getCause();
      }
    }
    if (found && Objects.equals(got, want) && (want == null || got.getClass() == want.getClass())) return;
    wrong++;
    System.err.println(name + \" differs: \" + got + \", not \" + want);
  }
"
def main (as : List String) : IO UInt32 := do
  let some dir := as.head? | IO.eprintln "where?"; return 1
  let n := (as[1]?.bind String.toNat?).getD 60
  let (_, no) := functions rtText
  -- (`of` is for other code, which passes it any number of arguments; `badMap` remembers what it has checked: `ofModel`)
  unless no.length == 2 && [" of(A... xs)", " badMap(Map<K, V> x, "].all fun f => no.any fun t => (t.splitOn f).length == 2 do IO.eprintln s!"not read: {no}"; return 1
  for f in rt do unless args.any (·.1 == f.name) || notCalled.contains f.name do IO.eprintln s!"{f.name} isn't called here"; return 1
  let mut g := mkStdGen 1
  let mut known := 0
  let mut out := start
  let mut calls : List String := []
  for ((f, ts), i) in args.zipIdx do
    let other := ts.contains .other
    let mut some_ := 0
    out := out ++ s!"\n  static void t{i}() throws Exception \{\n"
    for _ in List.range n do
      let (vs, g') := (ts.mapM value).run g
      g := g'
      if let some (.ok v) := Leanto.Backend.Dyn.Rt.call 3000 (rtMod (!other) host) f vs then
        let some want := shown false v | IO.eprintln s!"{f} gives {repr v}"; return 1
        let some us := vs.mapM (shown other) | IO.eprintln "no value"; return 1
        -- (one that is null would be no argument, but none)
        out := out ++ s!"    is(\"{f}\", {want}{if us.isEmpty then "" else ", new Object[] {" ++ ", ".intercalate us ++ "}"});\n"
        some_ := some_ + 1
    out := out ++ "  }\n"
    calls := s!"    t{i}();\n" :: calls
    if some_ * 12 < n then IO.eprintln s!"the model says too little of {f}: {some_} of {n}"; return 1
    known := known + some_
  out := out ++ s!"\n  public static void main(String[] args) throws Exception \{\n{String.join calls.reverse}    if (wrong > 0) \{\n      System.err.println(wrong + \" wrong\");\n      System.exit(1);\n    }\n    System.out.println(\"Rt.java gives what the model says of its text: {known} calls of {rt.length - notCalled.length} methods\");\n  }\n}\n"
  IO.FS.writeFile (System.FilePath.mk dir / "Main.java") out
  return 0
