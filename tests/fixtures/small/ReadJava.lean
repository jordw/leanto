import Leanto.Backend.Java.JavaFile
import Leanto.Backend.Java.JavaRead
/-!
# What leanto reads Java as, for a comparison with javac's own parser (java/Read.java)

`lean --run ReadJava.lean random <n>`: a class with methods of random words that are nearly Java, a line each: the text, a tab, and
the tree that it was read as, or nothing. `lean --run ReadJava.lean files <n> <file>…`: whole generated files, and those with one
character or line changed. In both parts every character that isn't plain is `%`, its number in hexadecimal, and `;`.
-/
open Leanto.Backend.Java Leanto.Backend.Check.Read

def esc (s : String) : String := String.join (s.toList.map fun c => if c.isAlphanum || " _.,;:(){}[]<>=+-*/&|^!?~'\"#@$".toList.contains c then c.toString else s!"%{String.ofList (Nat.toDigits 16 c.toNat)};")
def node (f : String) (es : List String) : String := s!"{f}({",".intercalate es})"
def list (es : List String) : String := s!"[{",".intercalate es}]"
partial def xj : X → String
  | .id x => x
  | .int n s => s!"{n}{s}"
  | .chr n => s!"'{n}"
  | .str s => node "str" (s.toList.map fun c => toString c.toNat)
  | .un o e => node o [xj e]
  | .bin o a b => node o [xj a, xj b]
  | .cond q a b => node "?" [xj q, xj a, xj b]
  | .call f es => node "call" (xj f :: es.map xj)
  | .new c es => node "new" (c :: es.map xj)
  | .mem e f => node "." [xj e, f]
  | .cast t e => node "cast" [t, xj e]
  | .isA e cs y => node "is" [xj e, list cs, y.getD ""]
  | .obj c fs => node c (fs.flatMap fun (f, e) => [f, xj e])
  | _ => "?"
partial def sj (s : S) : String :=
  let l (b : List S) : String := list (b.map sj)
  match s with
  | .decl x t e => node "decl" [t, x, (e.map xj).getD ""]
  | .set x e => node "set" [x, xj e]
  | .ret e => node "ret" [xj e]
  | .cont => "cont"
  | .block b => node "block" [l b]
  | .ifS q a b => node "if" [xj q, l a, l b]
  | .switch e cs d => node "switch" [xj e, list (cs.map fun (ls, y, b) => node "case" [list (ls.map xj), y.getD "", l b]), (d.map l).getD ""]
  | .loop b => node "loop" [l b]
  | .run e => node "run" [xj e]
  | _ => "?"
def params (ps : List (String × String)) : String := list (ps.map fun (x, t) => s!"{t} {x}")
/-- The trees of a file, if leanto takes all of it. -/
def file (src : String) : String := match Read.file reservedTypes src with
  | .error _ => ""
  | .ok p => node "file" [p.path, list (p.numbers.map fun (x, n) => s!"{x}={n}"),
      list (p.classes.map fun c => node "record" [c.name, c.of.getD "", list c.params, params c.fields, list (c.checks.map sj)]), list p.unions,
      list (p.enums.map fun (n, vs) => node n vs), list (p.fns.map fun m => node "fn" [if m.shown then "public" else "private", m.gives, m.fn.name, params m.fn.params, list (m.fn.body.map sj)])]

/-! ## Methods at random -/

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick (xs : List String) : G String := return xs[← upto xs.length]!
def sep (n : Nat) (s : String) (g : G String) : G String := do return s.intercalate (← (List.range (← upto n)).mapM fun _ => g)

/-- One of the first `n`, which are Java that gen could write, but now and then. -/
def mostly (n : Nat) (xs : List String) : G String := do if (← upto 12) == 0 then pick xs else pick (xs.take n)
def variables := ["a", "b", "x1", "_y", "head", "p", "naïve", "record", "sealed", "$a", "a", "b", "yield", "when", "var"]
def typeNames := ["T", "Rt.List<A>", "BigInteger", "long", "Long", "A.B", "A.B<C, D>", "Rt.List<Rt.List<A>>", "A<B<C<D>>>", "int", "Rt.List<?>", "A<>", "A[]", "final T", "char", "a.b.C", "var", "List<int>", "A<B>.C", "@A T", "A<? extends B>"]
def literals := ["0", "7", "42", "0x1F", "0xffL", "0xffff_ffffL", "1_000", "010", "0b11", "1.5", "5.", "9223372036854775807L", "2147483648", "0xffffffff", "null", "true", "false", "1l", "1f", "00", "'a'", "'\\''", "'\\\\'", "'\\u0041'", "'\"'", "'ab'", "''", "'\\n'",
  "\"\"", "\"a\"", "\"\\\"\"", "\"\\\\\"", "\"\\n\\t\"", "\"é😀\"", "\"\\u00e9\"", "\"\\u0022", "\"\\uuu0041\"", "\"\\ud83d\\ude00\"", "\"\\ud83d\"", "\"//\"", "\"/*\"", "\"'\"", "\"\\101\"", "\"\\s\"", "\"\\d\"", "\"\"\"\n a\"\"\"", "\"\\r\\u000a\"", "\"\\\\u0041\"", "\"\\u005c\"\""]
def ops := ["||", "&&", "==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "&", "^", ">>>", "+", "&&", "==", "%", "/", ">>", "<<", "|", "instanceof", "=", "+="]
/-- A space, or now and then none, a comment or the line's end. -/
def gap : G String := do return match ← upto 90 with | 0 | 1 => "\n" | 2 | 3 | 4 => "" | 5 => "  " | 6 => " // a\n" | 7 => " /* a */ " | 8 => " /* \" */ " | 9 => " // ' /*\n" | 10 => "/**/" | 11 => " // \\u000a b\n" | 12 => " /* \\u002a/ */ " | 13 => "/*/ */" | 14 => "\t" | _ => " "
partial def expr (d : Nat) : G String := do
  let e := expr (d - 1)
  match ← upto (if d == 0 then 5 else 34) with
  | 0 | 1 | 2 | 3 => mostly 6 variables
  | 4 => mostly 6 literals
  | 5 | 6 => return s!"({← e})"
  | 7 | 8 => return s!"{← mostly 6 ["!", "~", "!", "~", "! ", "!!", "-", "+", "--"]}{← e}"
  | 9 | 10 => return s!"{← e}{← mostly 1 [".", " . ", "::", "\n."]}{← mostly 1 (["length", "class", "new", "this", "<A>f()"] ++ variables)}"
  | 11 => if (← upto 8) == 0 then return s!"{← e}[{← e}]" else e
  | 12 | 13 | 14 => return s!"{← mostly 6 variables}{← pick ["", "", " "]}({← sep 4 ", " e}{← mostly 1 ["", ","]})"
  | 15 | 16 => return s!"{← e}.{← mostly 6 variables}({← sep 4 ", " e})"
  | 17 | 18 | 19 => return s!"({← mostly 9 typeNames}) {← e}"
  | 20 | 21 => return s!"{← e} instanceof {← mostly 1 ["", "final "]}{← mostly 9 typeNames}{← mostly 2 ["", " y", "(var a)"]}"
  | 22 => return s!"new {← mostly 9 typeNames}{← mostly 3 ["()", s!"({← e})", s!"({← e}, {← e})", "", "() {}", "[0]"]}"
  | 23 | 24 => return s!"{← e}{← gap}? {← e} : {← e}"
  | 25 | 26 => return s!"f({← mostly 1 ["a -> ", "(a) -> ", "() -> ", "(a, b) -> ", "(T a) -> ", "a ->"]}{← e}{← pick ["", "", "", ", 1"]})"
  | 27 => if (← upto 8) == 0 then return s!"f(a -> \{ return {← e}; })" else e
  | _ => return s!"{← e}{← gap}{← mostly 19 ops}{← gap}{← e}"
def pad (ls : List String) : List String := ls.map ("  " ++ ·)
partial def stmts (d : Nat) (n : Nat := 3) : G (List String) := do return (← (List.range (← upto (n + 1))).mapM fun _ => stmt d).flatten
where
  ifS (d : Nat) (head : String) : G (List String) := do
    let start := s!"{head}if ({← expr 2})"
    if (← upto 8) == 0 then return [s!"{start} {← pick ["throw", "return", "throw"]} {← expr 2};{← pick ["", "", " else a = b;", " else { }"]}"]
    let more ← match ← upto 6 with
      | 0 | 1 => ifS (d - 1) "} else "
      | 2 | 3 => do pure ("} else {" :: pad (← stmts (d - 1)) ++ ["}"])
      | _ => pure [if (← upto 90) == 0 then "" else "}"]
    return s!"{start} \{" :: pad (← stmts (d - 1)) ++ more
  stmt (d : Nat) : G (List String) := do
    match ← upto (if d == 0 then 9 else 15) with
    | 0 | 1 | 2 => return [s!"return {← expr 3};"]
    | 3 | 4 => return [s!"{← mostly 6 variables} = {← expr 3};"]
    | 5 | 6 => return [s!"{← mostly 9 typeNames} {← mostly 6 variables}{← pick ["", "", " = "]}{← expr 2};"]
    | 7 => return [s!"{← mostly 9 typeNames} {← mostly 6 variables};"]
    | 8 => return [← mostly 1 ["continue;", "break;", "return;", "a += 1;", "f(a);", "a.b = 1;", "a = b = c;", "int a = 1, b = 2;", ";", "a++;", "continue a;", "// a", "throw a;", "a: b = c;", "a = b", "assert a;", "yield a;", "do { } while (a);", "record A() {}", "/* a", "class B {}"]]
    | 9 => return s!"while ({← mostly 1 ["true", "a", "(true)"]}) \{" :: pad (← stmts (d - 1)) ++ ["}"]
    | 10 => return "{" :: pad (← stmts (d - 1)) ++ ["}"]
    | 11 | 12 => do
      let arms ← (List.range (← upto 4)).mapM fun _ => do
        let head := s!"case {← mostly 6 ["A", "A, B", "T t", "A.B b", "A.B<C> b", "A.B", "\"a\"", "1", "null", "T t when a", "A a, B b", "T(var a)", "null, default", "final T t", "x", "T _"]}"
        match ← upto 40 with
        | 0 => return [s!"{head}: a = b;"] | 1 => return [s!"{head} -> a = b;"] | _ => return s!"{head} -> \{" :: pad (← stmts (d - 1)) ++ ["}"]
      let other ← if (← upto 2) == 0 then (do pure ("default -> {" :: pad (← stmts (d - 1)) ++ ["}"])) else pure []
      return s!"switch ({← expr 2}) \{" :: pad (arms.flatten ++ other) ++ ["}"]
    | _ => ifS d ""
def function (i : Nat) : G String := do
  let ps ← sep 4 ", " do return s!"{← mostly 9 typeNames} {← mostly 6 variables}{← mostly 1 ["", "[]"]}"
  let head := s!"{← mostly 2 ["public", "private", "", "protected"]} {← mostly 1 ["static", "static final", "static <T>", ""]} {← mostly 9 (typeNames ++ ["void"])} f{i}({ps}){← mostly 1 ["", " throws A"]} \{"
  return "\n".intercalate (head :: pad (← stmts 3) ++ ["}"])

def line (src : String) : IO Unit := IO.println s!"{esc src}\t{esc (file src)}"
def main : List String → IO UInt32
  | ["random", n] => do
    let mut g := mkStdGen 1
    for i in List.range n.toNat! do
      let (f, g') := (function i).run g
      g := g'
      line s!"package a;\npublic final class C \{\n{f}\n}\n"
    return 0
  | "files" :: n :: files => do
    let mut g := mkStdGen 1
    for f in files do
      let src ← IO.FS.readFile f
      line src
      let ls := src.splitOn "\n"
      -- a small part of it, for time: the first items, and the last methods; with one character or line changed
      let top := ((ls.take 70).reverse.dropWhile (· != "  }")).reverse
      let small := if ls.length < 140 then ls else top ++ [""] ++ (((ls.drop top.length).reverse.take 60).reverse.dropWhile (· != "")).drop 1
      -- (one that converts the host's lists itself isn't read: `gen` writes twins instead)
      if (file ("\n".intercalate small)).isEmpty then continue
      for _ in List.range n.toNat! do
        let make : G String := do
          match ← upto 5 with
          | 0 => let k ← upto small.length; return "\n".intercalate (small.take k ++ small.drop (k + 1))
          | 1 =>
            let k ← upto small.length
            let l ← pick ["", "  ", "int x = 1;", "// a", "}", "  }", "{", "/*", "*/", "  static {}", "import a.b;", "  public record R(int a) {}", "  record R() implements E {}", "  enum E { A; }", "  public enum E { A, B, }", "  public enum E { A(1) }", "  private int x;",
              "  private static final BigInteger N = BigInteger.valueOf(1L);", "  private static final BigInteger N = new BigInteger(\"-7\");", "  private static final BigInteger N = BigInteger.ONE;", "  public sealed interface I {}", "  public sealed interface I permits A {}", "  public interface I {}", "/** a */", "@A", "// \\u000a int x;", ";", "  private static long f(long a) { return a; }"]
            return "\n".intercalate (small.take k ++ l :: small.drop k)
          | 2 => let k ← upto small.length; let j ← upto small.length; return "\n".intercalate (small.take k ++ small.drop j)
          | _ =>
            let cs := ("\n".intercalate small).toList
            let k ← upto cs.length
            return String.ofList (cs.take k ++ (← pick ["", "(", ")", "\"", " ", "\n", ":", "0", "a", "=", ",", "\\", "'", "\r", ";", "!", ".", "@", "|", "?", "&", "\t", "/", "*", "<", ">", "-", "~", "_", "\\u0022", "\\u003b", "L"]).toList ++ cs.drop (k + (← upto 2)))
        let (t, g') := make.run g
        g := g'
        line t
    return 0
  | _ => do IO.eprintln "random <n>, or files <n> <file>…"; return 1
