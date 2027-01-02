import Leanto.Backend.Rust.RustText
/-!
# What leanto reads Rust as, for a comparison with a parser of Rust that isn't its own (rust/read/src/main.rs)

`lean --run ReadRust.lean random <n>`: functions of random words that are nearly Rust, one JSON line each, `{"text", "tree"}`: the
text, and the tree that it was read as, or `null`. `lean --run ReadRust.lean files <n> <file>…`: the same of the functions of generated
files, and `n` times of one of each file's with a character or a line changed.
-/
open Lean Leanto.Backend.Rust Leanto.Backend.Rust.Read

def strs (xs : List String) : Json := .arr (xs.map .str).toArray
def pj : Pat → Json
  | .wild => .arr #["wild"]
  | .path p => .arr #["path", strs p]
  | .struct p fs more => .arr #["struct", strs p, .arr (fs.map fun (f, x) => strs [f, x]).toArray, more]
  | .tuple p x => .arr #["tuple", strs p, match x with | some x => .str x | none => .null]
mutual
partial def xj : RE → Json
  | .path p => .arr #["path", strs p]
  | .int n s => .arr #["int", toString n, match s with | some w => .str s!"u{w}" | none => ""]
  | .chr n => .arr #["chr", toString n]
  | .str s => .arr #["str", s]
  | .un "std::sync::Arc::new" e => xj (.call (.path ["std", "sync", "Arc", "new"]) [e])
  | .un o e => .arr #["un", o, xj e]
  | .bin o a b => .arr #["bin", o, xj a, xj b]
  | .cast e t => .arr #["cast", xj e, t]
  | .call f es => .arr #["call", xj f, xs es]
  | .method e m es => .arr #["method", xj e, m, xs es]
  | .field e f => .arr #["field", xj e, f]
  | .index e i => .arr #["index", xj e, xj i]
  | .tuple es => .arr #["tuple", xs es]
  | .struct p fs b => .arr #["struct", strs p, .arr (fs.map fun (f, e) => .arr #[.str f, xj e]).toArray, oj b]
  | .isMatch e ps => .arr #["matches", xj e, .arr (ps.map pj).toArray]
  | .unreachable => .arr #["unreachable"]
  | .ifE q a b => .arr #["if", xj q, bj a, match b with | some b => bj b | none => .null]
  | .ifLet p e a b => .arr #["ifLet", pj p, xj e, bj a, match b with | some b => bj b | none => .null]
  | .matchE e as => .arr #["match", xj e, .arr (as.map fun (ps, e) => .arr #[.arr (ps.map pj).toArray, xj e]).toArray]
  | .block b => .arr #["block", bj b]
  | .ret e => .arr #["return", xj e]
  | .cont => .arr #["continue"]
partial def xs (es : List RE) : Json := .arr (es.map xj).toArray
partial def oj : Option RE → Json | some e => xj e | none => .null
partial def sj : St → Json
  | .letS x ty e => .arr #["let", x, match ty with | some (.app ws _) => "".intercalate ws | _ => "", oj e]
  | .letElse p e b => .arr #["letElse", pj p, xj e, bj b]
  | .assign x e => .arr #["assign", x, xj e]
  | .run e => .arr #["run", xj e]
partial def bj : B → Json | .mk ss last => .arr #[.arr (ss.map sj).toArray, oj last]
end
def fj (f : Fn) : Json := .arr #[f.name, strs f.params, f.loop, bj f.body]

/-! ## Functions at random -/

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick (xs : List String) : G String := return xs[← upto xs.length]!
def sep (n : Nat) (s : String) (g : G String) : G String := do return s.intercalate (← (List.range (← upto n)).mapM fun _ => g)

def names := ["_", "a", "b", "x1", "_y", "head", "r#in", "type2", "ok", "naïve", "T", "Node", "self", "union"]
def paths := ["a", "b", "x1", "T", "T::K", "rt::cons", "crate::m::f", "Nat::ZERO", "None", "Vec::<T>::new", "::a", "Self::K", "super::f", "true", "false"]
def types := ["Nat", "&Nat", "rt::List<Nat>", "Option<Vec<Option<Nat>>>", "&rt::Array<(Nat, String)>", "(A, B)", "(A,)", "()", "[u8]", "&mut T", "&'a T", "impl Fn(Nat, &T) -> bool", "&dyn Fn(Nat) -> Nat",
  "crate::m::T", "Map<K, V>", "u8", "fn(T) -> U", "[u8; 2]"]
def literals := ["0", "7", "42", "010", "7u8", "8u16", "42u64", "0x1F", "1_000", "1.5", "1.", "5i32", "1e3", "18446744073709551616", "'a'", "'\\n'", "'\\\\'", "'\\''", "'\"'", "'é'", "'\\u{1F600}'", "'\\u{ffff}'",
  "'\\u{1_0}'", "'\\u{D800}'", "'\\r'", "'\\0'", "'\\x41'", "'ab'", "b'a'", "\"\"", "\"a\"", "\"\\\"\"", "\"\\\\\"", "\"\\n\\t\"", "\"é😀\"", "\"\\u{1f600}\"", "\"//\"", "\"\\x41\"", "\"'\"", "\"a\\\n  b\"", "r\"a\"", "b\"a\""]
def ops := ["||", "&&", "==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "&", "^", ">>", "+", "-", "&&", "==", "/", "%", "|", "<<", "..", "=", "+="]
/-- Nothing, a space, or now and then the line's end or a comment. -/
def gap : G String := do return match ← upto 60 with | 0 => "\n" | 1 => " /* c */ " | 2 => " // c\n" | 3 | 4 | 5 | 6 | 7 | 8 | 9 => "" | _ => " "
def pat : G String := do
  match ← upto 12 with
  | 0 | 1 => return "_"
  | 2 | 3 => pick paths
  | 4 | 5 | 6 => return s!"{← pick ["Some", "T::K", "Ok"]}({← pick ("_" :: "ref a" :: "mut a" :: "a, b" :: "Some(a)" :: "" :: names)})"
  | 7 | 8 | 9 => return s!"{← pick ["T", "T::K", "crate::T"]} \{ {← sep 3 ", " (do let f ← pick names; pick [f, s!"{f}: {← pick names}", s!"{f}: _", s!"{f}: Some(a)", "..", ".."])} }"
  | 10 => pick ["1", "'a'", "\"a\"", "&a", "(a, b)", "a @ _", "1..=2", "[a]", "-1", "true", "a!()", "ref a", "mut a"]
  | _ => pick names
def pats : G String := do
  if (← upto 4) == 0 then return s!"{← pat} | {← pat}"
  return (← pick ["", "", "", "", "", "| "]) ++ (← pat)
mutual
partial def expr (d : Nat) : G String := do
  let e := expr (d - 1)
  match ← upto (if d == 0 then 6 else 40) with
  | 0 | 1 | 2 => pick names
  | 3 => pick paths
  | 4 | 5 => pick literals
  | 6 => return s!"({← e})"
  | 7 | 8 | 9 => return s!"{← pick ["!", "-", "*", "&", "&", "*", "&mut ", "&&"]}{← e}"
  | 10 | 11 => return s!"{← e}.{← pick ("0" :: "1" :: "0.1" :: "await" :: names)}"
  | 12 => return s!"{← e}[{← e}]"
  | 13 | 14 => return s!"{← e}({← sep 4 ", " e})"
  | 15 | 16 | 17 => return s!"{← e}.{← pick ["m", "clone", "to_nat", "f::<T>"]}({← sep 3 ", " e}{← pick ["", "", ","]})"
  | 18 | 19 => return s!"{← e} as {← pick ["u8", "u64", "u32", "rt::T", "Vec<T>", "&T"]}"
  | 20 => return s!"({← e}, {← e}{← pick ["", ","]})"
  | 21 => pick ["()", "(a,)", "unreachable!()", "unreachable!(\"a\")", "unreachable![]", "continue", "break", "return", "loop {}", "|a| a", "[a, b]", "a?", "vec![]"]
  | 22 | 23 => return s!"{← pick ["T", "T::K", "crate::T"]} \{ {← sep 3 ", " (do let f ← pick names; pick [f, s!"{f}: {← e}", s!"{f}: {← e}"])}{← pick ["", "", ",", s!", ..{← e}", s!"..{← e}"]} }"
  | 24 | 25 => return s!"matches!({← e}, {← pats}{← pick ["", "", "", "", ",", " if a"]})"
  | 26 | 27 => ifS d
  | 28 => matchS d
  | 29 => block d
  | 30 => return s!"return {← e}"
  | _ => return s!"{← e}{← gap}{← pick ops}{← gap}{← e}"
partial def block (d : Nat) : G String := do return s!"\{\n{← stmts (d - 1) 3}}"
partial def ifS (d : Nat) : G String := do
  let q ← match ← upto 4 with | 0 | 1 => pure s!"let {← pats} = {← expr (d - 1)}" | _ => expr (d - 1)
  let more ← match ← upto 6 with
    | 0 => do pure s!" else {← ifS (d - 1)}"
    | 1 | 2 | 3 => do pure s!" else {← block d}"
    | _ => pure ""
  return s!"if {q} {← block d}{more}"
partial def matchS (d : Nat) : G String := do
  let arms ← (List.range (← upto 4)).mapM fun _ => do
    return s!"{← pats}{← pick ["", "", "", "", "", "", " if a"]} => {← if (← upto 2) == 0 then block d else expr (d - 1)}{← pick [",", ",", ",", "", " "]}\n"
  return s!"match {← expr (d - 1)} \{\n{String.join arms}}"
partial def stmts (d : Nat) (n : Nat := 4) : G String := do
  let mut out := ""
  for _ in List.range (← upto n) do out := out ++ (← stmt d) ++ "\n"
  if (← upto 2) == 0 then out := out ++ (← expr d) ++ "\n"
  return out
partial def stmt (d : Nat) : G String := do
  match ← upto (if d == 0 then 9 else 15) with
  | 0 | 1 => return s!"let {← pick ["", "mut "]}{← pick names}: {← pick types} = {← expr d};"
  | 2 => return s!"let {← pick ["", "mut "]}{← pick names} = {← expr d};"
  | 3 => return s!"let {← pick names}: {← pick types};"
  | 4 | 5 => return s!"{← pick names} = {← expr d};"
  | 6 => return s!"return {← expr d};"
  | 7 => pick ["continue;", "continue;", "break;", "return;", ";", "f(a);", "a += 1;", "a.b = c;", "*a = b;", "unreachable!();", "unreachable!()", "let (a, b) = c;", "fn g() {}", "use a::b;", "#[a] b;"]
  | 8 => return s!"{← expr d};"
  | 9 | 10 => return s!"let {← pat} = {← expr (d - 1)} else {← block d};"
  | 11 => return (← block d) ++ (← pick ["", ";", ".f();", " - 1;"])
  | 12 => return (← matchS d) ++ (← pick ["", "", ";", ".f();", " as u8;"])
  | _ => return (← ifS d) ++ (← pick ["", "", "", ";", ".f();", " & a;"])
end
def function (i : Nat) : G String := do
  let ps ← sep 4 ", " do return s!"{← pick ["", "", "mut "]}{← pick names}: {← pick types}"
  let b ← stmts 3
  let b := if (← upto 6) == 0 then s!"loop \{\n{b}}\n" else b
  return s!"{← pick ["", "", "pub ", "pub(crate) ", "const "]}fn f{i}({ps}{← pick ["", "", "", ","]}) {← pick ["-> ", "-> ", "-> ", "-> ", ""]}{← pick types} \{\n{b}}"

def line (text : String) : IO Unit :=
  IO.println (Json.mkObj [("text", .str text), ("tree", match readFn text with | .ok f => fj f | .error _ => .null)]).compress
/-- The functions of a file: from a line that begins with `fn`, or with `pub` before it, to `}` at the start of one. -/
partial def functionsOf : List String → List String
  | [] => []
  | l :: ls => if !(l.startsWith "fn " || l.startsWith "pub fn ") then functionsOf ls else if l.endsWith "}" then l :: functionsOf ls else
    let (a, b) := ls.span (· != "}"); "\n".intercalate (l :: a ++ ["}"]) :: functionsOf (b.drop 1)
def main : List String → IO UInt32
  | ["random", n] => do
    let mut g := mkStdGen 1
    for i in List.range n.toNat! do
      let (text, g') := (function i).run g
      g := g'
      line text
    return 0
  | "files" :: n :: files => do
    let mut g := mkStdGen 1
    for file in files do
      let fns := functionsOf ((← IO.FS.readFile file).splitOn "\n")
      for t in fns do line t
      if fns.isEmpty then continue
      for _ in List.range n.toNat! do
        let make : G String := do
          let text := fns[← upto fns.length]!
          let ls := text.splitOn "\n"
          if (← upto 4) == 0 then let k ← upto ls.length; return "\n".intercalate (ls.take k ++ ls.drop (k + 1))
          let cs := text.toList
          let k ← upto cs.length
          return String.ofList (cs.take k ++ (← pick ["", "(", ")", "\"", " ", "\n", ":", "0", "a", "=", ",", "\\", "'", "\r", ";", "!", ".", "&", "{", "}", "<", "|", "//", "/*", "*/"]).toList ++ cs.drop (k + 1))
        let (t, g') := make.run g
        g := g'
        line t
    return 0
  | _ => do IO.eprintln "random <n>, or files <n> <file>…"; return 1
