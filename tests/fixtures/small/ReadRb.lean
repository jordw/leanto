import Leanto.Backend.Ruby.RbFile
/-!
# What leanto reads Ruby as, for a comparison with Ruby's own parser (rb/read.rb)

`lean --run ReadRb.lean random <n>`: methods of random words that are nearly Ruby, one JSON line each, `{"text", "tree"}`: the text,
and the tree that it was read as, or `null`. `lean --run ReadRb.lean files <n> <file>…`: whole generated files, and those with one
character or line changed: the trees of all that is in one, if leanto takes it.
-/
open Lean Leanto.Backend.Ruby Leanto.Backend.Check.Read

partial def xj : X → Json
  | .id x => .arr #["id", x]
  | .cls x => .arr #["cls", x]
  | .int n s => .arr #["int", toString n ++ s]
  | .str s => .arr #["str", s]
  | .sym s => .arr #["sym", s]
  | .un o e => .arr #["un", o, xj e]
  | .bin o a b => .arr #["bin", o, xj a, xj b]
  | .call f es => .arr #["call", xj f, .arr (es.map xj).toArray]
  | .new c es => .arr #["new", c, .arr (es.map xj).toArray]
  | .mem e f => .arr #["mem", xj e, f]
  | .idx e i => .arr #["idx", xj e, xj i]
  | .arr es => .arr #["arr", .arr (es.map xj).toArray]
  | .dots e => .arr #["dots", xj e]
  | .kw f e => .arr #["kw", f, xj e]
  | .cond q a b => .arr #["cond", xj q, xj a, xj b]
  | .isNull e => .arr #["isNull", xj e]
  | .obj c fs => .arr #["obj", c, .arr (fs.map fun (f, e) => .arr #[.str f, xj e]).toArray]
  | .isA e cs _ => .arr #["isA", xj e, .arr (cs.map .str).toArray]
  | _ => .arr #["other"]
partial def sj (s : S) : Json :=
  let l (b : List S) : Json := .arr (b.map sj).toArray
  match s with
  | .set x e => .arr #["set", x, xj e]
  | .ret e => .arr #["ret", xj e]
  | .cont => .arr #["cont"]
  | .ifS q a b => .arr #["if", xj q, l a, l b]
  | .switch e cs d => .arr #["switch", xj e, .arr (cs.map fun (ls, _, b) => .arr #[.arr (ls.map xj).toArray, l b]).toArray, l (d.getD [])]
  | .loop b => .arr #["loop", l b]
  | .run e => .arr #["run", xj e]
  | _ => .arr #["other"]
def fj (f : Fun) : Json := .arr #["def", f.name, .arr (f.params.map (.str ·.1)).toArray, .arr (f.body.map sj).toArray]
def strs (xs : List String) : Json := .arr (xs.map .str).toArray
/-- The trees of a file, if leanto takes all of it. -/
def file (src : String) : Json := match File.parse src with
  | .error _ => .null
  | .ok p => .mkObj [("module", p.module_), ("requires", strs p.requires), ("hidden", strs p.hidden.reverse), ("unions", strs p.unions),
      ("enums", .arr (p.enums.map fun (n, vs) => .arr #[.str n, strs vs]).toArray), ("fns", .arr (p.fns.map fj).toArray),
      ("classes", .arr (p.classes.map fun c => .arr #[.str c.name, match c.of with | some m => .str m | none => .null, strs c.fields, .arr (c.inits.map xj).toArray, .bool c.copies]).toArray)]

/-! ## Methods at random -/

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick (xs : List String) : G String := return xs[← upto xs.length]!
def sep (n : Nat) (s : String) (g : G String) : G String := do return s.intercalate (← (List.range (← upto n)).mapM fun _ => g)

def variables := ["a", "b", "x1", "_y", "head", "nil_", "v", "naïve", "it", "p", "then_"]
def constants := ["T", "Node", "Rt", "A::B", "::A::B", "::Proc", "Rt::Cons", "T::VALUES", "A::b"]
def literals := ["0", "7", "42", "0x1F", "0xff", "1_000", "010", "0o7", "1.5", "5.", "18446744073709551615", "nil", "true", "false", "0b1", "1r", "00", ":a", ":a_1", ":A", ":\"a\"", ":a?", "?a", "%i[a b]", "%w[a]",
  "\"\"", "\"a\"", "\"\\\"\"", "\"\\\\\"", "\"\\n\\t\"", "\"é😀\"", "\"\\u{1F600}\"", "\"#\"", "\"\\#{a}\"", "\"#{a}\"", "\"#a\"", "\"\\x41\"", "\"'\"", "'a'", "\"a\" \"b\"", "\"\\d\"", "\"\\u00e9\"", "\"\\s\"", "\"#$a\""]
def ops := ["||", "&&", "==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "&", "^", ">>", "+", "&&", "==", "%", "/", "**", "<<", "|", "or", "and", "<=>", "=~", "..", "===", "="]
/-- A space, or now and then none or the line's end. -/
def gap : G String := do return match ← upto 40 with | 0 => "\n" | 1 | 2 => "" | 3 => "  " | 4 => " # a\n" | 5 => " \\\n" | _ => " "
partial def expr (d : Nat) : G String := do
  let e := expr (d - 1)
  match ← upto (if d == 0 then 5 else 37) with
  | 0 | 1 | 2 | 3 => pick variables
  | 4 => pick literals
  | 5 | 6 => return s!"({← e})"
  | 7 | 8 => return s!"{← pick ["!", "-", "!", "- ", "+", "~", "not "]}{← e}"
  | 9 | 10 => return s!"{← e}{← pick [".", ".", ".", "&.", "::"]}{← pick (["length", "nil?", "to_s", "new", "class", "call", "empty?", "call()", "if"] ++ variables)}"
  | 11 | 12 => return s!"{← e}{← pick ["", "", " "]}[{← e}]"
  | 13 | 14 => return s!"{← pick variables}{← pick ["", "", " "]}({← sep 4 ", " e})"
  | 15 => return s!"{← e}.{← pick (variables ++ ["call"])}({← sep 4 ", " e})"
  | 16 => return s!"[{← pick ["", "*", "**"]}{← e}, {← e}{← pick ["", ","]}]"
  | 17 | 18 => return s!"{← e}.is_a?({← pick (constants ++ ["a", "T, T"])})"
  | 19 => return s!"{← pick constants}.new{← pick ["", "(a)", "(a, b)", "()", " (a)", " a"]}"
  | 20 | 21 => return s!"{← e}{← gap}? {← e} : {← e}"
  | 22 => return s!"{← e}.with({← pick ["a:", "a: ", "b: ", "a : ", ":a => "]}{← e}{← pick ["", ", b:", ", c: 1"]})"
  | 23 => return s!"{← e}{← pick [".tap", ".tap", ".tap()", ".then"]}{← pick [" ", " ", "", "\n"]}\{ |{← pick ["v", "v", "a", "v, a", "T"]}| {← e} }"
  | 24 | 35 => return s!"({← e} {← pick ["unless", "if", "unless"]} {← e})"
  | 25 | 26 => return s!"Rt.{← pick ["nat", "list_of", "pair"]}({← e}, \"a\"){← pick [" ", "", "\n"]}\{ |{← pick ["v", "a", "v, a", "", "T"]}| {← e} }"
  | 27 => return s!"Rt.{← pick ["is", "one_of"]}({← e}, {← pick constants}, \"a\")"
  | 28 => return s!"{← pick variables} {← pick ["-", "*", "&", "["]}{← e}"
  | _ => return s!"{← e}{← gap}{← pick ops}{← gap}{← e}"
def pad (ls : List String) : List String := ls.map ("  " ++ ·)
partial def stmts (d : Nat) (n : Nat := 3) : G (List String) := do return (← (List.range (← upto (n + 1))).mapM fun _ => stmt d).flatten
where
  ifS (d : Nat) (word : String) : G (List String) := do
    let more ← match ← upto 6 with
      | 0 | 1 => ifS (d - 1) "elsif"
      | 2 | 3 => do pure ("else" :: pad (← stmts (d - 1)) ++ ["end"])
      | _ => pure [if (← upto 30) == 0 then "" else "end"]
    return s!"{word} {← expr 2}{← pick ["", "", "", "", "", "", "", " then"]}" :: pad (← stmts (d - 1)) ++ more
  stmt (d : Nat) : G (List String) := do
    match ← upto (if d == 0 then 10 else 16) with
    | 0 | 1 | 2 => return [s!"return {← expr 3}"]
    | 3 | 4 => return [s!"{← pick (variables ++ ["T", "@a"])} = {← expr 3}"]
    | 5 => return [← expr 3]
    | 6 | 7 => return [s!"{← pick ["return ", "next", "", "a = ", "return "]}{← expr 1} {← pick ["if", "unless", "while", "rescue"]} {← expr 2}"]
    | 8 => return [s!"next {← pick ["if", "unless"]} {← expr 2}"]
    | 9 => return [← pick ["next", "a", "break", "return", "a += 1", "f(a)", "a.b = 1", "a = b = c", "a, b = c", "a; b", "yield a", "# a", "puts a", "return a, b", "f a", "begin", "a = if b", "a.b", "a ? b : c"]]
    | 10 | 11 => return s!"while {← pick ["true", "true", "a"]}" :: pad (← stmts (d - 1)) ++ ["end"]
    | 12 | 13 => do
      let arms ← (List.range (← upto 4)).mapM fun _ => return s!"when {← pick [":a", ":a, :b", "T", "::A::B, T", "\"a\"", "a", "*a"]}{← pick ["", "", "", " then"]}" :: pad (← stmts (d - 1))
      let other ← if (← upto 2) == 0 then (do pure ("else" :: pad (← stmts (d - 1)))) else pure []
      return s!"case {← expr 2}" :: arms.flatten ++ other ++ ["end"]
    | _ => ifS d "if"
def function (i : Nat) : G String := do
  let ps ← sep 4 ", " do return s!"{← pick variables}{← pick ["", "", "", "", "", "", "", "", ":", " = 1"]}"
  let head := s!"def f{i}{← pick [s!"({ps})", s!"({ps})", "", s!" {ps}"]}"
  if (← upto 5) == 0 then return s!"{head} = {← expr 3}{← pick ["", "", "", " if a"]}"
  return "\n".intercalate (head :: pad (← stmts 3) ++ ["end"])

def line (src : String) (tree : Json) : IO Unit := IO.println (Json.mkObj [("text", .str src), ("tree", tree)]).compress
def main : List String → IO UInt32
  | ["random", n] => do
    let mut g := mkStdGen 1
    for i in List.range n.toNat! do
      let (src, g') := (function i).run g
      g := g'
      line src (match Read.readFn src with | .ok f => fj f | .error _ => .null)
    return 0
  | "files" :: n :: files => do
    let mut g := mkStdGen 1
    for f in files do
      let src ← IO.FS.readFile f
      line src (file src)
      let ls := src.splitOn "\n"
      -- a small part of it, for time: the first items, and the last methods; with one character or line changed
      let top := (ls.takeWhile (· != "  class << self")).take 60
      let top := (top.reverse.dropWhile (· != "  end")).reverse
      let small := top ++ [""] ++ ["  class << self"] ++ (((ls.dropWhile (· != "  class << self")).drop 1).take 40 |>.reverse.dropWhile (· != "    end")).reverse ++ ["  end", "end", ""]
      let small := if top.isEmpty then ls.takeWhile (· != "  class << self") ++ small.drop 1 else small
      if (file ("\n".intercalate small)).isNull then continue
      for _ in List.range n.toNat! do
        let make : G String := do
          match ← upto 5 with
          | 0 => let k ← upto small.length; return "\n".intercalate (small.take k ++ small.drop (k + 1))
          | 1 => let k ← upto small.length; return "\n".intercalate (small.take k ++ (← pick ["", "  ", "x = 1", "# a", "end", "    end", "  end", "    private", "=begin", "__END__", "    include B", "    def x = 1", "  A = 1", "\\"]) :: small.drop k)
          | 2 => let k ← upto small.length; let j ← upto small.length; return "\n".intercalate (small.take k ++ small.drop j)
          | _ =>
            let cs := ("\n".intercalate small).toList
            let k ← upto cs.length
            return String.ofList (cs.take k ++ (← pick ["", "(", ")", "\"", " ", "\n", ":", "0", "a", "=", ",", "\\", "#", "\r", ";", "!", ".", "@", "|", "?", "&", "\t", "::"]).toList ++ cs.drop (k + (← upto 2)))
        let (t, g') := make.run g
        g := g'
        line t (file t)
    return 0
  | _ => do IO.eprintln "random <n>, or files <n> <file>…"; return 1
