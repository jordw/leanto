import Leanto.Backend.Check.Quote
import Leanto.Backend.Go.GoRead
import Leanto.Backend.Go.GoDigits
import Leanto.Backend.Go.GoChars
import Leanto.Backend.Go.GoModel
/-!
# rt/*.go, read, and what it does

`rt` is the functions of the runtime that gen writes beside generated code, as `functions` reads them from those files when this file is
built. The theorems are about `rt`. `eval` and `run` say what they do. Trusted: that Go does this. What has no meaning here (`none`) is
a panic, or code that the runtime doesn't have.

* Memory is a list of cells, each made by `new`, `&T{…}`, `make` or a `var` whose address is taken; nothing is ever freed. The elements of
  a slice are cells one after another, so `&c[i]` is a cell's address.
* A string is the characters that its bytes are the UTF-8 of, and an index into it is one of bytes, where a character starts. Or it is the
  memory of a big number's words (`wordsString`), of which only the number is asked.
* A `[]byte` is where characters were written into it. To write over bytes that were written has no meaning here: who proves that a
  function returns has proved that it doesn't.
* What math/big, math/bits, strconv, unicode/utf8 and sync/atomic do is said by `method`, `builtin`. How much memory the words of a number
  have (`cap`), and whether `CompareAndSwap` finds what another goroutine left, is any answer (`Mod.any`).
-/
namespace Leanto.Backend.Go.Rt
open Lean Check.Read RuntimeGo

/-- A function's code. -/
inductive G where
  /-- `x, y := e` -/
  | decl (xs : List String) (es : List X)
  /-- `x, x.f, x[i], *x = …` -/
  | set (ls es : List X)
  | ret (es : List X)
  | run (e : X)
  | ifS (init : List G) (q : X) (a b : List G)
  | forS (init : List G) (q : X) (post b : List G)
  /-- `for i, x := range e` -/
  | range (i x : String) (e : X) (b : List G)
  | brk
  deriving Repr, Inhabited
structure Func where
  name : String
  params : List (String × String)
  /-- the types of what it returns -/
  rets : List String
  body : List G
  deriving Repr, Inhabited

/-! ## Reading -/

def lang : Lang := { Read.lang with unused := ["<<=", ">>=", "&^=", "<-", "/=", "%=", "&=", "|=", "^=", "&^", "~"], escapes := ['x', 'U'] }
/-- A type, by the text that it has here. -/
partial def type : R String := do
  match ← peek with
  | .sym "*" => skip1; return "*" ++ (← type)
  | .sym "[" => skip1; if let .int n _ ← peek then (do skip1; eat "]"; return s!"[{n}]" ++ (← type)) else (do eat "]"; return "[]" ++ (← type))
  | .sym "..." => skip1; return "[]" ++ (← type)
  | .word "map" => skip1; eat "["; discard type; eat "]"; discard type; return "map"
  | .word "func" => skip1; discard <| parts type ")"; (do if ← isSym "(" then discard <| parts type ")" else discard type); return "func"
  | .word x =>
    skip1
    let x ← if ← isSym "." then (do skip1; return x ++ "." ++ (← anyName)) else pure x
    if ← isSym "[" then discard <| parts type "]"
    return x
  | _ => fail "expected a type"
/-- The types that a conversion is to. -/
def numbers : List String := ["uint64", "int64", "int", "rune", "byte"]
def grammar : Grammar := { Read.grammar with
  level
    | .sym s => match s with
      | "||" => some (s, 1) | "&&" => some (s, 2) | "==" | "!=" | "<" | "<=" | ">" | ">=" => some (s, 3)
      | "+" | "-" | "^" | "|" => some (s, 4) | "*" | "/" | "%" | ">>" | "<<" | "&" => some (s, 5) | _ => none
    | _ => none
  primary self := do
    let literal : R Bool := do let s ← get; return (← isSym "{") && (s.deep > 0 || !s.bare)
    let fields (t : String) : R X := do
      let es ← parts (do if (← peek) matches .word _ && (← isSym ":" 1) then (do let f ← anyName; skip1; return (f, ← self 0)) else return ("", ← self 0)) "}"
      return .obj t es
    match ← peek with
    | .int n _ => skip1; return .int n
    | .chr n => skip1; return .chr n
    | .str s => skip1; return .str s
    | .sym "(" =>
      -- `(*T)(e)`
      if ← isSym "*" 1 then
        let s ← get
        try skip1; let t ← type; eat ")"; eat "("; let e ← self 0; eat ")"; return .cast t e catch _ => set s
      match ← parts (self 0) ")" with | [e] => return e | _ => fail "expected one value"
    | .sym "[" => let t ← type; if ← isSym "(" then (do skip1; let e ← self 0; eat ")"; return .cast t e) else fields t
    | .word "map" => let t ← type; fields t
    | .word x =>
      if x == "make" || x == "new" then
        skip1; eat "("; let t ← type
        let es ← if ← isSym "," then parts (self 0) ")" else (do eat ")"; return [])
        return .call (.id s!"{x} {t}") es
      if Read.keywords.contains x then fail "expected a value"
      skip1
      if numbers.contains x && (← isSym "(") then skip1; let e ← self 0; eat ")"; return .cast x e
      -- a type's arguments, which Go checks
      if (← isSym "[") && ["List", "Pair", "cells"].contains x then discard <| parts type "]"
      if ← literal then return ← fields x
      return .id x
    | _ => fail "expected an expression"
  suffix self a := do
    match ← peek with
    | .sym "." =>
      skip1
      let f ← anyName
      return some (match a with
        | .id x => if ["big", "bits", "math", "strconv", "utf8", "unsafe", "slices", "fmt"].contains x then .id s!"{x}.{f}" else .mem a f
        | a => .mem a f)
    | .sym "(" => return some (.call a (← parts (do let e ← self 0; if ← isSym "..." then skip1; return .dots e else return e) ")"))
    | .sym "[" =>
      skip1
      let deep (p : R X) : R X := do modify ({ · with deep := (← get).deep + 1 }); let e ← p; modify fun s => { s with deep := s.deep - 1 }; return e
      let i ← if ← isSym ":" then pure (X.int 0) else deep (self 0)
      if ← isSym "]" then skip1; return some (.idx a i)
      eat ":"
      if ← isSym "]" then skip1; return some (.slice a i (.id "end"))
      let j ← deep (self 0)
      if ← isSym ":" then skip1; let k ← deep (self 0); eat "]"; return some (.call (.id "slice3") [a, i, j, k])
      eat "]"
      return some (.slice a i j)
    | _ => return none }

/-- An expression before a block. -/
def header : R X := do
  modify ({ · with bare := true })
  let e ← expr grammar
  modify ({ · with bare := false })
  return e
def one : X := .int 1
partial def commas {α} (p : R α) : R (List α) := do let e ← p; if ← isSym "," then skip1; return e :: (← commas p) else return [e]
def newName : R String := do let x ← anyName; if Read.keywords.contains x then fail "expected a name" else return x
/-- `x := e`, `x = e`, `x++`, `x += e`, `f(e)` -/
def simple (e : R X := expr grammar) : R G := do
  let ls ← commas e
  let on (o : String) (r : X) : R G := match ls with | [l] => return .set [l] [.bin o l r] | _ => fail "expected one"
  match ← peek with
  | .sym ":=" => skip1; return .decl (← ls.mapM fun | .id x => pure x | _ => fail "expected names") (← commas e)
  | .sym "=" => skip1; return .set ls (← commas e)
  | .sym "++" => skip1; on "+" one
  | .sym "--" => skip1; on "-" one
  | .sym "+=" => skip1; on "+" (← e)
  | .sym "-=" => skip1; on "-" (← e)
  | .sym "*=" => skip1; on "*" (← e)
  | _ => match ls with | [e] => return .run e | _ => fail "expected one value"
def yes : X := .id "true"
mutual
partial def block : R (List G) := do
  eat "{"
  let b ← lines
  line; eat "}"
  return b
partial def lines (acc : List G := []) : R (List G) := do
  if [Word.sym "}", .word "case", .word "default", .eof].contains (← tok).w then return acc
  line
  lines (acc ++ (← statement))
partial def statement : R (List G) := do
  match ← peek with
  | .word "return" => skip1; return [.ret (← commas (expr grammar))]
  | .word "break" => skip1; return [.brk]
  | .word "var" =>
    skip1
    let xs ← commas newName
    let t ← type
    -- (the closure of `bigOfDigits`, which `lift` takes out)
    if t == "func" then return []
    return xs.map fun x => .decl [x] [.call (.id s!"var {t}") []]
  | .word "if" => skip1; return [← ifS]
  | .word "switch" =>
    skip1; eat "{"
    return ← cases
  | .word "for" =>
    skip1
    if ← isSym "{" then return [.forS [] yes [] (← block)]
    -- `for i := range e`, `for i, x := range e`
    let s ← get
    if let some (i, x) ← Read.try? (do
      let xs ← commas newName; eat ":="; eatWord "range"
      match xs with | [i] => return (i, "_") | [i, x] => return (i, x) | _ => fail "expected two") then
      let e ← header
      return [.range i x e (← block)]
    set s
    let init ← if ← isSym ";" then pure [] else (do return [← simple header])
    unless ← isSym ";" do match init with
      | [.run q] => return [.forS [] q [] (← block)]
      | _ => fail "expected ;"
    skip1
    let q ← if ← isSym ";" then pure yes else header
    eat ";"
    let post ← if ← isSym "{" then pure [] else (do return [← simple header])
    return [.forS init q post (← block)]
  | _ => return [← simple]
partial def ifS : R G := do
  let first ← simple header
  let (init, q) ← if ← isSym ";" then (do skip1; return ([first], ← header)) else match first with | .run q => pure ([], q) | _ => fail "expected a test"
  let a ← block
  let b ← if ← isWord "else" then (do skip1; if ← isWord "if" then (do skip1; return [← ifS]) else block) else pure []
  return .ifS init q a b
/-- `case q: b`, which each end without going on to the next. -/
partial def cases : R (List G) := do
  line
  if ← isSym "}" then skip1; return []
  if ← isWord "default" then
    skip1; eat ":"; let b ← lines; line; eat "}"; return b
  eatWord "case"; let q ← expr grammar; eat ":"
  let b ← lines
  return [.ifS [] q b (← cases)]
end

def func : R Func := do
  line; eatWord "func"
  let recv ← if ← isSym "(" then (do skip1; let x ← newName; let t ← type; eat ")"; return [(x, t)]) else pure []
  let name ← newName
  if ← isSym "[" then
    skip1
    discard <| commas newName; discard type; eat "]"
  -- `a, b T`: the names without a type have the next one's
  let ps ← parts (do
    let x ← newName
    if (← isSym ",") || (← isSym ")") then return (x, "") else return (x, ← type)) ")"
  let ps := ps.foldr (fun (x, t) ps => (x, if t == "" then ((ps.head?.map (·.2)).getD "") else t) :: ps) []
  let rets ← if ← isSym "(" then parts type ")" else if ← isSym "{" then pure [] else (do return [← type])
  let b ← block
  unless (← tok).w == .eof do fail "expected the end"
  return ⟨String.join (recv.map fun (_, t) => (t.dropWhile (· == '*')).toString ++ ".") ++ name, recv ++ ps, rets, b⟩

/-- The functions of a file, each on its own; `conv`, the closure of `bigOfDigits`, is one that has what it uses of that as arguments. -/
partial def texts (text : String) : List String :=
  let rec go : List String → List String
    | [] => []
    | l :: ls => if l.startsWith "func " then
        if l.endsWith "}" then (match l.splitOn " { return " with
          | [a, b] => a ++ " {\n\treturn " ++ (b.dropEnd 2).toString ++ "\n}" | _ => l) :: go ls else let more := ls.takeWhile (· != "}"); "\n".intercalate (l :: more ++ ["}"]) :: go (ls.drop (more.length + 1))
      else go ls
  let lift (t : String) : List String := match t.splitOn "\tconv = func(s string) (*big.Int, bool) {\n" with
    | [a, b] => match b.splitOn "\n\t}\n\treturn conv(s)" with
      | [c, d] => [s!"{(a.splitOn "\tvar conv func(s string) (*big.Int, bool)\n").foldl (· ++ ·) ""}\treturn conv(pow10, s){d}",
          s!"func conv(pow10 map[int]*big.Int, s string) (*big.Int, bool) \{\n{(c.replace "\n\t" "\n").replace "conv(s[" "conv(pow10, s["}\n}"]
      | _ => [t]
    | _ => [t]
  (go (text.splitOn "\n")).flatMap lift
/-- A line without its comment. -/
def uncomment (l : String) : String :=
  -- `inside`: a literal that `q` ends
  let rec go (inside : Bool) (q : Char) : List Char → List Char
    | [] => []
    | '\\' :: c :: r => '\\' :: c :: go inside q r
    | '/' :: '/' :: r => if inside then '/' :: '/' :: go inside q r else []
    | c :: r => c :: (if inside then go (c != q) q r else go (c == '"' || c == '\'') c r)
  (String.ofList (go false '"' l.toList)).trimAsciiEnd.toString
/-- `var x = func() T { … }()` as a function of that name; a line of code to a line. -/
def oneLine (l : String) : String := match l.splitOn " = func() " with
  | [a, b] => if a.startsWith "var " && b.endsWith "}()" then match b.splitOn " { " with
      | [t, c] => s!"func {(a.drop 4).toString}() {t} \{\n\t" ++ "\n\t".intercalate ((c.dropEnd 4).toString.splitOn "; ") ++ "\n}" | _ => l else l
  | _ => l
/-- `const x = e` -/
def constants (text : String) : List (String × X) := (text.splitOn "\n").filterMap fun l => match (uncomment l).splitOn " = " with
  | [a, e] => if a.startsWith "const " then match Check.Read.run lang (do line; expr grammar) e with | .ok e => some ((a.drop 6).toString, e) | .error _ => none else none
  | _ => none
mutual
partial def takes (x : String) : X → Bool
  | .un "&" (.id y) => x == y
  | .un _ e | .mem e _ | .dots e | .cast _ e => takes x e | .bin _ a b | .idx a b => takes x a || takes x b
  | .call f es => takes x f || es.any (takes x) | .slice a i j => [a, i, j].any (takes x) | .obj _ fs => fs.any (takes x ·.2) | _ => false
partial def takesG (x : String) : G → Bool
  | .decl _ es | .ret es => es.any (takes x) | .set ls es => (ls ++ es).any (takes x) | .run e => takes x e
  | .ifS i q a b | .forS i q a b => takes x q || (i ++ a ++ b).any (takesG x) | .range _ _ e b => takes x e || b.any (takesG x) | .brk => false
end
/-- An argument whose address the function takes is a cell from the start. -/
def boxed (f : Func) : Func := { f with body := (f.params.filter fun (x, _) => f.body.any (takesG x)).map (fun (x, _) => .decl [x] [.call (.id "cell") [.id x]]) ++ f.body }
def functions (text : String) : List Func × List String :=
  (texts ("\n".intercalate (((text.splitOn "\n").map (oneLine ∘ uncomment)).filter (!·.trimAscii.isEmpty)))).foldr (fun t (fs, no) => match Check.Read.run lang func t with | .ok f => (boxed f :: fs, no) | .error e => (fs, s!"{(t.splitOn "\n").headD ""}: {e}" :: no)) ([], [])

/-! ## Values and memory -/

inductive V where
  /-- a number of the type `t` -/
  | i (t : String) (n : Int)
  /-- a constant without a type -/
  | lit (n : Int)
  | b (b : Bool)
  | s (cs : List Char)
  /-- a string that is the memory of the words of `n` -/
  | w (n : Nat)
  /-- `[]big.Word`, of `n` -/
  | ws (n : Nat)
  | nil
  /-- the address of a cell -/
  | p (a : Nat)
  | o (t : String) (fs : List (String × V))
  /-- the address of a field of the structure in a cell -/
  | pf (a : Nat) (f : String)
  /-- a slice: the cells from `a` on -/
  | sl (a len cap : Nat)
  /-- a `[]byte`: of what is in the cell `a`, the bytes from `from_` on -/
  | bs (a from_ len cap : Nat)
  | fn (k : Nat)
  /-- a value of a type that the function knows nothing of -/
  | any (v : Model.Val)
  /-- a variable that is the cell `a` -/
  | at_ (a : Nat)
  /-- in a cell: a `big.Int`, and whether its words are also those of a string, so that nothing may write to them; bytes, by where characters start; a map from numbers -/
  | big (z : Int) (view : Bool)
  | room (cs : List (Nat × Char))
  | map (kvs : List (Int × V))
  deriving Repr, Inhabited, BEq
abbrev Heap := List V
abbrev Env := List (String × V)

/-- What each type of number has. (`int` is of 64 bits.) -/
def wrap (t : String) (n : Int) : Int :=
  if t = "uint64" then n % 18446744073709551616 else if t = "byte" then n % 256 else
  if t = "rune" then (n + 2147483648) % 4294967296 - 2147483648 else (n + 9223372036854775808) % 18446744073709551616 - 9223372036854775808
def size (cs : List Char) : Nat := (cs.map Char.utf8Size).sum
/-- `s[n:]`, `s[:n]`, where a character starts at the byte `n`. -/
def cutAt : Nat → List Char → Option (List Char × List Char)
  | 0, cs => some ([], cs)
  | n + 1, c :: cs => if c.utf8Size ≤ n + 1 then (cutAt (n + 1 - c.utf8Size) cs).map fun (a, b) => (c :: a, b) else none
  | _ + 1, [] => none
termination_by n => n
decreasing_by have := Char.utf8Size_pos c; omega

def slices : List String := ["[]T", "[]A", "[]B", "[]rune", "[]byte", "[]List"]
/-- The value of a type that nothing was given for. -/
def zero (t : String) (H : Heap) : Option (V × Heap) :=
  let ext : List (String × V) := [("used", .i "int64" 0), ("size", .i "int" 0), ("buf", .nil), ("next", .nil), ("back", .b false)]
  if t = "Nat" then some (.o t [("small", .i "uint64" 0), ("big", .s [])], H) else if t = "Int" then some (.o t [("small", .i "int64" 0), ("big", .s [])], H)
  else if t = "Chars" then some (.o t [("s", .s []), ("x", .nil)], H) else if t = "List" then some (.o t [("Head", .any .unset), ("Tail", .nil)], H)
  else if t = "Pair" then some (.o t [("A", .any .unset), ("B", .any .unset)], H)
  else if t = "ext" then some (.o t ext, H) else if t = "tied" then some (.o t (("rest", .o "Chars" [("s", .s []), ("x", .nil)]) :: ext), H)
  else if t = "room" then some (.o t (("small", .bs H.length 0 32 32) :: ext), H ++ [.room []])
  else if t = "big.Int" then some (.big 0 false, H) else if t = "T" ∨ t = "B" then some (.any .unset, H) else none
/-- `v`, if it is a constant, as what has the type of `w`. -/
def like (w v : V) : Option V := match v, w with
  | .lit n, .i t _ => if wrap t n = n then some (.i t n) else none
  | .lit _, .lit _ => some v | .lit _, _ => none | v, _ => some v
def setField (f : String) (v : V) : List (String × V) → Option (List (String × V))
  | [] => none
  | (g, w) :: fs => if g = f then (like w v).map fun v => (g, v) :: fs else (setField f v fs).map ((g, w) :: ·)
/-- `T{f: v}`; without the names of its fields, all of them. -/
def make (t : String) (fs : List (String × V)) (H : Heap) : Option (V × Heap) :=
  if t = "map" then (if fs.isEmpty then some (.p H.length, H ++ [.map []]) else none)
  else (zero t H).bind fun (z, H) => match z with
    | .o _ zs => (if fs.all (·.1 = "") ∧ fs ≠ [] then (if fs.length = zs.length then some ((zs.map (·.1)).zip (fs.map (·.2))) else none) else fs.foldlM (fun zs (f, v) => setField f v zs) zs).map fun zs => (.o t zs, H)
    | _ => none
def same : V → V → Option Bool
  | .i _ a, .i _ b | .lit a, .lit b => some (decide (a = b)) | .b a, .b b => some (a == b) | .s a, .s b => some (decide (a = b))
  | .w n, .w m => some (decide (n = m)) | .w _, .s [] | .s [], .w _ => some false
  | .nil, .nil => some true | .p _, .nil | .nil, .p _ | .pf .., .nil | .nil, .pf .. => some false
  | .o "Nat" [(_, .i _ a), (_, x)], .o "Nat" [(_, .i _ b), (_, y)] | .o "Int" [(_, .i _ a), (_, x)], .o "Int" [(_, .i _ b), (_, y)] =>
    (match x, y with | .s [], .s [] => some true | .w n, .w m => some (decide (n = m)) | .w _, .s [] | .s [], .w _ => some false | _, _ => none).map (decide (a = b) && ·)
  | _, _ => none
def binop (o : String) (a b : V) : Option V := (like b a).bind fun a => (like a b).bind fun b =>
  if o = "==" then (same a b).map .b else if o = "!=" then (same a b).map (.b !·) else match a, b with
  | .i t a, .i u b => if t ≠ u then none
    else if o = "<" then some (.b (decide (a < b))) else if o = "<=" then some (.b (decide (a ≤ b))) else if o = ">" then some (.b (decide (b < a))) else if o = ">=" then some (.b (decide (b ≤ a)))
    else if o = "+" then some (.i t (wrap t (a + b))) else if o = "-" then some (.i t (wrap t (a - b))) else if o = "*" then some (.i t (wrap t (a * b)))
    else if b = 0 then none else if o = "/" then some (.i t (wrap t (a.tdiv b))) else if o = "%" then some (.i t (wrap t (a.tmod b))) else none
  | .lit a, .lit b => if o = "+" then some (.lit (a + b)) else if o = "-" then some (.lit (a - b)) else if o = "*" then some (.lit (a * b)) else none
  | _, _ => none
/-- What is at an address. -/
def load (H : Heap) : V → Option V
  | .p a | .at_ a => H[a]?
  | .pf a f => match H[a]? with | some (.o _ fs) => fs.lookup f | _ => none
  | _ => none
def field (H : Heap) (v : V) (f : String) : Option V := match v with
  | .o _ fs => fs.lookup f
  | v => match load H v with | some (.o _ fs) => fs.lookup f | _ => none
def nat? : V → Option Nat | .i _ n | .lit n => if 0 ≤ n then some n.toNat else none | _ => none
def index (H : Heap) (v i : V) : Option V := (nat? i).bind fun i => match v with
  | .ws n => if i < n.log2 / 64 + 1 then some (.i "uint64" ((n / 18446744073709551616 ^ i % 18446744073709551616 : Nat) : Int)) else none
  | .sl a len _ => if i < len then H[a + i]? else none
  -- the first byte of a character, or the string's last
  | .s cs => ((cutAt i cs).bind fun (_, cs) => cs.head?.bind fun c => (String.utf8EncodeChar c).head?.map fun b => .i "byte" b.toNat)
      <|> (if i + 1 = size cs then cs.getLast?.bind fun c => (String.utf8EncodeChar c).getLast?.map fun b => .i "byte" b.toNat else none)
  | .p a => match H[a]? with | some (.map kvs) => kvs.lookup (i : Int) | _ => none
  | _ => none
def slice (v : V) (i j : Nat) : Option V := match v with
  | .s cs => (cutAt j cs).bind fun (a, _) => if i ≤ j then (cutAt i a).map (.s ·.2) else none
  | .sl a _ cap => if i ≤ j ∧ j ≤ cap then some (.sl (a + i) (j - i) (cap - i)) else none
  | .bs a k _ cap => if i ≤ j ∧ j ≤ cap then some (.bs a (k + i) (j - i) (cap - i)) else none
  | _ => none
/-- `v[i:j:k]` -/
def slice3 : List V → Option V
  | [.sl a _ cap, i, j, k] => (nat? i).bind fun i => (nat? j).bind fun j => (nat? k).bind fun k => if i ≤ j ∧ j ≤ k ∧ k ≤ cap then some (.sl (a + i) (j - i) (k - i)) else none
  | _ => none
def length : V → Option Nat | .s cs => some (size cs) | .sl _ n _ | .bs _ _ n _ => some n | _ => none
/-- Characters into bytes that weren't written before. -/
def write (H : Heap) (a at_ : Nat) (cs : List Char) : Option Heap := match H[a]? with
  | some (.room ds) => if ds.all fun (i, d) => i + d.utf8Size ≤ at_ ∨ at_ + size cs ≤ i then
      some (H.set a (.room (ds ++ (cs.foldl (fun (at_, r) c => (at_ + c.utf8Size, r ++ [(at_, c)])) (at_, [])).2))) else none
  | _ => none
/-- The characters whose bytes are those from `i` to `j`. -/
def chars (ds : List (Nat × Char)) (i j : Nat) : Option (List Char) :=
  if i = j then some [] else (ds.lookup i).bind fun c => if i + c.utf8Size ≤ j then (chars ds (i + c.utf8Size) j).map (c :: ·) else none
termination_by j - i
decreasing_by have := Char.utf8Size_pos c; omega
def chr? : V → Option Char | .i "rune" n => if n.toNat.isValidChar ∧ 0 ≤ n then some (Char.ofNat n.toNat) else none | _ => none
def rune (c : Char) : V := .i "rune" c.toNat
def int (n : Nat) : V := .i "int" n

structure Mod where
  fns : List Func
  consts : List (String × X)
  host : Nat → List V → Option V
  /-- how much more memory than was asked for there is -/
  more : Nat → Nat
  /-- whether nothing came between, where a goroutine takes the rest of a room -/
  alone : Bool

/-- Whether `v` is the address `a`. -/
def isAt (v : V) (a : Nat) : Bool := match v with | .p b => decide (b = a) | _ => false
/-- `z.m(…)` of math/big, where `z` is the cell `a`. -/
def bigM (H : Heap) (a : Nat) (m : String) (vs : List V) : Option (List V × Heap) := match H[a]? with
  | some (.big z view) =>
    let put (x : Int) : Option (List V × Heap) := if view then none else some ([.p a], H.set a (.big x false))
    let get (v : V) : Option Int := match v with | .p b | .at_ b => (match H[b]? with | some (.big x _) => some x | _ => none) | _ => none
    let out (v : V) : Option (List V × Heap) := some ([v], H)
    match vs with
    | [] =>
      if m = "Sign" then out (.i "int" z.sign) else if m = "IsUint64" then out (.b (decide (0 ≤ z ∧ z < 18446744073709551616))) else if m = "IsInt64" then out (.b (decide (-9223372036854775808 ≤ z ∧ z < 9223372036854775808)))
      else if m = "Uint64" then (if 0 ≤ z ∧ z < 18446744073709551616 then out (.i "uint64" z) else none) else if m = "Int64" then (if -9223372036854775808 ≤ z ∧ z < 9223372036854775808 then out (.i "int64" z) else none)
      else if m = "Bits" then some ([.ws z.natAbs], H.set a (.big z true)) else if m = "String" then out (.s (toString z).toList) else none
    | [.i "uint64" n] => if m = "SetUint64" then put n else none
    | [.i "int64" n] => if m = "SetInt64" then put n else none
    | [.ws n] => if m = "SetBits" then (if view then none else some ([.p a], H.set a (.big n true))) else none
    | [.s cs, .lit 10] => if m = "SetString" then (match Leanto.Verification.signed cs with | some x => if view then none else some ([.p a, .b true], H.set a (.big x false)) | none => some ([.nil, .b false], H)) else none
    | [x] => (get x).bind fun y =>
      if m = "Cmp" then out (.i "int" (if z < y then -1 else if z = y then 0 else 1))
      -- (its own words, of which only the sign changes)
      else if m = "Neg" then (if isAt x a then some ([.p a], H.set a (.big (-z) view)) else put (-y)) else none
    | [x, y] => (get x).bind fun x => (get y).bind fun y =>
      if m = "Add" then put (x + y) else if m = "Sub" then put (x - y) else if m = "Mul" then put (x * y) else if y = 0 then none
      else if m = "Quo" then put (x.tdiv y) else if m = "Rem" then put (x.tmod y) else if m = "Div" then put (x / y) else if m = "Mod" then put (x % y) else none
    | [x, y, .nil] => (get x).bind fun x => (get y).bind fun y => if m = "Exp" ∧ 0 ≤ y then put (x ^ y.toNat) else none
    | _ => none
  | _ => none
/-- How many words of 64 bits the number `n`, not 0, takes. -/
def words (n : Nat) : Nat := n.log2 / 64 + 1
/-- `new(T)` -/
def news : List (String × String) := [("new big.Int", "big.Int"), ("new ext", "ext"), ("new room", "room"), ("new Chars", "Chars")]
/-- A function of Go's own. -/
def builtin (M : Mod) (H : Heap) (f : String) (vs : List V) : Option (List V × Heap) :=
  let out (v : V) : Option (List V × Heap) := some ([v], H)
  match vs with
  | [] => if f = "var big.Int" then some ([.at_ H.length], H ++ [.big 0 false]) else (news.lookup f).bind fun t => (zero t H).map fun (z, H) => ([.p H.length], H ++ [z])
  | [.s cs] =>
    if f = "len" then out (int (size cs)) else if f = "utf8.ValidString" then out (.b true)
    else if f = "utf8.DecodeRuneInString" then cs.head?.map fun c => ([rune c, int c.utf8Size], H) else if f = "utf8.DecodeLastRuneInString" then cs.getLast?.map fun c => ([rune c, int c.utf8Size], H) else none
  | [.w n] => if f = "stringWords" then out (.ws n) else none
  | [.ws n] => if f = "wordsString" then (if 0 < n then out (.w n) else none) else if f = "len" then out (int (words n)) else if f = "cap" then out (int (words n + M.more H.length)) else if f = "slices.Clone" then out (.ws n) else none
  | [.sl _ n _] => if f = "len" then out (int n) else none
  | [.bs a 0 n _] => if f = "text" then (match H[a]? with | some (.room ds) => (chars ds 0 n).map fun cs => ([.s cs], H) | _ => none) else if f = "len" then out (int n) else if f = "unsafe.SliceData" then out (.bs a 0 n n) else none
  | [.i t n] =>
    if f = "big.NewInt" ∧ t = "int64" then some ([.p H.length], H ++ [.big n false]) else if f = "strconv.Itoa" then out (.s (toString n).toList)
    else if f = "utf8.RuneLen" then (chr? (.i t n)).map fun c => ([int c.utf8Size], H)
    else if f = "make []List" then (if 0 ≤ n then some ([.sl H.length n.toNat n.toNat], H ++ List.replicate n.toNat (.o "List" [("Head", .any .unset), ("Tail", .nil)])) else none)
    else if f = "make []T" ∨ f = "make []B" then (if 0 ≤ n then some ([.sl H.length n.toNat n.toNat], H ++ List.replicate n.toNat (.any .unset)) else none)
    else if f = "make []byte" then (if 0 ≤ n then some ([.bs H.length 0 n.toNat n.toNat], H ++ [.room []]) else none) else none
  | [.lit n] => if f = "big.NewInt" then some ([.p H.length], H ++ [.big n false]) else none
  | [.i t n, .lit 10] => if (f = "strconv.FormatUint" ∧ t = "uint64") ∨ (f = "strconv.FormatInt" ∧ t = "int64") then out (.s (toString n).toList) else none
  | [.i "uint64" a, .i "uint64" b, .lit 0] => if f = "bits.Add64" then some ([.i "uint64" ((a + b) % 18446744073709551616), .i "uint64" ((a + b) / 18446744073709551616)], H) else none
  | [.i "uint64" a, .i "uint64" b] => if f = "bits.Mul64" then some ([.i "uint64" (a * b / 18446744073709551616), .i "uint64" (a * b % 18446744073709551616)], H) else none
  | _ => none
def convert (t : String) (v : V) : Option V := match v with
  | .nil => if slices.contains t then some (.sl 0 0 0) else none
  | .bs .. => if t = "*byte" ∨ t = "unsafe.Pointer" then some v else none
  | .i _ n => some (.i t (wrap t n)) | .lit n => if wrap t n = n then some (.i t n) else none | _ => none
def globals (x : String) : Option V :=
  if x = "true" then some (.b true) else if x = "false" then some (.b false) else if x = "nil" then some .nil
  else if x = "math.MaxInt" ∨ x = "math.MaxInt64" then some (.lit (9223372036854775808 - 1)) else if x = "math.MinInt64" then some (.lit (-9223372036854775808))
  else if x = "bits.UintSize" then some (.lit 64)
  -- the first cell of all: what `noRoom` gave when the program started
  else if x = "noRoom" then some (.p 0)
  else if x = "utf8.RuneSelf" then some (.lit 128) else if x = "utf8.UTFMax" then some (.lit 4) else none
/-- `append(v, …)`, of cells and of characters. -/
def append (M : Mod) (H : Heap) (v : V) (us : List V) : Option (V × Heap) := match v with
  | .nil | .sl .. =>
    let (a, n, cap) := match v with | .sl a n cap => (a, n, cap) | _ => (0, 0, 0)
    if n + us.length ≤ cap then (if a + cap ≤ H.length then some (.sl a (n + us.length) cap, H.take (a + n) ++ us ++ H.drop (a + n + us.length)) else none)
    else let more := M.more H.length; some (.sl H.length (n + us.length) (n + us.length + more), H ++ (H.drop a).take n ++ us ++ List.replicate more (.any .unset))
  | _ => none
def cellsOf (H : Heap) (a n : Nat) : Option (List V) := if a + n ≤ H.length then some ((H.drop a).take n) else none
/-- The functions of Go's own that write, or read what is in memory. -/
def memory (M : Mod) (H : Heap) (f : String) (vs : List V) : Option (List V × Heap) :=
  let one (r : V × Heap) : List V × Heap := ([r.1], r.2)
  if f = "append" then match vs with
    | [.bs a 0 n cap, .s cs] => if n + size cs ≤ cap then (write H a n cs).map fun H => ([.bs a 0 (n + size cs) cap], H) else none
    | v :: us => (append M H v us).map one
    | _ => none
  -- `append(xs, ys...)`
  else if f = "append..." then match vs with
    | [.bs a 0 n cap, .s cs] => if n + size cs ≤ cap then (write H a n cs).map fun H => ([.bs a 0 (n + size cs) cap], H) else none
    | [v, .sl b m _] => (cellsOf H b m).bind fun us => (append M H v us).map one
    | _ => none
  else if f = "copy" then match vs with
    | [.sl a n _, .sl b m _] => if m ≤ n ∧ a + n ≤ H.length then (cellsOf H b m).map fun us => ([int m], H.take a ++ us ++ H.drop (a + m)) else none
    | [.bs a k n _, .s cs] => if size cs ≤ n then (write H a k cs).map fun H => ([int (size cs)], H) else none
    | _ => none
  else if f = "utf8.EncodeRune" then match vs with
    | [.bs a k n _, c] => (chr? c).bind fun c => if c.utf8Size ≤ n then (write H a k [c]).map fun H => ([int c.utf8Size], H) else none
    | _ => none
  else if f = "min" then match vs with | [.i t a, .lit b] => some ([.i t (min a b)], H) | _ => none
  else if f = "unsafe.Pointer" then match vs with | [v] => (convert f v).map fun v => ([v], H) | _ => none
  else if f = "cell" then match vs with | [v] => some ([.at_ H.length], H ++ [v]) | _ => none
  else if f = "unsafe.Slice" then match vs with | [.bs a 0 _ cap, n] => (nat? n).bind fun n => if n ≤ cap then some ([.bs a 0 n n], H) else none | _ => none
  else if f = "make []T" ∨ f = "make []byte" then match vs with
    | [n, m] => (nat? n).bind fun n => (nat? m).bind fun m => if n ≤ m then (if f = "make []T" then some ([.sl H.length n m], H ++ List.replicate m (.any .unset)) else some ([.bs H.length 0 n m], H ++ [.room []])) else none
    | _ => none
  else if f = "string" then match vs with | [.sl a n _] => (cellsOf H a n).bind fun us => (us.mapM chr?).map fun cs => ([.s cs], H) | _ => none
  else none
/-- What a variable holds. -/
def held : V → V | .lit n => .i "int" n | v => v

/-- `v` as what has the type `t`: a constant has it from there. -/
def typed (t : String) (v : V) : Option V := match v with
  | .lit n => if numbers.contains t ∧ wrap t n = n then some (.i t n) else none
  | .nil => if slices.contains t then some (.sl 0 0 0) else some v
  | v => some v
def typeds : List String → List V → Option (List V)
  | [], [] => some []
  | t :: ts, v :: vs => (typed t v).bind fun v => (typeds ts vs).map (v :: ·)
  | _, _ => none

inductive Ctl where
  | next (ρ : Env) (H : Heap)
  | ret (vs : List V) (H : Heap)
  | brk (ρ : Env) (H : Heap)
  deriving Repr, Inhabited
def pop (ρ ρ' : Env) : Env := ρ'.drop (ρ'.length - ρ.length)
def Ctl.leave (ρ : Env) : Ctl → Ctl | .next ρ' H => .next (pop ρ ρ') H | .brk ρ' H => .brk (pop ρ ρ') H | c => c
def setVar (x : String) (v : V) : Env → Option Env
  | [] => none
  | (y, w) :: ρ => if y = x then (like w v).map fun v => (y, v) :: ρ else (setVar x v ρ).map ((y, w) :: ·)

def isIdx : X → Bool | .idx .. => true | _ => false

mutual
/-- An expression's values: of a call as many as it returns. -/
def eval : Nat → Mod → Heap → Env → X → Option (List V × Heap)
  | 0, _, _, _, _ => none
  | n + 1, M, H, ρ, e =>
    let out (v : Option V) (H : Heap) : Option (List V × Heap) := v.map (([·], H))
    match e with
    | .id x => match ρ.lookup x with
      -- (a `big.Int` is changed where it is)
      | some (.at_ a) => (match H[a]? with | some (.big ..) => some ([.at_ a], H) | v => out v H)
      | some v => some ([v], H)
      | none => match M.consts.lookup x with | some e => eval n M H [] e | none => out (globals x) H
    | .int k _ => some ([.lit k], H)
    | .chr c => some ([.lit c], H)
    | .str s => some ([.s s.toList], H)
    | .cast t e => (eval1 n M H ρ e).bind fun (v, H) => match v with
      | .s cs => if t = "[]rune" then some ([.sl H.length cs.length cs.length], H ++ cs.map rune) else none
      | v => out (convert t v) H
    | .un o e =>
      if o = "&" then match e with
        | .id x => match ρ.lookup x with | some (.at_ a) => some ([.p a], H) | _ => none
        | .idx c i => (eval1 n M H ρ c).bind fun (c, H) => (eval1 n M H ρ i).bind fun (i, H) => match c, nat? i with | .sl a len _, some i => if i < len then some ([.p (a + i)], H) else none | _, _ => none
        -- (the `ext` of a `room` or a `tied` is the same cell: its fields are among theirs)
        | .mem e f => (eval1 n M H ρ e).bind fun (v, H) => match v with | .p a => some ([if f = "ext" then .p a else .pf a f], H) | _ => none
        | .obj .. => (eval1 n M H ρ e).map fun (v, H) => ([.p H.length], H ++ [v])
        | _ => none
      else (eval1 n M H ρ e).bind fun (v, H) => match v with
        | .b b => if o = "!" then some ([.b !b], H) else none
        | .i t k => if o = "-" then some ([.i t (wrap t (-k))], H) else none
        | .lit k => if o = "-" then some ([.lit (-k)], H) else none
        | v => if o = "*" then out (load H v) H else none
    | .bin o a b => (eval1 n M H ρ a).bind fun (v, H) =>
      if o = "&&" then match v with | .b true => eval n M H ρ b | .b false => some ([v], H) | _ => none
      else if o = "||" then match v with | .b false => eval n M H ρ b | .b true => some ([v], H) | _ => none
      else (eval1 n M H ρ b).bind fun (u, H) => out (binop o v u) H
    | .mem e f => (eval1 n M H ρ e).bind fun (v, H) => out (field H v f) H
    | .idx a i => (eval1 n M H ρ a).bind fun (v, H) => (eval1 n M H ρ i).bind fun (i, H) => match v with
      -- (of a map: whether it is there, too)
      | .p b => match H[b]?, nat? i with | some (.map kvs), some k => some (match kvs.lookup (k : Int) with | some v => [v, .b true] | none => [.nil, .b false], H) | _, _ => none
      | _ => out (index H v i) H
    | .slice a i j => (eval1 n M H ρ a).bind fun (v, H) => (eval1 n M H ρ i).bind fun (i, H) => (nat? i).bind fun i =>
      match j with
      | .id "end" => (length v).bind fun j => out (slice v i j) H
      | j => (eval1 n M H ρ j).bind fun (j, H) => (nat? j).bind fun j => out (slice v i j) H
    | .obj t fs => (evals n M H ρ (fs.map (·.2))).bind fun (vs, H) => (make t ((fs.map (·.1)).zip vs) H).map fun (v, H) => ([v], H)
    -- a place to set: the cell that `e` is the address of
    | .call (.mem (.mem e "used") m) es => (eval1 n M H ρ e).bind fun (v, H) => (evals n M H ρ es).bind fun (vs, H) => match v with
      | .p a => match H[a]? with
        | some (.o t fs) => match vs with
          | [u] => if m = "Store" then (setField "used" u fs).map fun fs => ([], H.set a (.o t fs)) else none
          | [u, w] => if m = "CompareAndSwap" then (match fs.lookup "used", u with
              | some (.i _ x), .i _ y => if x = y ∧ M.alone then (setField "used" w fs).map fun fs => ([.b true], H.set a (.o t fs)) else some ([.b false], H) | _, _ => none) else none
          | _ => none
        | _ => none
      | _ => none
    | .call (.mem e m) es => (eval1 n M H ρ e).bind fun (v, H) => (evals n M H ρ es).bind fun (vs, H) => match v with
      | .o t _ => call n M H (t ++ "." ++ m) (v :: vs)
      | .p a | .at_ a => match H[a]? with | some (.big ..) => bigM H a m vs | some (.o t fs) => call n M H (t ++ "." ++ m) (.o t fs :: vs) | _ => none
      | _ => none
    | .call (.id "append") [a, .dots b] => (eval1 n M H ρ a).bind fun (v, H) => (eval1 n M H ρ b).bind fun (u, H) => memory M H "append..." [v, u]
    | .call (.id f) es => (evals n M H ρ es).bind fun (vs, H) => match ρ.lookup f with
      | some (.fn k) => out (M.host k vs) H
      | some _ => none
      | none =>
        if ["wordsString", "stringWords", "text"].contains f then builtin M H f vs
        else if f = "slice3" then out (slice3 vs) H
        else if (M.fns.find? (·.name == f)).isSome then call n M H f vs else (memory M H f vs).orElse fun _ => builtin M H f vs
    | _ => none
def eval1 : Nat → Mod → Heap → Env → X → Option (V × Heap)
  | 0, _, _, _, _ => none
  | n + 1, M, H, ρ, e => match eval n M H ρ e with | some ([v], H) => some (v, H) | some ([v, .b _], H) => if isIdx e then some (v, H) else none | _ => none
def evals : Nat → Mod → Heap → Env → List X → Option (List V × Heap)
  | 0, _, _, _, _ => none
  | n + 1, M, H, ρ, es => match es with
    | [] => some ([], H)
    | [e] => eval n M H ρ e
    | e :: es => (eval1 n M H ρ e).bind fun (v, H) => (evals n M H ρ es).map fun (vs, H) => (v :: vs, H)
/-- `l = v` -/
def assign : Nat → Mod → Heap → Env → X → V → Option (Env × Heap)
  | 0, _, _, _, _, _ => none
  | n + 1, M, H, ρ, l, v => match l with
    | .id x => if x = "_" then some (ρ, H) else (setVar x v ρ).map (·, H)
    | .mem (.id x) f => match ρ.lookup x with
      | some (.o t fs) => (setField f v fs).bind fun fs => (setVar x (.o t fs) ρ).map (·, H)
      | some (.p a) => match H[a]? with | some (.o t fs) => (setField f v fs).map fun fs => (ρ, H.set a (.o t fs)) | _ => none
      | _ => none
    | .mem (.idx c i) f => (eval1 n M H ρ c).bind fun (c, H) => (eval1 n M H ρ i).bind fun (i, H) => match c, nat? i with
      | .sl a len _, some i => if i < len then (match H[a + i]? with | some (.o t fs) => (setField f v fs).map fun fs => (ρ, H.set (a + i) (.o t fs)) | _ => none) else none
      | _, _ => none
    | .idx c i => (eval1 n M H ρ c).bind fun (c, H) => (eval1 n M H ρ i).bind fun (i, H) => match c, nat? i with
      | .sl a len _, some i => if i < len ∧ a + i < H.length then some (ρ, H.set (a + i) v) else none
      | .p a, some k => match H[a]? with | some (.map kvs) => some (ρ, H.set a (.map ((k, v) :: kvs))) | _ => none
      | _, _ => none
    | .un "*" e => (eval1 n M H ρ e).bind fun (p, H) => match p with | .p a => if a < H.length then some (ρ, H.set a v) else none | _ => none
    | _ => none
def assigns : Nat → Mod → Heap → Env → List X → List V → Option (Env × Heap)
  | 0, _, _, _, _, _ => none
  | n + 1, M, H, ρ, ls, vs => match ls, vs with
    | [], [] => some (ρ, H)
    | l :: ls, v :: vs => (assign n M H ρ l v).bind fun (ρ, H) => assigns n M H ρ ls vs
    | _, _ => none
def stmts : Nat → Mod → Heap → Env → List G → Option Ctl
  | 0, _, _, _, _ => none
  | n + 1, M, H, ρ, gs => match gs with
    | [] => some (.next ρ H)
    | g :: gs => match stmt n M H ρ g with | some (.next ρ H) => stmts n M H ρ gs | c => c
def stmt : Nat → Mod → Heap → Env → G → Option Ctl
  | 0, _, _, _, _ => none
  | n + 1, M, H, ρ, g => match g with
    | .decl xs es => (evals n M H ρ es).bind fun (vs, H) => if xs.length = vs.length then some (.next (((xs.zip vs).filter (·.1 ≠ "_")).map (fun (x, v) => (x, held v)) ++ ρ) H) else none
    | .set ls es => (evals n M H ρ es).bind fun (vs, H) => (assigns n M H ρ ls vs).map fun (ρ, H) => .next ρ H
    | .ret es => (evals n M H ρ es).map fun (vs, H) => .ret vs H
    | .run e => (eval n M H ρ e).map fun (_, H) => .next ρ H
    | .ifS i q a b => (match stmts n M H ρ i with
      | some (.next ρ' H) => (eval1 n M H ρ' q).bind fun (v, H) => match v with | .b true => stmts n M H ρ' a | .b false => stmts n M H ρ' b | _ => none
      | c => c).map (Ctl.leave ρ)
    | .forS i q p b => (match stmts n M H ρ i with | some (.next ρ' H) => loop n M H ρ' q p b | c => c).map (Ctl.leave ρ)
    | .range i x e b => (eval1 n M H ρ e).bind fun (v, H) => match v with | .sl a len _ => (each n M H ρ i x a len 0 b) | _ => none
    | .brk => some (.brk ρ H)
def loop : Nat → Mod → Heap → Env → X → List G → List G → Option Ctl
  | 0, _, _, _, _, _, _ => none
  | n + 1, M, H, ρ, q, p, b => (eval1 n M H ρ q).bind fun (v, H) => match v with
    | .b false => some (.next ρ H)
    | .b true => match (stmts n M H ρ b).map (Ctl.leave ρ) with
      | some (.next ρ H) => (match stmts n M H ρ p with | some (.next ρ H) => loop n M H ρ q p b | _ => none)
      | some (.brk ρ H) => some (.next ρ H)
      | c => c
    | _ => none
def each : Nat → Mod → Heap → Env → String → String → Nat → Nat → Nat → List G → Option Ctl
  | 0, _, _, _, _, _, _, _, _, _ => none
  | n + 1, M, H, ρ, i, x, a, len, k, b => if k < len then H[a + k]?.bind fun v =>
      match (stmts n M H ((x, v) :: (i, int k) :: ρ) b).map (Ctl.leave ρ) with | some (.next ρ H) => each n M H ρ i x a len (k + 1) b | some (.brk ρ H) => some (.next ρ H) | c => c
    else some (.next ρ H)
def call : Nat → Mod → Heap → String → List V → Option (List V × Heap)
  | 0, _, _, _, _ => none
  | n + 1, M, H, f, vs => (M.fns.find? (·.name == f)).bind fun g => (typeds (g.params.map (·.2)) vs).bind fun vs =>
    match stmts n M H ((g.params.map (·.1)).zip vs) g.body with
    | some (.ret vs H) => (typeds g.rets vs).map (·, H)
    | some (.next _ H) => if g.rets.isEmpty then some ([], H) else none
    | _ => none
end

/-! ## The functions of the runtime -/

deriving instance ToExpr for G
deriving instance ToExpr for Func
def rtText : List String := [include_str "rt/num.go", include_str "rt/rt.go", include_str "rt/chars.go"]
def readRt : List Func × List String := let rs := rtText.map functions; (rs.flatMap (·.1), rs.flatMap (·.2))
elab "go_rt_functions" : term => return toExpr readRt.1
elab "go_rt_constants" : term => return toExpr (rtText.flatMap constants)
/-- `go_rt_function "f"`: the function `f` of rt/*.go, written out. -/
elab "go_rt_function " n:str : term => do
  let some f := readRt.1.find? (·.name == n.getString) | throwError "rt/*.go have no function {n.getString} that can be read: {readRt.2}"
  return toExpr f
def rt : List Func := go_rt_functions
def rtConsts : List (String × X) := go_rt_constants
/-- The runtime, with what is any answer. -/
def rtMod (h : Nat → List V → Option V) (more : Nat → Nat) (alone : Bool) : Mod := ⟨rt, rtConsts, h, more, alone⟩
end Leanto.Backend.Go.Rt
