import Leanto.Backend.Check.Quote
import Leanto.Backend.Check.Read
import Leanto.Verification.Digits
import Leanto.Backend.Go.GoModel
import Leanto.Backend.Go.GoRtTree
/-!
# What rt/*.go do

`rt` is the functions of the runtime that gen writes beside generated code, as `ofItems` makes them of its trees (GoRtTree.lean) when this file is
built: without types' arguments, and with a qualified name as one. The theorems are about `rt`. `eval` and `run` say what they do. Trusted: that Go
does this. What has no meaning here (`none`) is a panic, or code that the runtime doesn't have.

* Memory is a list of cells, each made by `new`, `&T{…}`, `make` or a `var` whose address is taken; nothing is ever freed. The elements of
  a slice are cells one after another, so `&c[i]` is a cell's address.
* A string is the characters that its bytes are the UTF-8 of, and an index into it is one of bytes, where a character starts. Or it is the
  memory of a big number's words (`wordsString`), of which only the number is asked.
* A `[]byte` is where characters were written into it. To write over bytes that were written has no meaning here: who proves that a
  function returns has proved that it doesn't.
* What math/big, math/bits, strconv and unicode/utf8 do is said by `bigM`, `builtin`. How much memory the words of a number have (`cap`)
  is any answer (`Mod.more`).
-/
namespace Leanto.Backend.Go.Rt
open Lean
open Check.Read (X)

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

/-! ## From the trees -/

/-- The types that a conversion is to. -/
def numbers : List String := ["uint64", "int64", "int", "rune", "byte"]
def one : X := .int 1
def yes : X := .id "true"

/-- A type, by the text that it has here: without its arguments. -/
partial def tyText : Ast.Ty → String
  | .app p _ => ".".intercalate p | .ptr t => "*" ++ tyText t | .slice t | .dots t => "[]" ++ tyText t | .array n t => s!"[{n}]" ++ tyText t | .func .. => "func"
/-- `none`: what the model has no word for. -/
partial def ofE : Ast.E → Option X
  | .name p _ => some (.id (".".intercalate p)) | .int n => some (.int n) | .chr n => some (.chr n) | .str s => some (.str s)
  | .un o e => return .un o (← ofE e) | .bin o a b => return .bin o (← ofE a) (← ofE b)
  | .call (.id f) (.type t :: es) false => return .call (.id s!"{f} {tyText t}") (← es.mapM ofE)
  | .call f es dots => do
    let es ← es.mapM ofE
    return .call (← ofE f) (match dots, es.getLast? with | true, some e => es.dropLast ++ [.dots e] | _, _ => es)
  | .conv t e => do
    let e ← ofE e; let t' := tyText t
    return if (t matches .app ..) && !numbers.contains t' then .call (.id t') [e] else .cast t' e
  | .mem e f => return .mem (← ofE e) f | .idx e i => return .idx (← ofE e) (← ofE i)
  | .slice e i j none => return .slice (← ofE e) ((← i.mapM ofE).getD (.int 0)) ((← j.mapM ofE).getD (.id "end"))
  | .slice e i (some j) (some k) => return .call (.id "slice3") [← ofE e, (← i.mapM ofE).getD (.int 0), ← ofE j, ← ofE k]
  | .lit t fs => return .obj (tyText t) (← fs.mapM fun (f, e) => return (f, ← ofE e))
  | .slice .. | .type _ | .is .. => none
partial def ofS : Ast.S → Option (List G)
  | .decl xs es => return [.decl xs (← es.mapM ofE)] | .var xs t none => some (xs.map fun x => .decl [x] [.call (.id s!"var {tyText t}") []])
  | .set ls es => return [.set (← ls.mapM ofE) (← es.mapM ofE)]
  | .setOp o l e => do let l ← ofE l; return [.set [l] [.bin o l (← ofE e)]] | .inc o l => do let l ← ofE l; return [.set [l] [.bin o l one]]
  | .ret es => return [.ret (← es.mapM ofE)] | .run e => return [.run (← ofE e)] | .brk => some [.brk]
  | .ifS init q a b => return [.ifS (← opt init) (← ofE q) (← all a) (← all b)]
  | .forS init q post b => return [.forS (← opt init) ((← q.mapM ofE).getD yes) (← opt post) (← all b)]
  | .range i x e b => return [.range i (if x.isEmpty then "_" else x) (← ofE e) (← all b)]
  -- (a case ends without going on to the next)
  | .switch none cs d => do
    let cs ← cs.mapM fun | ([q], b) => return (← ofE q, ← all b) | _ => none
    return cs.foldr (fun (q, b) r => [.ifS [] q b r]) (← all (d.getD []))
  | .var _ _ (some _) | .cont | .block _ | .switch .. | .typeSwitch .. => none
where
  all (b : List Ast.S) : Option (List G) := return (← b.mapM ofS).flatten
  opt (s : Option Ast.S) : Option (List G) := match s with | some s => ofS s | none => some []
def ofFn (f : Ast.Fn) : Option Func := do
  let recv := f.recv.toList.map fun (x, t) => (x, tyText t)
  return ⟨String.join (recv.map fun (_, t) => (t.dropWhile (· == '*')).toString ++ ".") ++ f.name, recv ++ f.params.map (fun (x, t) => (x, tyText t)), f.rets.map tyText, ← ofS.all f.body⟩
/-- Functions, constants, and the names of those that the model has no word for. -/
def ofItems (items : List Ast.Item) : List Func × List (String × X) × List String :=
  items.foldr (fun i (fs, cs, no) => match i with
    | .fn f => match ofFn f with | some f => (f :: fs, cs, no) | none => (fs, cs, f.name :: no)
    | .const _ x e => match ofE e with | some e => (fs, (x, e) :: cs, no) | none => (fs, cs, x :: no)
    | _ => (fs, cs, no)) ([], [], [])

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
  /-- a slice: the cells from `a` on -/
  | sl (a len cap : Nat)
  /-- a `[]byte`: of what is in the cell `a`, the bytes from `from_` on -/
  | bs (a from_ len cap : Nat)
  | fn (k : Nat)
  /-- a value of a type that the function knows nothing of -/
  | any (v : Model.Val)
  /-- a variable that is the cell `a` -/
  | at_ (a : Nat)
  /-- in a cell: a `big.Int`, and whether its words are also those of a string, so that nothing may write to them; bytes, by where characters start -/
  | big (z : Int) (view : Bool)
  | room (cs : List (Nat × Char))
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
  if t = "Nat" then some (.o t [("small", .i "uint64" 0), ("big", .s [])], H) else if t = "Int" then some (.o t [("small", .i "int64" 0), ("big", .s [])], H)
  else if t = "Chars" then some (.o t [("s", .s []), ("next", .nil)], H) else if t = "List" then some (.o t [("Head", .any .unset), ("Tail", .nil)], H)
  else if t = "Pair" then some (.o t [("A", .any .unset), ("B", .any .unset)], H)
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
  (zero t H).bind fun (z, H) => match z with
    | .o _ zs => (if fs.all (·.1 = "") ∧ fs ≠ [] then (if fs.length = zs.length then some ((zs.map (·.1)).zip (fs.map (·.2))) else none) else fs.foldlM (fun zs (f, v) => setField f v zs) zs).map fun zs => (.o t zs, H)
    | _ => none
def same : V → V → Option Bool
  | .i _ a, .i _ b | .lit a, .lit b => some (decide (a = b)) | .b a, .b b => some (a == b) | .s a, .s b => some (decide (a = b))
  | .w n, .w m => some (decide (n = m)) | .w _, .s [] | .s [], .w _ => some false
  | .nil, .nil => some true | .p _, .nil | .nil, .p _ => some false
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
    | _ => none
  | _ => none
/-- How many words of 64 bits the number `n`, not 0, takes. -/
def words (n : Nat) : Nat := n.log2 / 64 + 1
/-- `new(T)` -/
def news : List (String × String) := [("new big.Int", "big.Int"), ("new Chars", "Chars"), ("new T", "T")]
/-- A function of Go's own. -/
def builtin (M : Mod) (H : Heap) (f : String) (vs : List V) : Option (List V × Heap) :=
  let out (v : V) : Option (List V × Heap) := some ([v], H)
  match vs with
  | [] => if f = "var big.Int" then some ([.at_ H.length], H ++ [.big 0 false]) else (news.lookup f).bind fun t => (zero t H).map fun (z, H) => ([.p H.length], H ++ [z])
  | [.s cs] =>
    if f = "len" then out (int (size cs)) else if f = "utf8.ValidString" then out (.b true)
    else if f = "utf8.DecodeRuneInString" then cs.head?.map fun c => ([rune c, int c.utf8Size], H) else none
  | [.w n] => if f = "stringWords" then out (.ws n) else none
  | [.ws n] => if f = "wordsString" then (if 0 < n then out (.w n) else none) else if f = "len" then out (int (words n)) else if f = "cap" then out (int (words n + M.more H.length)) else if f = "slices.Clone" then out (.ws n) else none
  | [.sl _ n _] => if f = "len" then out (int n) else none
  | [.bs _ 0 n _] => if f = "len" then out (int n) else none
  | [.i t n] =>
    if f = "big.NewInt" ∧ t = "int64" then some ([.p H.length], H ++ [.big n false]) else if f = "strconv.Itoa" then out (.s (toString n).toList)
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
  | .i _ n => some (.i t (wrap t n)) | .lit n => if wrap t n = n then some (.i t n) else none | _ => none
def globals (x : String) : Option V :=
  if x = "true" then some (.b true) else if x = "false" then some (.b false) else if x = "nil" then some .nil
  else if x = "math.MaxInt" ∨ x = "math.MaxInt64" then some (.lit (9223372036854775808 - 1)) else if x = "math.MinInt64" then some (.lit (-9223372036854775808))
  else if x = "bits.UintSize" then some (.lit 64)
  else if x = "utf8.RuneSelf" then some (.lit 128) else none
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
  else if f = "make []T" ∨ f = "make []byte" then match vs with
    | [n, m] => (nat? n).bind fun n => (nat? m).bind fun m => if n ≤ m then (if f = "make []T" then some ([.sl H.length n m], H ++ List.replicate m (.any .unset)) else some ([.bs H.length 0 n m], H ++ [.room []])) else none
    | _ => none
  else if f = "string" then match vs with
    | [.i t n] => (chr? (.i t n)).map fun c => ([.s [c]], H)
    | [.bs a 0 n _] => (match H[a]? with | some (.room ds) => (chars ds 0 n).map fun cs => ([.s cs], H) | _ => none)
    | [.sl a n _] => (cellsOf H a n).bind fun us => (us.mapM chr?).map fun cs => ([.s cs], H)
    | _ => none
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
    | .idx a i => (eval1 n M H ρ a).bind fun (v, H) => (eval1 n M H ρ i).bind fun (i, H) => out (index H v i) H
    | .slice a i j => (eval1 n M H ρ a).bind fun (v, H) => (eval1 n M H ρ i).bind fun (i, H) => (nat? i).bind fun i =>
      match j with
      | .id "end" => (length v).bind fun j => out (slice v i j) H
      | j => (eval1 n M H ρ j).bind fun (j, H) => (nat? j).bind fun j => out (slice v i j) H
    | .obj t fs => (evals n M H ρ (fs.map (·.2))).bind fun (vs, H) => (make t ((fs.map (·.1)).zip vs) H).map fun (v, H) => ([v], H)
    | .call (.mem e m) es => (eval1 n M H ρ e).bind fun (v, H) => (evals n M H ρ es).bind fun (vs, H) => match v with
      | .o t _ => call n M H (t ++ "." ++ m) (v :: vs)
      | .p a | .at_ a => match H[a]? with | some (.big ..) => bigM H a m vs | some (.o t fs) => call n M H (t ++ "." ++ m) (.o t fs :: vs) | _ => none
      | _ => none
    | .call (.id "append") [a, .dots b] => (eval1 n M H ρ a).bind fun (v, H) => (eval1 n M H ρ b).bind fun (u, H) => memory M H "append..." [v, u]
    | .call (.id f) es => (evals n M H ρ es).bind fun (vs, H) => match ρ.lookup f with
      | some (.fn k) => out (M.host k vs) H
      | some _ => none
      | none =>
        if ["wordsString", "stringWords"].contains f then builtin M H f vs
        else if f = "slice3" then out (slice3 vs) H
        else if (M.fns.find? (·.name == f)).isSome then call n M H f vs else (memory M H f vs).orElse fun _ => builtin M H f vs
    | _ => none
def eval1 : Nat → Mod → Heap → Env → X → Option (V × Heap)
  | 0, _, _, _, _ => none
  | n + 1, M, H, ρ, e => match eval n M H ρ e with | some ([v], H) => some (v, H) | _ => none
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
def ofRt : List Func × List (String × X) × List String := ofItems (numItems ++ rtItems ++ charsItems)
elab "go_rt_functions" : term => return toExpr ofRt.1
elab "go_rt_constants" : term => return toExpr ofRt.2.1
/-- `go_rt_function "f"`: the function `f` of rt/*.go, written out. -/
elab "go_rt_function " n:str : term => do
  let some f := ofRt.1.find? (·.name == n.getString) | throwError "rt/*.go have no function {n.getString} that the model has words for: {ofRt.2.2}"
  return toExpr f
def rt : List Func := go_rt_functions
def rtConsts : List (String × X) := go_rt_constants
/-- The runtime, with what is any answer. -/
def rtMod (h : Nat → List V → Option V) (more : Nat → Nat) : Mod := ⟨rt, rtConsts, h, more⟩
end Leanto.Backend.Go.Rt
