import Lean
import Leanto.Article
import Leanto.IR
import Leanto.Backend.Common
import Leanto.Backend.RustCheck

/-!
# Rust backend

Prints Core IR as a Cargo crate over native values (docs/design.md §3.3):
structures are `pub struct`s, enum-like inductives `pub enum`s (`Copy`),
other inductives enums with struct variants, `Nat`/`Int` are `rt::Nat`/
`rt::Int`, `List`/`Array` are `rt::List` (an `Arc`'d deque, copy-on-write),
`Option` is `Option`, `Except ε α` is `Result<α, ε>`, `Prod` a tuple,
`UIntN` `uN` with wrapping arithmetic, function values `Arc<dyn Fn + Send + Sync>`.
One `.rs` file per Lean module under `src/`, `src/lib.rs` declaring the
module tree, `src/rt.rs` (the runtime) and `Cargo.toml`.

**Ownership: everything by value.** Every function and closure takes its
arguments by value and returns an owned value, which is Lean's own calling
convention. A variable (or a field path `x.f.g`) is moved at its last use and
cloned at earlier ones; `liveBlock` decides which, per statement, from a
liveness analysis. Values are cheap to clone (`Nat` is a word or an `Arc`,
`List` an `Arc`), and a list that reaches an update (`push`, `cons`, `set`)
by moves alone is updated in place, the way Lean reuses unshared arrays.
Comparisons and lookups borrow instead (`a < b`, `xs.len()`, `m.get_d(&k, d)`).
-/

namespace Leanto.Backend.Rust


open Lean (Name)
open Leanto.IR

-- (compiled in here, which lake does not track: a change to the runtime file
-- needs a change to this file to rebuild the backend, as in Java.lean)
def runtimeSource : String := include_str "../../runtime/rs/rt.rs"

/-- The runtime without its API JSON helpers (the text before the marker
`// @api-json:`, runtime/rs/rt.rs): what every crate gets without `--json api`,
so the canonical output is unchanged. -/
def runtimeCanonical : String := (runtimeSource.splitOn "// @api-json:").headD runtimeSource

/-- The oldest Rust that builds a generated crate (`rust-version`): rt.rs
uses let-chains, stable since 1.88. -/
def rustVersion : String := "1.88"

/-! ## Names -/

def keywords : List String := [
  "as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for",
  "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return",
  "self", "Self", "static", "struct", "super", "trait", "true", "type", "unsafe", "use", "where",
  "while", "async", "await", "dyn", "abstract", "become", "box", "do", "final", "macro",
  "override", "priv", "typeof", "unsized", "virtual", "yield", "try", "gen", "union", "rt", "_"]

/-- Names generated code uses unqualified: a user type must not take them. -/
def reservedTypes : List String := [
  "Nat", "Int", "List", "Map", "Rec", "Arc", "Box", "Option", "Result", "String", "Vec", "Some", "None",
  "Ok", "Err", "Self", "Fn", "Clone", "Copy", "Default"]

def escape (s : String) : String := if keywords.contains s then s ++ "_" else s

/-- Runs of `_` as one (`findIdx?.go` is `find_idx_go`, not `find_idx__go`,
which rustc's `non_snake_case` rejects); a trailing `_` stays. -/
def squeeze (s : String) : String :=
  String.ofList (s.toList.foldl (fun acc c => if c == '_' && acc.head? == some '_' then acc else c :: acc) []).reverse

/-- A snake_case identifier: locals, fields, functions, modules. -/
def snakeId (s : String) : String := escape (squeeze (Common.snake (Common.sanitize s)))

/-- An UpperCamelCase identifier: types and variants. -/
def camel (s : String) : String :=
  let parts := ((Common.sanitize s).splitOn "_").filter (!·.isEmpty)
  let s := String.join (parts.map String.capitalize)
  let s := if s.isEmpty then "T" else if s.front.isDigit then "T" ++ s else s
  if reservedTypes.contains s then s ++ "_" else s

/-- A type parameter: `α` is `A`, or `A_` (`A__`, …) when a type of the
crate is named `A` (`tys`), which the parameter would shadow. -/
def typeVar (n : String) (tys : Std.HashSet String := {}) : String := Id.run do
  let mut c := camel n
  while tys.contains c do c := c ++ "_"
  return c

def modPath (m : Name) : List String := m.components.map (snakeId ·.toString)

def modFile (m : Name) : String := "src/" ++ "/".intercalate (modPath m) ++ ".rs"

def modRust (m : Name) : String := "crate::" ++ "::".intercalate (modPath m)

def padOf (ind : Nat) : String := String.join (List.replicate ind "    ")

def sortStrs (xs : List String) : List String := (xs.toArray.qsort (· < ·)).toList

/-- A Rust string literal. -/
def strLit (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := out ++ match c with
      | '"' => "\\\""
      | '\\' => "\\\\"
      | '\n' => "\\n"
      | '\t' => "\\t"
      | '\r' => "\\r"
      | c => if c.toNat < 32 || c.toNat == 127 then
          s!"\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}" else c.toString
  return out ++ "\""

/-- A `char` literal: printable ASCII as itself, anything else `'\u{…}'`. -/
def charLit (c : Char) : String :=
  match c with
  | '\'' => "'\\''"
  | '\\' => "'\\\\'"
  | '\n' => "'\\n'"
  | '\t' => "'\\t'"
  | c => if c.toNat ≥ 32 && c.toNat < 127 then s!"'{c}'"
    else s!"'\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}'"

/-! ## Normalisation

Shapes that print better in another form, rewritten before the ownership
analysis (so a duplicated argument does not count as two uses). -/

/-- `start`/`stop` arguments that cover the whole array `xs`. -/
def fullRange (xs a b : Expr) : Bool :=
  match a, b with
  | .lit (.nat 0), .prim .array_size [ys] => (Expr.toJson xs).compress == (Expr.toJson ys).compress
  | _, _ => false

mutual
partial def normE : Expr → Expr
  | .prim op as =>
    let as := as.map normE
    match op, as with
    | .array_foldl, [f, init, xs, a, b] =>
      if fullRange xs a b then .prim .list_foldl [f, init, xs] else .prim op as
    | .array_any, [xs, f, a, b] => if fullRange xs a b then .prim .list_any [xs, f] else .prim op as
    | .array_all, [xs, f, a, b] => if fullRange xs a b then .prim .list_all [xs, f] else .prim op as
    | .array_filter, [f, xs, a, b] =>
      if fullRange xs a b then .prim .list_filter [f, xs] else .prim op as
    | .array_extract, [xs, a, b] => if fullRange xs a b then xs else .prim op as
    | .list_get_bang, [inst, xs, i] => .prim .array_get_d [xs, i, .field inst "default"]
    | .list_elem, [x, xs] => .prim .list_contains [xs, x]
    | _, _ => .prim op as
  | .call f as => .call f (as.map normE)
  | .apply f as => .apply (normE f) (as.map normE)
  | .field e f => .field (normE e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, normE e))
  | .lambda ps r b => .lambda ps r (normB b)
  | e => e

/-- `let v := stack_top s; s := stack_pop s` (a frame popped: Unrecurse,
Machine) as one `stack_take`, which moves the value out: `stack_top` clones
it, a deep copy for a tree. -/
partial def takeTops : List Stmt → List Stmt
  | .let_ v t (.prim .stack_top [.var s]) :: .assign [(s', .prim .stack_pop [.var s''])] :: rest =>
    if s == s' && s == s'' then .let_ v t (.prim .stack_take [.var s]) :: takeTops rest
    else .let_ v t (.prim .stack_top [.var s]) :: takeTops (.assign [(s', .prim .stack_pop [.var s''])] :: rest)
  | .var_ v t (.prim .stack_top [.var s]) :: .assign [(s', .prim .stack_pop [.var s''])] :: rest =>
    if s == s' && s == s'' then .var_ v t (.prim .stack_take [.var s]) :: takeTops rest
    else .var_ v t (.prim .stack_top [.var s]) :: takeTops (.assign [(s', .prim .stack_pop [.var s''])] :: rest)
  | st :: rest => st :: takeTops rest
  | [] => []

/-- `normE` on every expression, and `if c { return true } else { return false }`
as `return c` (clippy's `needless_bool`; `Decidable` lowers to such `if`s). -/
partial def normB (b : List Stmt) : List Stmt :=
  (takeTops b).map fun (st : Stmt) => match st with
    | .if_ c t e =>
      match normE c, normB t, normB e with
      | c, [.return_ (.lit (.bool true))], [.return_ (.lit (.bool false))] => .return_ c
      | c, [.return_ (.lit (.bool false))], [.return_ (.lit (.bool true))] => .return_ (.prim .bool_not [c])
      | c, t, e => .if_ c t e
    | .match_ sc t arms d =>
      let arms := arms.map fun (a : Arm) => match a with | .mk k bs b => Arm.mk k bs (normB b)
      let d := d.map normB
      let body (c : String) : Option (List Stmt) := match arms.find? (fun (a : Arm) => match a with | .mk k _ _ => k == c) with
        | some (Arm.mk _ _ b) => some b | none => d
      -- `match xs with | [] => true | _ => false`
      match t, body "nil", body "cons" with
      | .list _, some [.return_ (.lit (.bool true))], some [.return_ (.lit (.bool false))] =>
        .return_ (.prim .list_is_empty [normE sc])
      | .list _, some [.return_ (.lit (.bool false))], some [.return_ (.lit (.bool true))] =>
        .return_ (.prim .bool_not [.prim .list_is_empty [normE sc]])
      | _, _, _ => .match_ (normE sc) t arms d
    | .loop b => .loop (normB b)
    | st => mapStmt normE st
end

/-! ## Ownership analysis

For each statement, the variables live after it. A read of a path `x.f` (a
variable, then fields and tuple components) can move the value when `x` is
dead after the statement, no other read in the statement overlaps the path
(`x`, `x.f`, `x.f.g`; disjoint fields `x.f`, `x.g` may both move), and no
closure in the statement captures `x`. Other reads are wrapped in
`&keep`, which prints as a clone (or a borrow where one suffices). A closure
literal is wrapped as `&lam [captures to clone first, λ]`: it captures by
move, so a captured variable still needed outside is cloned into it. Inside
a closure, its captured variables are never moved (it may run many times). -/

abbrev VSet := Std.HashSet String

def setUnion (a b : VSet) : VSet := b.fold (·.insert ·) a

partial def pathOf? : Expr → Option (String × List String)
  | .var x => some (x, [])
  | .field e f => (pathOf? e).map fun (x, p) => (x, p ++ [f])
  | .prim .prod_fst [e] => (pathOf? e).map fun (x, p) => (x, p ++ ["0"])
  | .prim .prod_snd [e] => (pathOf? e).map fun (x, p) => (x, p ++ ["1"])
  | _ => none

def unkeep : Expr → Expr
  | .prim .«&keep» [e] => e
  | e => e

mutual
/-- Every variable referenced, including inside closures. -/
partial def refsE (acc : VSet) : Expr → VSet
  | .var n => acc.insert n
  | .lit _ => acc
  | .call _ as | .prim _ as => as.foldl refsE acc
  | .apply f as => as.foldl refsE (refsE acc f)
  | .field e _ => refsE acc e
  | .construct _ _ as => as.foldl (fun a (_, e) => refsE a e) acc
  | .lambda _ _ b => refsB acc b

partial def refsB (acc : VSet) (b : List Stmt) : VSet :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ _ _ e | .var_ _ _ e | .return_ e => refsE acc e
    | .assign ts => ts.foldl (fun a (n, e) => refsE (a.insert n) e) acc
    | .match_ s _ arms d =>
      let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => refsB a b) (refsE acc s)
      match d with | some b => refsB acc b | none => acc
    | .if_ c t e => refsB (refsB (refsE acc c) t) e
    | .loop b => refsB acc b
    | _ => acc
end

mutual
/-- Every name bound, including closure parameters and match bindings. -/
partial def bindsE (acc : VSet) : Expr → VSet
  | .lambda ps _ b => bindsB (ps.foldl (·.insert ·.1) acc) b
  | .call _ as | .prim _ as => as.foldl bindsE acc
  | .apply f as => as.foldl bindsE (bindsE acc f)
  | .field e _ => bindsE acc e
  | .construct _ _ as => as.foldl (fun a (_, e) => bindsE a e) acc
  | _ => acc

partial def bindsB (acc : VSet) (b : List Stmt) : VSet :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ n _ e | .var_ n _ e => bindsE (acc.insert n) e
    | .declare n _ => acc.insert n
    | .assign ts => ts.foldl (fun a (_, e) => bindsE a e) acc
    | .return_ e => bindsE acc e
    | .match_ s _ arms d =>
      let acc := arms.foldl (fun a arm => match arm with
        | .mk _ bs b => bindsB (bs.foldl (·.insert ·.2) a) b) (bindsE acc s)
      match d with | some b => bindsB acc b | none => acc
    | .if_ c t e => bindsB (bindsB (bindsE acc c) t) e
    | .loop b => bindsB acc b
    | _ => acc
end

def freeVars (ps : List (String × Ty)) (b : List Stmt) : VSet :=
  let bound := bindsB (ps.foldl (·.insert ·.1) {}) b
  (refsB {} b).fold (init := {}) fun acc v => if bound.contains v then acc else acc.insert v

structure Occ where
  x : String
  p : List String
  /-- Captured by a closure. -/
  lam : Bool
  /-- Reached through value positions only (call arguments, tuples, `Some`,
  …): a clone there is finished before anything to its right runs. -/
  vctx : Bool := false
  /-- Inside a struct literal (whose `..base` is evaluated last). -/
  inCons : Bool := false
  /-- Under a primitive in value position whose result borrows nothing
  (a comparison, a size, …): the borrow is over once that primitive has run,
  so it does not block a later read outside it from moving. -/
  fin : Bool := false
  /-- The such primitives around the read, innermost first (`occs` numbers
  them). A borrow under one lasts until it runs: a read beside it, inside
  the same primitive (`&i.others - leaving_of(i)`: both are arguments of one
  `sub`), cannot move the variable. -/
  finIn : List Nat := []
  deriving Inhabited

structure LCtx where
  /-- Local closures (`let jp := fun …`, only ever called) and the variables
  they capture: calling one reads them. -/
  cl : Std.HashMap String VSet := {}
  /-- Variables that are never moved (captured by the enclosing closure). -/
  pinned : VSet := {}
  /-- Borrowed parameters of every function (`borrowedParams`): an argument
  there is a borrow that lasts through the call. -/
  borrowed : Std.HashMap Name (List Nat) := {}
  /-- Variables a structure literal of the statement may print as its
  `..base` (`baseReads`), which is evaluated after the fields. -/
  bases : VSet := {}
  /-- The lambda being annotated is a predicate the runtime lends each
  element to (`refLamPrims`): its parameters are references, never moved. -/
  refLam : Bool := false

/-- Primitives whose function argument the runtime calls with references
(`xs.any(|x| …)` gets a `&T`): nothing is cloned to test an element. -/
def refLamPrims : List IR.Prim :=
  [.list_any, .list_all, .list_find, .list_filter, .list_partition, .array_any, .array_all,
   .array_filter, .map_filter, .map_all, .map_any, .set_filter, .set_all, .set_any,
   (IR.Prim.tmap .filter), (IR.Prim.tmap .all), (IR.Prim.tmap .any), (IR.Prim.tmap .set_filter), (IR.Prim.tmap .set_all), (IR.Prim.tmap .set_any)]

/-- Primitives whose arguments are all printed as owned values, left to right. -/
def valuePrims : List IR.Prim :=
  [.prod_mk, .option_some, .option_some_boxed, .except_ok, .except_error, .list_cons,
   .array_push, .list_append, .int_of_nat, .stack_push,
   .nat_max, .nat_min, .map_insert, .map_insert_if_new, (IR.Prim.tmap .insert)]

/-- Primitives printed as a method of their first argument taken by value
(`xs.set(&i, x)`): that argument is evaluated first, as an owned value. -/
def recvPrims : List IR.Prim :=
  [.array_set, .array_modify, .array_erase_idx_bang, .array_extract, .list_erase_idx,
   .list_drop, .list_reverse, .map_insert, .map_insert_if_new, .map_erase, .map_alter,
   .map_modify, .map_union, .map_inter, .map_diff, .map_insert_many, .set_insert_many,
   (IR.Prim.tmap .insert), (IR.Prim.tmap .erase), .string_push, .string_append]

/-- Primitives whose result is a fresh value that borrows nothing from their
arguments (`Copy` results, sizes, comparisons). -/
def finPrims : List IR.Prim :=
  [.nat_lt, .nat_le, .nat_eq, .int_lt, .int_le, .int_eq, .string_eq, .string_lt,
   .char_eq, .char_lt, .char_le, .bool_eq, .enum_eq,
   .n53_eq, .n53_lt, .n53_le, .i53_eq, .i53_lt, .i53_le,
   .array_size, .list_length, .string_length, .string_utf8_size, .map_size,
   (IR.Prim.tmap .size), (IR.Prim.tmap .is_empty), (IR.Prim.tmap .contains), (IR.Prim.tmap .all), (IR.Prim.tmap .any), (IR.Prim.tmap .set_all), (IR.Prim.tmap .set_any),
   .list_is_empty, .map_is_empty, .map_contains, .list_contains, .list_elem,
   .string_contains, .option_is_some, .option_is_none,
   -- arithmetic: a fresh number (`acc.length() + i`)
   .nat_add, .nat_sub, .nat_mul, .nat_div, .nat_mod, .nat_pow, .nat_shl, .nat_shr,
   .nat_land, .nat_lor, .nat_xor, .nat_repr,
   .int_add, .int_sub, .int_mul, .int_div, .int_mod, .int_neg, .int_repr]

/-- The reads of `e`, in evaluation order. `fs`: the finished-borrow
primitives (`finPrims`) around `e`, innermost first. -/
partial def occs (k : LCtx) (vc ic : Bool) (acc : Array Occ) (e : Expr) (fs : List Nat := []) : Array Occ :=
  let go (vc ic : Bool) (a : Array Occ) (e : Expr) := occs k vc ic a e fs
  match pathOf? e with
  | some (x, p) =>
    let acc := acc.push { x, p, lam := false, vctx := vc, inCons := ic, finIn := fs }
    match k.cl[x]? with
    | some fv => fv.fold (fun a v => a.push { x := v, p := [], lam := true, inCons := ic, finIn := fs }) acc
    | none => acc
  | none => match e with
    | .lit _ | .var _ => acc
    -- a call takes its arguments by value (but for borrowed parameters),
    -- whatever it is under: they are finished before anything to its right
    -- runs (`a + &f(x)`, `p(x) || q(x)`)
    | .call f as =>
      let bs := k.borrowed.getD f []
      as.zipIdx.foldl (fun a (e, i) => go (!bs.contains i) ic a e) acc
    -- `rt::panic_unless(ok, &msg, value)`: `ok` is a finished `bool`
    | .prim .panic_unless [c, m, d] => go vc ic (go false ic (go vc ic acc c) m) d
    | .prim .panic [m, d] => go vc ic (go false ic acc m) d
    | .prim op as =>
      -- (in any position: its result borrows nothing, `n == xs.length() && …`)
      if finPrims.contains op then
        -- numbered by where its reads start and how deep it is: two with the
        -- same number are nested (different depth) or the first has no reads
        let id := acc.size * 4096 + fs.length
        let start := acc.size
        let acc := as.foldl (fun a e => occs k false ic a e (id :: fs)) acc
        (acc.extract start acc.size).foldl (fun a o => a.push { o with fin := true }) (acc.extract 0 start)
      else if valuePrims.contains op then as.foldl (go vc ic) acc
      else if recvPrims.contains op then match as with
        | a0 :: rest => rest.foldl (go false ic) (go vc ic acc a0)
        | [] => acc
      else as.foldl (go false ic) acc
    | .apply f as => as.foldl (go vc ic) (go false ic acc f)
    | .field e _ => go false ic acc e
    | .construct _ _ as => as.foldl (fun a (_, e) => go vc true a e) acc
    | .lambda ps _ b => (freeVars ps b).fold (fun a v => a.push { x := v, p := [], lam := true, inCons := ic, finIn := fs }) acc

def overlap (p q : List String) : Bool := p.isPrefixOf q || q.isPrefixOf p

/-! Liveness is by path: a live set holds `x` (all of `x` is read later) or
`x.f.g` (only that field is), as keys `pathKey`. A read of `x.f` can then
move it while `x.g` is still to be read (a partial move: Rust allows it, the
generated types have no `Drop`), as long as nothing reads `x` whole later:
not a call argument, not a closure capture, not the `..x` of a structure
literal (`baseReads`). Only a one-field path moves so (`movable`). -/

def pathKey (x : String) (p : List String) : String :=
  if p.isEmpty then x else "\u0001".intercalate (x :: p)

def keyPath (k : String) : String × List String :=
  match k.splitOn "\u0001" with
  | x :: p => (x, p)
  | [] => (k, [])

/-- Is some path of `x` overlapping `p` live? -/
def liveAt (live : VSet) (x : String) (p : List String) : Bool :=
  live.toList.any fun k => let (y, q) := keyPath k; y == x && overlap p q

def liveVar (live : VSet) (x : String) : Bool := liveAt live x []

/-- `live` without `x` (assigned or bound here). -/
def killVar (live : VSet) (x : String) : VSet :=
  live.fold (init := {}) fun acc k => if (keyPath k).1 == x then acc else acc.insert k

/-- Variables a structure literal in `e` may print as `..x` or
`..x.clone()` (`constructP`: at least 2 fields, and half, copied from `x`):
read whole. -/
partial def baseReads (acc : VSet) : Expr → VSet
  | .construct _ _ fs =>
    let acc := fs.foldl (fun a (_, e) => baseReads a e) acc
    let ys := (fs.filterMap fun (_, e) => match unkeep e with
      | .field (.var y) _ => some y
      | _ => none).eraseDups
    ys.foldl (init := acc) fun a y =>
      let k := (fs.filter fun (n, e) => match unkeep e with
        | .field (.var y') f => y' == y && f == n
        | _ => false).length
      if k >= 2 && 2 * k >= fs.length then a.insert y else a
  | .call _ as | .prim _ as => as.foldl baseReads acc
  | .apply f as => as.foldl baseReads (baseReads acc f)
  | .field e _ => baseReads acc e
  | _ => acc

/-- The live keys the reads of a statement add (its expression `e`). -/
def varsOf (os : Array Occ) (e : Expr) : VSet :=
  os.foldl (fun s o => s.insert (pathKey o.x o.p)) (baseReads {} e)

/-- Can read `i` of the statement move its value? -/
def movable (k : LCtx) (os : Array Occ) (live : VSet) (i : Nat) : Bool :=
  let o : Occ := os[i]!
  -- a deeper path may run through a recursive field (an `Arc`, which cannot
  -- be moved out of): moved only when nothing of its variable is live
  (if o.p.length ≤ 1 then !liveAt live o.x o.p else !liveVar live o.x) && !k.pinned.contains o.x &&
  os.all (fun o' => o'.x != o.x || !o'.lam) &&
  os.zipIdx.all fun (o', j) => j == i || o'.x != o.x || !overlap o.p o'.p ||
    -- the last of several reads, after clones that have finished (a
    -- struct literal may print a read of its `..base` variable last, after
    -- a field read; a finished borrow never is one)
    (o.vctx && j < i && ((o'.vctx && !(o.inCons && k.bases.contains o.x)) ||
      -- a finished borrow: finished once its innermost such primitive has
      -- run, so not when this read is inside it too
      (o'.fin && !o'.lam && !(o'.finIn.head?.any o.finIn.contains))))

mutual
partial def annotE (k : LCtx) (os : Array Occ) (live : VSet) (e : Expr) : StateM Nat Expr := do
  match pathOf? e with
  | some (x, _) =>
    let i ← get
    set (i + 1 + ((k.cl[x]?).map (·.size)).getD 0)
    return if movable k os live i then e else .prim .«&keep» [e]
  | none => match e with
    | .lambda ps r b =>
      let fv := freeVars ps b
      modify (· + fv.size)
      let pre := fv.fold (init := #[]) fun acc v =>
        if liveVar live v || k.pinned.contains v || (os.filter (·.x == v)).size > 1 then acc.push v
        else acc
      let pinned := setUnion k.pinned fv
      let pinned := if k.refLam then ps.foldl (·.insert ·.1) pinned else pinned
      let k' := { k with pinned, refLam := false }
      let (_, b') := liveBlock k' b {} {}
      return .prim .«&lam» [.lit (.str (",".intercalate (sortStrs pre.toList))), .lambda ps r b']
    | .call f as => return .call f (← as.mapM (annotE k os live))
    | .prim op as =>
      let k := { k with refLam := false }
      let lend := refLamPrims.contains op
      return .prim op (← as.mapM fun a =>
        annotE (if lend && a matches .lambda .. then { k with refLam := true } else k) os live a)
    | .apply f as => do
      let f' ← annotE k os live f
      return .apply f' (← as.mapM (annotE k os live))
    | .field e f => return .field (← annotE k os live e) f
    | .construct t c as => return .construct t c (← as.mapM fun (n, e) => do pure (n, ← annotE k os live e))
    | e => return e

partial def annot (k : LCtx) (os : Array Occ) (live : VSet) (e : Expr) : Expr :=
  Id.run ((annotE { k with bases := baseReads {} e } os live e).run' 0)

/-- Annotate `st`; `out` is live after it, `loopIn` at the head of the
enclosing loop. Returns what is live before it. -/
partial def liveStmt (k : LCtx) (st : Stmt) (out loopIn : VSet) : VSet × Stmt :=
  let occs1 (e : Expr) : Array Occ := occs k true false #[] e
  match st with
  | .let_ n t e =>
    let live := killVar out n
    let os := occs1 e
    (setUnion live (varsOf os e), .let_ n t (annot k os live e))
  | .var_ n t e =>
    let live := killVar out n
    let os := occs1 e
    (setUnion live (varsOf os e), .var_ n t (annot k os live e))
  | .declare n _ => (killVar out n, st)
  | .assign ts =>
    let live := ts.foldl (fun s (n, _) => killVar s n) out
    -- one tuple: `(a, b) = (e1, e2)`
    let tup := .prim .prod_mk (ts.map (·.2))
    let os := occs k true false #[] tup
    let es : List Expr := Id.run (((ts.map (·.2)).mapM (annotE { k with bases := baseReads {} tup } os live)).run' 0)
    (setUnion live (varsOf os tup), .assign ((ts.map (·.1)).zip es))
  | .return_ e =>
    let os := occs1 e
    (varsOf os e, .return_ (annot k os {} e))
  | .continue_ => (loopIn, st)
  | .unreachable_ => ({}, st)
  | .if_ c t e =>
    let (it, t') := liveBlock k t out loopIn
    let (ie, e') := liveBlock k e out loopIn
    let live := setUnion it ie
    let os := occs1 c
    (setUnion live (varsOf os c), .if_ (annot k os live c) t' e')
  | .match_ s ty arms d =>
    let (live, arms') := arms.foldr (init := (({} : VSet), ([] : List Arm))) fun arm (live, acc) =>
      match arm with
      | .mk c bs b =>
        let (ia, b') := liveBlock k b out loopIn
        let ia := bs.foldl (fun s (_, l) => killVar s l) ia
        (setUnion live ia, .mk c bs b' :: acc)
    let (live, d') := match d with
      | some b => let (id, b') := liveBlock k b out loopIn; (setUnion live id, some b')
      | none => (live, none)
    let os := occs1 s
    (setUnion live (varsOf os s), .match_ (annot k os live s) ty arms' d')
  | .loop b =>
    -- the body falls through to the next iteration: iterate to the fixpoint
    let rec go (h : VSet) (fuel : Nat) : VSet × List Stmt :=
      let (i, b') := liveBlock k b h h
      if fuel == 0 || i.toList.all h.contains then (h, b') else go (setUnion h i) (fuel - 1)
    let (h, b') := go {} 1000
    (h, .loop b')

partial def liveBlock (k : LCtx) (b : List Stmt) (out loopIn : VSet) : VSet × List Stmt :=
  b.foldr (init := (out, [])) fun st (out, acc) =>
    let (i, st') := liveStmt k st out loopIn
    (i, st' :: acc)
end

mutual
partial def refList (acc : Array String) : Expr → Array String
  | .var n => acc.push n
  | .lit _ => acc
  | .call _ as | .prim _ as => as.foldl refList acc
  | .apply f as => as.foldl refList (refList acc f)
  | .field e _ => refList acc e
  | .construct _ _ as => as.foldl (fun a (_, e) => refList a e) acc
  | .lambda _ _ b => refListB acc b

partial def refListB (acc : Array String) (b : List Stmt) : Array String :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ _ _ e | .var_ _ _ e | .return_ e => refList acc e
    | .assign ts => ts.foldl (fun a (_, e) => refList a e) acc
    | .match_ s _ arms d =>
      let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => refListB a b) (refList acc s)
      match d with | some b => refListB acc b | none => acc
    | .if_ c t e => refListB (refListB (refList acc c) t) e
    | .loop b => refListB acc b
    | _ => acc
end

mutual
partial def calleeList (acc : Array String) : Expr → Array String
  | .apply f as =>
    let acc := match f with | .var n => acc.push n | _ => calleeList acc f
    as.foldl calleeList acc
  | .call _ as | .prim _ as => as.foldl calleeList acc
  | .field e _ => calleeList acc e
  | .construct _ _ as => as.foldl (fun a (_, e) => calleeList a e) acc
  | .lambda _ _ b => calleeListB acc b
  | _ => acc

partial def calleeListB (acc : Array String) (b : List Stmt) : Array String :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ _ _ e | .var_ _ _ e | .return_ e => calleeList acc e
    | .assign ts => ts.foldl (fun a (_, e) => calleeList a e) acc
    | .match_ s _ arms d =>
      let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => calleeListB a b) (calleeList acc s)
      match d with | some b => calleeListB acc b | none => acc
    | .if_ c t e => calleeListB (calleeListB (calleeList acc c) t) e
    | .loop b => calleeListB acc b
    | _ => acc
end

/-- Let-bound closures that are only ever called (join points turned into
local functions): they print as plain closures borrowing what they capture. -/
partial def localClosures (body : List Stmt) : Std.HashMap String VSet :=
  let refs := refListB #[] body
  let callees := calleeListB #[] body
  let rec scan (acc : Std.HashMap String VSet) (b : List Stmt) : Std.HashMap String VSet :=
    b.foldl (init := acc) fun acc st => match st with
      | .let_ n _ (.lambda ps _ lb) =>
        let acc := scan acc lb
        if (refs.filter (· == n)).size == (callees.filter (· == n)).size then acc.insert n (freeVars ps lb)
        else acc
      | .match_ _ _ arms d =>
        let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => scan a b) acc
        match d with | some b => scan acc b | none => acc
      | .if_ _ t e => scan (scan acc t) e
      | .loop b => scan acc b
      | _ => acc
  scan {} body

/-- Targets of every `assign` in `b` (not looking into closures). -/
partial def assignTargets (b : List Stmt) (acc : VSet := {}) : VSet :=
  b.foldl (init := acc) fun acc st => match st with
    | .assign ts => ts.foldl (·.insert ·.1) acc
    | .match_ _ _ arms d =>
      let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => assignTargets b a) acc
      match d with | some b => assignTargets b acc | none => acc
    | .if_ _ t e => assignTargets e (assignTargets t acc)
    | .loop b => assignTargets b acc
    | _ => acc

mutual
/-- Variables referenced inside closures in an expression. -/
partial def lamRefsE (acc : VSet) : Expr → VSet
  | .lambda _ _ b => refsB acc b
  | .call _ as | .prim _ as => as.foldl lamRefsE acc
  | .apply f as => as.foldl lamRefsE (lamRefsE acc f)
  | .field e _ => lamRefsE acc e
  | .construct _ _ as => as.foldl (fun a (_, e) => lamRefsE a e) acc
  | _ => acc

partial def lamRefsB (acc : VSet) (b : List Stmt) : VSet :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ _ _ e | .var_ _ _ e | .return_ e => lamRefsE acc e
    | .assign ts => ts.foldl (fun a (_, e) => lamRefsE a e) acc
    | .match_ sc _ arms d =>
      let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => lamRefsB a b) (lamRefsE acc sc)
      match d with | some b => lamRefsB acc b | none => acc
    | .if_ c t e => lamRefsB (lamRefsB (lamRefsE acc c) t) e
    | .loop b => lamRefsB acc b
    | _ => acc
end

/-- The `let x := t.f` (a field path of a variable) in `b`, outside closures. -/
partial def projLets (b : List Stmt) (acc : Std.HashMap String String := {}) :
    Std.HashMap String String :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ n _ e => match pathOf? e with
      | some (r, _ :: _) => acc.insert n r
      | _ => acc
    | .match_ _ _ arms d =>
      let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => projLets b a) acc
      match d with | some b => projLets b acc | none => acc
    | .if_ _ t e => projLets e (projLets t acc)
    | .loop b => projLets b acc
    | _ => acc

/-- Use a field path in place of the variable bound to it (`let x := t.f`),
so that the ownership analysis sees the path itself: `t.f` can then be
borrowed where it is only read and moved out of `t` at its last use. Bound
to its own variable, the field was cloned while `t` was still live, so an
update of it (`t.f.insert k v`, copy-on-write) always copied the whole map
or list: quadratic for a structure updated in a loop. Locals are unique
(`uniqueLocals`); a path whose variable is assigned, or a variable used
inside a closure (which would then capture all of `t`), stays as it is. -/
def inlineProjections (b : List Stmt) : List Stmt :=
  let cands := projLets b
  if cands.isEmpty then b else
  let assigned := assignTargets b
  let inLam := lamRefsB {} b
  let inl : Std.HashSet String := cands.fold (init := {}) fun acc n r =>
    if assigned.contains r || assigned.contains n || inLam.contains n then acc else acc.insert n
  if inl.isEmpty then b else IR.substBlock inl {} b

/-- Variables assigned inside a loop in `b`. -/
partial def loopAssigned (b : List Stmt) (acc : VSet := {}) : VSet :=
  b.foldl (init := acc) fun acc st => match st with
    | .loop b => assignTargets b acc
    | .match_ _ _ arms d =>
      let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => loopAssigned b a) acc
      match d with | some b => loopAssigned b acc | none => acc
    | .if_ _ t e => loopAssigned e (loopAssigned t acc)
    | _ => acc

/-- How a statement whose every path ends in an `assign` (a join point
parameter) or leaves can initialise a `let`: `some (some targets)`, `some
none` (every path leaves), or `none` (it can't). -/
partial def termB (b : List Stmt) : Option (Option (List String)) :=
  let merge (a b : Option (Option (List String))) : Option (Option (List String)) :=
    match a, b with
    | none, _ | _, none => none
    | some none, x | x, some none => x
    | some (some x), some (some y) => if x == y then some (some x) else none
  match b.getLast? with
  | none => none
  | some st =>
    -- statements before the last may only assign variables declared among them
    let locals := b.dropLast.foldl (fun s st => match st with | .declare n _ => s.insert n | _ => s) ({} : VSet)
    if (assignTargets b.dropLast).toList.any (!locals.contains ·) then none else
    match st with
    | .assign ts => some (some (ts.map (·.1)))
    | .return_ _ | .continue_ | .unreachable_ => some none
    | .if_ _ t e => merge (termB t) (termB e)
    | .match_ _ _ arms d =>
      let r := arms.foldl (init := some none) fun acc arm => match arm with
        | .mk _ _ b => merge acc (termB b)
      match d with | some b => merge r (termB b) | none => r
    | _ => none

/-! ## Borrowed string parameters

Read-only-parameter borrowing is **opt-in**: `generate`'s `borrow` flag
(`leanto gen --to rs --borrow-params`); off, no parameter is `&`-borrowed and
the ABI is exactly by value. The analysis below only runs when that flag is
set.

A `String` parameter is printed `&str` when the function only reads it:
every occurrence is an argument the printer prints by reference (`refArgs`:
`rt::str_*`, a comparison, a panic message, the right of `+`) or is passed on
to another borrowed parameter, and no closure mentions it and nothing assigns
or rebinds it. The set is the greatest fixed point over the call graph, so
recursive functions keep borrowing. Callers pass `&x` (or the borrowed
parameter itself, without another `&`). Without it, a `String` passed to a
function and used again is cloned (O(n) per call). -/

/-- Arguments of primitives that the printer prints by reference as `&str`
(`rf`, or a comparison operand, which `&str` and `String` both support). -/
def refArgs : List (IR.Prim × Nat) :=
  [(.string_intercalate, 0), (.string_append, 1), (.string_to_list, 0), (.string_to_utf8, 0),
   (.panic, 0), (.panic_unless, 1), (.string_split_on, 0), (.string_split_on, 1),
   (.string_contains, 0), (.string_contains, 1), (.string_utf8_size, 0), (.string_get, 0),
   (.string_is_valid, 0), (.string_prev, 0), (.string_extract, 0), (.string_find, 0),
   (.string_rev_find, 0), (.string_find_str, 0), (.string_find_str, 1), (.string_replace, 0),
   (.string_replace, 1), (.string_replace, 2), (.string_length, 0), (.string_eq, 0),
   (.string_eq, 1)]

mutual
/-- Is every occurrence of `x` in `e` a read by reference, given the
parameters currently assumed borrowed? -/
partial def onlyRefE (bor : Std.HashMap Name (List Nat)) (x : String) : Expr → Bool
  | .var y => y != x
  | .lit _ => true
  | .call g as => as.zipIdx.all fun (a, i) =>
    (a matches .var _ && (bor.getD g []).contains i) || onlyRefE bor x a
  | .prim op as => as.zipIdx.all fun (a, i) =>
    (a matches .var _ && refArgs.contains (op, i)) || onlyRefE bor x a
  | .apply f as => onlyRefE bor x f && as.all (onlyRefE bor x)
  | .field e _ => onlyRefE bor x e
  | .construct _ _ as => as.all (onlyRefE bor x ·.2)
  | .lambda _ _ b => !(refsB {} b).contains x

partial def onlyRefB (bor : Std.HashMap Name (List Nat)) (x : String) (b : List Stmt) : Bool :=
  b.all fun st => match st with
    | .let_ n _ e | .var_ n _ e => n != x && onlyRefE bor x e
    | .declare n _ => n != x
    | .return_ e => onlyRefE bor x e
    | .assign ts => ts.all fun (n, e) => n != x && onlyRefE bor x e
    | .match_ s _ arms d =>
      onlyRefE bor x s &&
        arms.all (fun | .mk _ bs b => bs.all (·.2 != x) && onlyRefB bor x b) &&
        (d.map (onlyRefB bor x)).getD true
    | .if_ c t e => onlyRefE bor x c && onlyRefB bor x t && onlyRefB bor x e
    | .loop b => onlyRefB bor x b
    | _ => true
end

/-! ### Borrowed parameters of other types

Gated by `generate`'s `borrow` flag (opt-in; `--borrow-params`). When set,
a parameter of a type that is not `Copy` (a structure, a list, a map, a
`Nat`, …) is a reference (`s: &State`) when the function only reads it:
every read of it (or of a field path of it) is one the printer prints in
place or by reference (a method receiver such as `s.rooms.contains_key(…)`,
a comparison or arithmetic operand, a borrowed argument of a call, a
closure the runtime calls in place), never one that takes the value (a
call argument by value, a structure field, a `match` scrutinee, a `let`).
So the caller lends instead of moving or cloning, and the body clones
nothing it did not clone before. (samples/Rust friction 7, clippy's
`needless_pass_by_value`.) -/

/-- Argument positions of primitives the printer prints in place or by
reference (`pl`, `rf`). -/
def placeArgs : List (IR.Prim × Nat) :=
  [(.array_all, 0), (.array_all, 2), (.array_all, 3), (.array_any, 0), (.array_any, 2),
   (.array_any, 3), (.array_erase_idx_bang, 1), (.array_extract, 1), (.array_extract, 2),
   (.array_filter, 2), (.array_filter, 3), (.array_foldl, 3), (.array_foldl, 4),
   (.array_get, 0), (.array_get, 1), (.array_get_d, 0), (.array_get_d, 1),
   (.array_modify, 1), (.array_set, 1), (.array_size, 0), (.char_of_nat, 0),
   (.i53_of_int, 0), (.int_nat_abs, 0), (.int_repr, 0), (.int_to_nat, 0), (.list_all, 0),
   (.list_any, 0), (.list_at, 0), (.list_contains, 0), (.list_contains, 1), (.list_done, 0),
   (.list_dropn, 0), (.list_erase_idx, 1), (.list_find, 1), (.list_head, 0),
   (.list_head_d, 0), (.list_is_empty, 0), (.list_last, 0), (.list_length, 0),
   (.list_range, 0), (.list_replicate, 0), (.list_sum, 0), (.list_take, 0),
   (.list_zip_idx, 1), (.map_all, 0), (.map_any, 0), (.map_contains, 0), (.map_contains, 1),
   (.map_diff, 1), (.map_erase, 1), (.map_get, 0), (.map_get, 1), (.map_get_d, 0),
   (.map_get_d, 1), (.map_get_present, 0), (.map_get_present, 1), (.map_inter, 1),
   (.map_is_empty, 0), (.map_keys, 0), (.map_size, 0), (.map_to_list, 0), (.map_union, 1),
   (.map_values, 0), (.n53_of_nat, 0), (.nat_pow, 1), (.nat_repr, 0), (.option_is_none, 0),
   (.option_is_some, 0), (.set_all, 0), (.set_any, 0), (.set_eq, 0), (.set_eq, 1),
   ((IR.Prim.tmap .contains), 0), ((IR.Prim.tmap .contains), 1), ((IR.Prim.tmap .get), 0), ((IR.Prim.tmap .get), 1), ((IR.Prim.tmap .get_d), 0),
   ((IR.Prim.tmap .get_d), 1), ((IR.Prim.tmap .erase), 1), ((IR.Prim.tmap .keys), 0), ((IR.Prim.tmap .to_list), 0), ((IR.Prim.tmap .values), 0),
   ((IR.Prim.tmap .min_key), 0), ((IR.Prim.tmap .max_key), 0), ((IR.Prim.tmap .size), 0), ((IR.Prim.tmap .is_empty), 0),
   ((IR.Prim.tmap .all), 0), ((IR.Prim.tmap .any), 0), ((IR.Prim.tmap .set_all), 0), ((IR.Prim.tmap .set_any), 0)]

/-- Primitives whose closure argument is printed as a plain closure the
runtime calls in place (`fnArg`): it borrows what it captures. -/
def fnArgPrims : List IR.Prim :=
  [.array_all, .array_any, .array_filter, .array_foldl, .array_modify, .list_all, .list_any,
   .list_filter, .list_filter_map, .list_find, .list_foldl, .list_foldr, .list_map,
   .list_map_idx, .list_merge_sort, .list_partition, .list_zip_with, .map_all, .map_alter,
   .map_any, .map_filter, .map_modify, .option_map, .set_all, .set_any, .set_filter,
   (IR.Prim.tmap .foldl), (IR.Prim.tmap .set_foldl), (IR.Prim.tmap .filter), (IR.Prim.tmap .set_filter), (IR.Prim.tmap .all), (IR.Prim.tmap .any),
   (IR.Prim.tmap .set_all), (IR.Prim.tmap .set_any), .string_find, .string_rev_find]

mutual
/-- Does every read of `x` in `e` leave its value in place? `val`: `e` is
in a position that takes a value. -/
partial def readsOnlyE (bor : Std.HashMap Name (List Nat)) (x : String) (val : Bool) (e : Expr) : Bool :=
  match pathOf? e with
  | some (y, _) => y != x || !val
  | none => match e with
    | .call g as =>
      let bs := bor.getD g []
      as.zipIdx.all fun (a, i) => readsOnlyE bor x (!bs.contains i) a
    | .prim op as =>
      as.zipIdx.all fun (a, i) => match a with
        | .lambda _ _ b =>
          -- a closure the runtime calls in place borrows `x`
          if fnArgPrims.contains op then readsOnlyB bor x b true else !(refsB {} b).contains x
        | _ =>
          readsOnlyE bor x (val && !(finPrims.contains op || placeArgs.contains (op, i) ||
            refArgs.contains (op, i))) a
    | .apply f as => readsOnlyE bor x false f && as.all (readsOnlyE bor x true)
    | .field b _ => readsOnlyE bor x true b
    | .construct _ _ fs => fs.all (readsOnlyE bor x true ·.2)
    | .lambda _ _ b => !(refsB {} b).contains x
    | _ => true

/-- `readsOnlyE` over a block, which must not rebind `x`. `inLam`: a closure
the runtime calls in place, where `x` is captured and so never moved:
any read of it costs what it did before. -/
partial def readsOnlyB (bor : Std.HashMap Name (List Nat)) (x : String) (b : List Stmt) (inLam : Bool := false) : Bool :=
  let e (val : Bool) (ex : Expr) : Bool := readsOnlyE bor x (val && !inLam) ex
  b.all fun st => match st with
    | .let_ n _ ex | .var_ n _ ex => n != x && e true ex
    | .declare n _ => n != x
    | .return_ ex => e true ex
    | .assign ts => ts.all fun (n, ex) => n != x && e true ex
    | .match_ sc _ arms d =>
      e true sc &&
        arms.all (fun | .mk _ bs b => bs.all (·.2 != x) && readsOnlyB bor x b inLam) &&
        (d.map (readsOnlyB bor x · inLam)).getD true
    | .if_ c t f => e false c && readsOnlyB bor x t inLam && readsOnlyB bor x f inLam
    | .loop b => readsOnlyB bor x b inLam
    | _ => true
end

/-- The borrowed parameters (indices) of every function, from each
function's name, parameters and body as printed. Only consulted when
`generate`'s `borrow` flag (opt-in) is set. -/
def borrowedParams (fns : List (Name × List (String × Ty) × List Stmt)) (lendable : Ty → Bool := fun _ => false) :
    Std.HashMap Name (List Nat) := Id.run do
  let mut bor : Std.HashMap Name (List Nat) := fns.foldl (init := {}) fun m (f, ps, _) =>
    let is := ps.zipIdx.filterMap fun ((_, t), i) => if t == .string || lendable t then some i else none
    if is.isEmpty then m else m.insert f is
  let mut changed := true
  while changed do
    changed := false
    for (f, ps, b) in fns do
      let is := bor.getD f []
      if is.isEmpty then continue
      let keep := is.filter fun i => match ps[i]? with
        | some (x, .string) => onlyRefB bor x b
        | some (x, _) => readsOnlyB bor x b
        | none => false
      if keep.length != is.length then
        changed := true
        bor := if keep.isEmpty then bor.erase f else bor.insert f keep
  return bor

/-! ## Printer state -/

structure Symbol where
  module : Name
  ident : String
  isType : Bool

inductive BMode where
  | stmt
  /-- The value of the block is the value of the function or closure. -/
  | tail
  /-- The value of the block initialises these variables (`let y = if …`). -/
  | value (targets : List String)
  deriving BEq, Inhabited

inductive Mode where
  /-- An owned value: move, or clone. -/
  | val
  /-- A place, read without moving (receivers of `&self` methods). -/
  | place
  /-- `&x`. -/
  | ref
  /-- An operand of a `Nat`/`Int` operator: move, or borrow (`&x + &y`). -/
  | opnd
  /-- An operand of a comparison: a place, literals bare. -/
  | cmp
  deriving BEq, Inhabited

structure Ctx where
  module : Name
  symbols : Std.HashMap Name Symbol
  types : Std.HashMap Name TypeDecl
  sigs : Std.HashMap Name FnDecl
  /-- Identifiers declared in this module. -/
  own : Std.HashSet String
  /-- Every function identifier: locals must not shadow them. -/
  fnIdents : Std.HashSet String
  /-- Types that get a JSON codec (no function inside; `codecs` on). -/
  codable : Std.HashSet Name := {}
  /-- The codec function names chosen for the crate's types (canonical
  and API), assigned in `generate` per module: `T`'s API name
  (`t_api_codec`) is also `T_api`'s canonical one, so names are taken
  in declaration order and a taken name gains `_json` rather than
  being emitted twice. Canonical names are assigned first, so
  `--json api` never renames them. -/
  codecNames : Std.HashMap Name String := {}
  apiCodecNames : Std.HashMap Name String := {}
  /-- `--json api`: every codable type also gets its API JSON codec
  (`<t>_api_codec`, docs/proposals/api-json.md). -/
  apiCodecs : Bool := false
  /-- Whether the codec printed now is an API JSON codec (`codecs` with
  `api`): the API leaves, and the `<t>_api_codec` names of the types. -/
  api : Bool := false
  /-- Fields of a type that hold the type itself (`Box`ed): `T|ctor|field`,
  `ctor` empty for structures. -/
  boxed : Std.HashSet String := {}
  env : Std.HashMap String Ty := {}
  localFns : VSet := {}
  retTy : Ty := .unit
  ind : Nat := 0
  /-- The module's visibility (`IR.Module.hidden`). -/
  mod : Module := default
  /-- Generic functions whose type parameters must be `Send + Sync +
  'static` (`staticFns`). -/
  staticFns : Std.HashSet Name := {}
  /-- The Rust names of the crate's types: a type parameter may not be one. -/
  typeIdents : Std.HashSet String := {}
  /-- Every module's `IR.Module.traitImpls`, by (type, class). -/
  traits : Std.HashMap (Name × String) (Option Name) := {}
  /-- (type, trait) for the traits `Eq`, `Ord`, `Hash` a type does not
  implement (`lackedTraits`). -/
  lacks : Std.HashSet (Name × String) := {}
  /-- Borrowed parameters of every function (`borrowedParams`). -/
  borrowed : Std.HashMap Name (List Nat) := {}
  /-- This function's borrowed parameters (`&str`): read by reference
  without another `&`. -/
  refParams : VSet := {}
  /-- Parameters of a closure the runtime lends elements to (`&T`,
  `refLamPrims`): read by reference without another `&`, and cloned (or
  dereferenced, if `Copy`) where a value is needed. -/
  refLocals : VSet := {}

structure St where
  /-- One line per function the tree builder saw: `name<TAB>outcome<TAB>why`. -/
  astLog : Array String := #[]
  /-- the trees `chkFn` accepted and whose text was printed -/
  astTrees : Array Ast.RFn := #[]
  rtNames : Std.HashSet String := {}
  usesArc : Bool := false
  imports : Std.HashMap Name (Std.HashSet String) := {}
  importedBy : Std.HashMap String Name := {}

abbrev PM := ReaderT Ctx (StateM St)

def useRt (n : String) : PM String := do
  modify fun st => { st with rtNames := st.rtNames.insert n }
  return n

def useArc : PM Unit := modify fun st => { st with usesArc := true }

def useSymbol (n : Name) : PM String := do
  let ctx ← read
  match ctx.symbols[n]? with
  | some s =>
    if s.module == ctx.module then return s.ident
    let full := s!"{modRust s.module}::{s.ident}"
    if ctx.own.contains s.ident then return full
    match (← get).importedBy[s.ident]? with
    | some m => return if m == s.module then s.ident else full
    | none =>
      modify fun st => { st with
        importedBy := st.importedBy.insert s.ident s.module
        imports := st.imports.insert s.module ((st.imports.getD s.module {}).insert s.ident) }
      return s.ident
  | none => return snakeId (Common.declIdent ctx.module n)

/-- A local's Rust identifier: snake_case, `_` appended if a function has it. -/
def localIdent (fnIdents : Std.HashSet String) (n : String) : String :=
  let s := snakeId n
  if fnIdents.contains s then s ++ "_" else s

def localId (n : String) : PM String := do
  return localIdent (← read).fnIdents n

def member (f : String) : String := snakeId f

def ctorName (c : String) : String := camel c

def boxKey (t : Name) (c f : String) : String := s!"{t}|{c}|{f}"

def isBoxed (t : Name) (c f : String) : PM Bool := return (← read).boxed.contains (boxKey t c f)

/-- The fields of a type, with its parameters. -/
def declFields : TypeDecl → List String × List Field
  | .struct _ ps fs => (ps, fs)
  | .union _ ps cs => (ps, cs.flatMap (·.fields))
  | .enum .. => ([], [])

mutual
/-- The parameters of the named type `n` that it holds inline: a field that
is the parameter itself, or holds it in an `Option`, pair, `Except` or an
argument of another named type that holds that argument inline
(`structure Hold (α) where w : Wrap α`). `seen`: the types being visited (a
type reached again adds nothing). -/
partial def inlineParams (types : Std.HashMap Name TypeDecl) (seen : List Name) (n : Name) : List String :=
  if seen.contains n then [] else
  let (ps, fs) := (types.get? n).map declFields |>.getD ([], [])
  let vs := fs.flatMap (inlineVars types (n :: seen) ·.ty)
  ps.filter vs.contains

/-- The type variables a value of `t` holds inline. -/
partial def inlineVars (types : Std.HashMap Name TypeDecl) (seen : List Name) : Ty → List String
  | .var v => [v]
  | .option t => inlineVars types seen t
  | .except e a | .prod e a => inlineVars types seen e ++ inlineVars types seen a
  | .named m as =>
    let ps := (types.get? m).map (declFields · |>.1) |>.getD []
    let ips := inlineParams types seen m
    ((ps.zip as).filter (ips.contains ·.1)).flatMap (inlineVars types seen ·.2)
  | _ => []
end

/-- The named types a value of `t` holds inline (not behind a `List`,
`Array`, map or function, which are on the heap): `Option`, pairs and
`Except` are inline, and so is an argument of a named type that stores its
parameter inline (directly or through another named type). -/
partial def inlineNamed (types : Std.HashMap Name TypeDecl) : Ty → List Name
  | .option t => inlineNamed types t
  | .except e a | .prod e a => inlineNamed types e ++ inlineNamed types a
  | .named n as =>
    let ps := (types.get? n).map (declFields · |>.1) |>.getD []
    let ips := inlineParams types [] n
    n :: ((ps.zip as).filter (ips.contains ·.1)).flatMap (inlineNamed types ·.2)
  | _ => []

/-- Fields that hold, inline, a value of the type itself (directly, or
through another type that holds it inline: mutual types): they are `Box`ed,
so the type has a finite size. -/
def boxedFields (types : Std.HashMap Name TypeDecl) (d : TypeDecl) : List String :=
  -- the types that hold `d` inline, transitively (`d` itself first)
  let reaches (t : Name) : Bool := Id.run do
    let mut seen : Std.HashSet Name := {}
    let mut todo := [t]
    for _ in [0:types.size + 1] do
      match todo with
      | [] => return false
      | u :: rest =>
        todo := rest
        if u == d.name then return true
        if seen.contains u then continue
        seen := seen.insert u
        let (_, fs) := (types.get? u).map declFields |>.getD ([], [])
        todo := todo ++ fs.flatMap (inlineNamed types ·.ty)
    return false
  let cyclic (fty : Ty) : Bool := (inlineNamed types fty).any reaches
  match d with
  | .struct n _ fs => fs.filter (cyclic ·.ty) |>.map (boxKey n "" ·.name)
  | .union n _ cs => cs.flatMap fun c => c.fields.filter (cyclic ·.ty) |>.map (boxKey n c.name ·.name)
  | .enum .. => []

/-! ## Types -/

partial def subst (s : List (String × Ty)) : Ty → Ty
  | .var n => (s.lookup n).getD (.var n)
  | .list t => .list (subst s t)
  | .array t => .array (subst s t)
  | .option t => .option (subst s t)
  | .except e a => .except (subst s e) (subst s a)
  | .prod a b => .prod (subst s a) (subst s b)
  | .map k v => .map (subst s k) (subst s v)
  | .fn as r => .fn (as.map (subst s)) (subst s r)
  | .named n as => .named n (as.map (subst s))
  | t => t

partial def unify (s : List (String × Ty)) : Ty → Ty → List (String × Ty)
  | .var n, t => if (s.lookup n).isSome then s else (n, t) :: s
  | .list a, .list b | .array a, .array b | .list a, .array b | .array a, .list b
  | .option a, .option b => unify s a b
  | .except a b, .except c d | .prod a b, .prod c d | .map a b, .map c d | .tmap a b, .tmap c d =>
    unify (unify s a c) b d
  | .fn as r, .fn bs r2 => (as.zip bs).foldl (fun s (a, b) => unify s a b) (unify s r r2)
  | .named n as, .named m bs => if n == m then (as.zip bs).foldl (fun s (a, b) => unify s a b) s else s
  | _, _ => s

/-- Does `t` contain a `Float` (`f64`), anywhere (`Float` fields break the
derived `Eq`/`Ord`/`Hash`, which `f64` does not have)? -/
def hasFloat : Ty → Bool
  | .float => true
  | .list t | .array t | .option t => hasFloat t
  | .except a b | .prod a b | .map a b | .tmap a b => hasFloat a || hasFloat b
  | .named _ as => as.any hasFloat
  | .fn as r => as.any hasFloat || hasFloat r
  | _ => false

partial def hasVar : Ty → Bool
  | .var _ => true
  | .list t | .array t | .option t => hasVar t
  | .except a b | .prod a b | .map a b | .tmap a b => hasVar a || hasVar b
  | .fn as r => as.any hasVar || hasVar r
  | .named _ as => as.any hasVar
  | _ => false

/-- The IEEE-754 bits as `0x…` (16 hex digits). -/
def bitsHex (b : UInt64) : String := Leanto.IR.hex16 b.toNat

partial def ty : Ty → PM String
  | .nat => useRt "Nat"
  | .int => useRt "Int"
  | .float => return "f64"
  | .bool => return "bool"
  | .string | .strBuf => return "String"
  | .char => return "char"
  | .unit => return "()"
  | .uint b => return s!"u{b}"
  | .sint b => return s!"i{b}"
  | .bounded false => return "u64"
  | .bounded true => return "i64"
  | .index => return "usize"
  | .list t | .array t => do return s!"{← useRt "List"}<{← ty t}>"
  | .option t => return s!"Option<{← ty t}>"
  | .except e a => return s!"Result<{← ty a}, {← ty e}>"
  | .prod a b => return s!"({← ty a}, {← ty b})"
  | .map k v => do return s!"{← useRt "Map"}<{← ty k}, {← ty v}>"
  | .tmap k v => do return s!"{← useRt "TreeMap"}<{← ty k}, {← ty v}>"
  | .fn as r => do
    useArc
    let ret ← if r == .unit then pure "" else do pure s!" -> {← ty r}"
    return s!"Arc<dyn Fn({", ".intercalate (← as.mapM ty)}){ret} + Send + Sync>"
  | .named n [] => useSymbol n
  | .named n as => return s!"{← useSymbol n}<{", ".intercalate (← as.mapM ty)}>"
  | .var n => return typeVar n (← read).typeIdents

def declParams (d : TypeDecl) : List String :=
  match d with
  | .struct _ ps _ | .union _ ps _ => ps
  | .enum .. => []

def fieldTy (t : Ty) (f : String) : PM (Option Ty) := do
  match t with
  | .named n args =>
    match (← read).types[n]? with
    | some (.struct _ ps fs) => return (fs.find? (·.name == f)).map fun fd => subst (ps.zip args) fd.ty
    | _ => return none
  | .prod a b => return if f == "0" then some a else if f == "1" then some b else none
  | _ => return none

/-- Type of the field `f` bound by matching constructor `c` of `t`. -/
def bindTy (t : Ty) (c f : String) : PM Ty := do
  match t with
  | .list et => return if f == "head" then et else .list et
  | .option et => return et
  | .except e a => return if c == "ok" then a else e
  | .named n args =>
    match (← read).types[n]? with
    | some (.union _ ps cs) =>
      let fs := ((cs.find? (·.name == c)).map (·.fields)).getD []
      return ((fs.find? (·.name == f)).map fun fd => subst (ps.zip args) fd.ty).getD .unit
    | some (.struct _ ps fs) =>
      return ((fs.find? (·.name == f)).map fun fd => subst (ps.zip args) fd.ty).getD .unit
    | _ => return .unit
  | _ => return .unit

partial def isCopy : Ty → PM Bool
  | .bool | .float | .uint _ | .sint _ | .bounded _ | .index | .unit | .char => return true
  | .option t => isCopy t
  | .prod a b | .except a b => do return (← isCopy a) && (← isCopy b)
  | .named n _ => do
    match (← read).types[n]? with
    | some (.enum ..) => return true
    | _ => return false
  | _ => return false

/-- `uint<bits>_<name>`. -/
def uintOp? (op : IR.Prim) : Option (Nat × String) := Common.uintOp? op

mutual
partial def typeOf (e : Expr) : PM (Option Ty) := do
  match e with
  | .var n => return (← read).env[n]?
  | .lit (.nat _) => return some .nat
  | .lit (.str _) => return some .string
  | .lit (.char _) => return some .char
  | .lit (.bool _) => return some .bool
  | .lit .unit => return some .unit
  | .lit (.float _) => return some .float
  | .lit (.sint b _) => return some (.sint b)
  | .field b f => match ← typeOf b with
    | some t => fieldTy t f
    | none => return none
  | .call f as => do
    let some d := (← read).sigs[f]? | return none
    let ats ← as.mapM fun a => typeOf a
    let s := (d.params.zip ats).foldl (fun s ((_, p), a) => match a with
      | some a => unify s p a
      | none => s) []
    return some (subst s d.ret)
  | .apply f _ => match ← typeOf f with
    | some (.fn _ r) => return some r
    | _ => return none
  | .construct t _ _ => return some (.named t [])
  | .lambda ps r _ => return some (.fn (ps.map (·.2)) r)
  | .prim op as => primTy op as

partial def primTy (op : IR.Prim) (as : List Expr) : PM (Option Ty) := do
  match Common.constPrimTy op with
  | some t => return some t
  | none =>
  -- argument-dependent primitives: where its result type comes from is the
  -- shared one-table classification `Common.primRule`, interpreted by
  -- `Common.primRuleTy`. Every argument's type is computed up front (typeOf has
  -- no state effects — it only reads the environment and the signatures), the
  -- rule looks each position up by index, and both backends share the exact
  -- same computation from the same rule.
  let atys ← as.mapM typeOf
  let argt (i : Nat) : Option Ty := (atys[i]?).getD none
  match Common.primRule op with
  | some rule => return Common.primRuleTy argt rule
  | none =>
  -- no rule: these ops return their first argument's type
  let t0 : PM (Option Ty) := match as with | a :: _ => typeOf a | [] => pure none
  t0
end

partial def containsFn (seen : List Name) : Ty → PM Bool
  | .fn .. => return true
  | .list t | .array t | .option t => containsFn seen t
  | .except a b | .prod a b | .map a b | .tmap a b => do return (← containsFn seen a) || (← containsFn seen b)
  | .named n as => do
    if ← as.anyM (containsFn seen) then return true
    if seen.contains n then return false
    match (← read).types[n]? with
    | some (.struct _ _ fs) => fs.anyM fun f => containsFn (n :: seen) f.ty
    | some (.union _ _ cs) => cs.anyM fun c => c.fields.anyM fun f => containsFn (n :: seen) f.ty
    | _ => return false
  | _ => return false

/-! ## Expressions -/

def paren (p min : Nat) (s : String) : String := if p < min then s!"({s})" else s

def isLit : Expr → Bool
  | .lit _ | .prim .int_of_nat [.lit _] => true
  | _ => false

/-- Bodies that are a single value (no statements before it). -/
def singleValue? (b : List Stmt) (m : BMode) : Option (List (String × Expr)) :=
  match m, b with
  | .tail, [.return_ e] => some [("", e)]
  | .value ts, [.assign as] => if as.map (·.1) == ts then some as else none
  | _, _ => none

/-- `let x = e` needs a type when nothing else determines it. -/
def needsAnnot : Expr → Bool
  | .prim .list_nil _ | .prim .array_empty _ | .prim .map_empty _ | .prim (IR.Prim.tmap .empty) _
  | .prim .option_none _ | .prim .except_ok _ | .prim .except_error _ | .prim .stack_new _ => true
  | _ => false

mutual
partial def useE (e : Expr) (m : Mode) (exp : Option Ty) (prec : Nat := 1) : PM String := do
  let (s, p) ← useP e m exp
  return paren p prec s

partial def pathStr (e : Expr) : PM String := do
  return (← pathStrB e).1

/-- `pathStr`, and whether its last field is a `Rec` (a recursive field):
moving it out is `Rec::unwrap_or_clone(x.f)`. -/
partial def pathStrB (e : Expr) : PM (String × Bool) := do
  match pathOf? e with
  | some (x, fs) =>
    let base ← localId x
    let s := base ++ String.join (fs.map fun f => if f == "0" || f == "1" then "." ++ f else "." ++ member f)
    -- a `Box`ed field reads through the box
    let ctx ← read
    let mut t := ctx.env[x]?
    let mut boxed := false
    for f in fs do
      boxed := match t with
        | some (.named n _) => ctx.boxed.contains (boxKey n "" f)
        | _ => false
      t := ← match t with | some ft => fieldTy ft f | none => pure none
    return if boxed then (s!"(*{s})", true) else (s, false)
  | none => return ("?", false)

partial def useP (e : Expr) (m : Mode) (exp : Option Ty) : PM (String × Nat) := do
  match e with
  | .prim .«&keep» [p] =>
    let s ← pathStr p
    let copy ← match ← typeOf p with
      | some t => isCopy t
      | none => pure false
    if let .var x := p then
      if (← read).refLocals.contains x then
        match m with
        | .val => return if copy then (s!"*{s}", 17) else (s!"{s}.clone()", 19)
        | .opnd => return if copy then (s!"*{s}", 17) else (s, 19)
        | .cmp => return (s!"*{s}", 17)
        | .place | .ref => return (s, 19)
    match m with
    | .val => return if copy then (s, 19) else (s!"{s}.clone()", 19)
    | .opnd => return if copy then (s, 19) else (s!"&{s}", 17)
    | .place | .cmp => return (s, 19)
    | .ref => return if (← isRefParam p) then (s, 19) else (s!"&{s}", 17)
  | .lit l => litP l m exp
  | .prim .int_of_nat [.lit (.nat n)] => litP (.nat n) m (some .int)
  | _ =>
    if (pathOf? e).isSome then
      let (s, arc) ← pathStrB e
      if arc && (m == .val || m == .opnd) then
        -- a moved recursive field: out of its `Rec` (a clone if shared)
        return (s!"{← useRt "Rec"}::unwrap_or_clone({String.ofList (s.toList.drop 2).dropLast})", 19)
      return if m == .ref && !(← isRefParam e) then (s!"&{s}", 17) else (s, 19)
    let (s, p) ← exprP e exp
    return if m == .ref then (s!"&{paren p 17 s}", 17) else (s, p)

/-- A borrowed (`&str`) parameter of the function being printed. -/
partial def isRefParam (e : Expr) : PM Bool := do
  match e with
  | .var x => return (← read).refParams.contains x || (← read).refLocals.contains x
  | _ => return false

partial def litP (l : Lit) (m : Mode) (exp : Option Ty) : PM (String × Nat) := do
  match l with
  | .nat n =>
    match exp with
    | some .int =>
      -- a bare literal (operand of an operator) needs no import
      if n < 2 ^ 63 && (m == .opnd || m == .cmp) then return (toString n, 20)
      let i ← useRt "Int"
      if n ≥ 2 ^ 63 then
        let s := s!"{i}::lit(\"{n}\")"
        return if m == .ref then (s!"&{s}", 17) else (s, 19)
      match m with
      | .opnd | .cmp => return (toString n, 20)
      | .ref => return (s!"&{i}::from({n})", 17)
      | _ => return (s!"{i}::from({n})", 19)
    | some (.uint _) | some .index => return if m == .ref then (s!"&{n}", 17) else (toString n, 20)
    | _ =>
      -- a bare literal (operand of an operator) needs no import
      if n < 2 ^ 64 && (m == .opnd || m == .cmp) then return (toString n, 20)
      let t ← useRt "Nat"
      if n ≥ 2 ^ 64 then
        let s := s!"{t}::lit(\"{n}\")"
        return if m == .ref then (s!"&{s}", 17) else (s, 19)
      match m with
      | .opnd | .cmp => return (toString n, 20)
      | .ref => return (s!"&{t}::from({n})", 17)
      | _ => return (s!"{t}::from({n})", 19)
  | .char c =>
    let lit := charLit c
    return if m == .ref then (s!"&{lit}", 17) else (lit, 20)
  | .str s =>
    match m with
    | .val => return (s!"String::from({strLit s})", 19)
    | .ref => return (s!"&String::from({strLit s})", 17)
    | _ => return (strLit s, 20)
  | .bool b => return (toString b, 20)
  | .unit => return ("()", 20)
  | .float b => return (s!"f64::from_bits(0x{bitsHex b}u64)", 20)
  | .sint b n => return (s!"{n}i{b}", 20)

/-- An owned value of `e` (the default way to print an expression). -/
partial def v (e : Expr) (exp : Option Ty := none) (prec : Nat := 1) : PM String := useE e .val exp prec

/-- `e` as a place: no clone. -/
partial def pl (e : Expr) (prec : Nat := 19) : PM String := useE e .place none prec

partial def rf (e : Expr) (exp : Option Ty := none) : PM String := useE e .ref exp 1

/-- `o.unwrap_or(d)`, or `o.unwrap_or_default()` when `d` is an empty
collection (clippy's `unwrap_or_default`, audit/rs R12). -/
partial def unwrapOr (o d : String) : PM String := do
  let empties := ["List::new()", "rt::List::new()", "String::new()", "Map::new()", "rt::Map::new()"]
  return if empties.contains d then s!"{o}.unwrap_or_default()" else s!"{o}.unwrap_or({d})"

/-- An owned receiver of a method taking `self`. -/
partial def recv (e : Expr) : PM String := v e none 19

partial def exprP (e : Expr) (exp : Option Ty) : PM (String × Nat) := do
  match e with
  | .call f as => callP f as exp
  | .apply f as => applyP f as
  | .field b f => return (s!"{← pl b}.{member f}", 19)
  | .construct t c fs => constructP t c fs exp
  | .prim .«&lam» [.lit (.str pre), .lambda ps r b] => arcLambda ps r b pre false
  | .lambda ps r b => arcLambda ps r b "" false
  | .prim op as => primP op as exp
  | _ => useP e .val exp

/-- A call argument of (declared) type `t`. -/
partial def argStr (a : Expr) (t : Option Ty) : PM String := do
  match a with
  | .prim .«&lam» [.lit (.str pre), .lambda ps r b] =>
    let cast := match t with | some t => hasVar t | none => true
    let (s, p) ← arcLambda ps r b pre cast
    return paren p 1 s
  | _ => v a t

/-- An element of a list or array literal: a `uN` literal gets its suffix, so
that a closure over the elements (`.map(|x| x.wrapping_add(1))`) knows its
type. -/
partial def elemStr (a : Expr) (t : Option Ty) : PM String := do
  match a, t with
  | .lit (.nat n), some (.uint bits) => return s!"{n}_u{bits}"
  -- a closure: cast to `Arc<dyn Fn>`, or the collection's element type is
  -- inferred from it (`List::new().push(Arc::new(…))`, `#[fun _ => 100]`)
  | .prim .«&lam» [.lit (.str pre), .lambda ps r b], _ =>
    let (s, p) ← arcLambda ps r b pre true
    return paren p 1 s
  | .lambda ps r b, _ =>
    let (s, p) ← arcLambda ps r b "" true
    return paren p 1 s
  | _, _ => argStr a t

partial def callP (f : Name) (as : List Expr) (exp : Option Ty := none) : PM (String × Nat) := do
  let id ← useSymbol f
  let (pts, fish) ← match (← read).sigs[f]? with
    | some d => do
      let ats ← as.mapM fun a => typeOf a
      -- the expected result type first: an argument's own type may be a
      -- literal's guess (`gen 3` at `List UInt8` is not at `Nat`)
      let s0 := match exp with | some e => unify [] d.ret e | none => []
      let s := (d.params.zip ats).foldl (fun s ((_, p), a) => match a with
        | some a => unify s p a
        | none => s) s0
      -- A type parameter seen only through empty values (`None`, empty
      -- collections) has no type rustc could infer, and none the function
      -- can observe: instantiate it at `()` (`f::<_, ()>(None)`).
      let emptyArg : Expr → Bool
        | .prim .option_none [] | .prim .list_nil _ | .prim .array_empty _ | .prim .map_empty [] | .prim (IR.Prim.tmap .empty) _ => true
        | _ => false
      let mentions (v : String) (t : Ty) : Bool := subst [(v, .unit)] t != t
      let free := d.typeParams.filter fun v =>
        let uses := (d.params.zip as).filter fun ((_, p), _) => mentions v p
        (s.lookup v).isNone && !uses.isEmpty && uses.all (emptyArg ·.2) && !mentions v d.ret
      let s := free.map (·, Ty.unit) ++ s
      let fish := if free.isEmpty then "" else
        s!"::<{", ".intercalate (d.typeParams.map fun v => if free.contains v then "()" else "_")}>"
      pure (d.params.map (fun (_, p) => some (subst s p)), fish)
    | none => pure ([], "")
  let bs := (← read).borrowed.getD f []
  let args ← as.mapIdxM fun i a =>
    if bs.contains i then
      match a, pts[i]?.getD none with
      | .lit (.str s), _ => pure (strLit s)
      | _, some .string => rf a (some .string)
      | _, t => rf a t
    else argStr a (pts[i]?.getD none)
  return (s!"{id}{fish}({", ".intercalate args})", 19)

partial def applyP (f : Expr) (as : List Expr) : PM (String × Nat) := do
  let pts ← match ← typeOf f with
    | some (.fn ps _) => pure (ps.map some)
    | _ => pure []
  let args ← as.mapIdxM fun i a => argStr a (pts[i]?.getD none)
  let callee ← match unkeep f with
    | .var x => localId x
    | _ => do pure s!"({← pl f 0})"
  return (s!"{callee}({", ".intercalate args})", 19)

/-- Whether `e`, annotated by the ownership analysis, moves a path of `x`
(a read of `x…` not wrapped in `&keep`). -/
partial def movesFrom (x : String) (e : Expr) : Bool :=
  match e with
  | .prim .«&keep» [_] | .prim .«&lam» _ => false
  | _ => match pathOf? e with
    | some (y, _) => y == x
    | none => match e with
      | .call _ as | .prim _ as => as.any (movesFrom x)
      | .apply f as => movesFrom x f || as.any (movesFrom x)
      | .field e _ => movesFrom x e
      | .construct _ _ as => as.any fun (_, e) => movesFrom x e
      | _ => false

/-- A field initialiser, shortened to `f` when the value is the local `f`. -/
partial def fieldInit (n : String) (e : Expr) (t : Option Ty) (boxed : Bool := false) : PM String := do
  let s ← argStr e t
  let s ← if boxed then do pure s!"{← useRt "Rec"}::new({s})" else pure s
  return if s == member n then s else s!"{member n}: {s}"

/-- `T { a, b }`, one field per line when long. Field values are printed one
level deeper. -/
partial def structLit (head : String) (inits : List (PM String)) (base : Option String := none) :
    PM (String × Nat) := do
  let ind := (← read).ind
  let inits ← withReader ({ · with ind := ind + 1 }) (inits.mapM id)
  let parts := inits ++ (base.map (".." ++ ·)).toList
  let one := s!"{head} \{ {", ".intercalate parts} }"
  if (padOf ind).length + one.length <= 100 || parts.length < 2 then
    return (one, 20)
  let pad1 := padOf (ind + 1)
  let lines := inits.map (s!"{pad1}{·},\n") ++ (base.map (s!"{pad1}..{·}\n")).toList
  return (s!"{head} \{\n{String.join lines}{padOf ind}}", 20)

partial def constructP (t : Name) (c : String) (fs : List (String × Expr)) (exp : Option Ty) :
    PM (String × Nat) := do
  let tn ← useSymbol t
  let decl := (← read).types[t]?
  let args := match exp with | some (.named n as) => if n == t then as else [] | _ => []
  let ps := (decl.map declParams).getD []
  let s := ps.zip args
  match decl with
  | some (.enum ..) => return (s!"{tn}::{ctorName c}", 20)
  | some (.union _ _ cs) =>
    let dfs := ((cs.find? (·.name == c)).map (·.fields)).getD []
    if dfs.isEmpty then return (s!"{tn}::{ctorName c}", 20)
    let inits := fs.map fun (n, e) => do
      fieldInit n e ((dfs.find? (·.name == n)).map fun f => subst s f.ty) (← isBoxed t c n)
    structLit s!"{tn}::{ctorName c}" inits
  | _ =>
    let dfs := match decl with | some (.struct _ _ fs) => fs | _ => []
    let fty (n : String) : Option Ty := (dfs.find? (·.name == n)).map fun f => subst s f.ty
    -- `{ x with f := v }` copies most fields of `x`: print `T { f: v, ..x }`
    let env := (← read).env
    let copiedFrom (x : String) (n : String) (e : Expr) : Bool :=
      match unkeep e with | .field (.var y) f => y == x && f == n | _ => false
    let bases := (fs.filterMap fun (_, e) => match unkeep e with
      | .field (.var y) _ => some y
      | _ => none).eraseDups.filter fun x => match (env[x]? : Option Ty) with
        | some (Ty.named n _) => n == t
        | _ => false
    let best := bases.foldl (init := none) fun best x =>
      let k := (fs.filter fun (n, e) => copiedFrom x n e).length
      match best with
      | some (_, kb) => if k > kb then some (x, k) else best
      | none => some (x, k)
    match best with
    | some (x, k) =>
      if k >= 2 && 2 * k >= fs.length then
        let copied := fs.filter fun (n, e) => copiedFrom x n e
        let rest := fs.filter fun (n, e) => !copiedFrom x n e
        -- the base can move only if every non-`Copy` copied field could
        let clean ← copied.allM fun (_, e) => do
          match e with
          | .prim .«&keep» [p] => match ← typeOf p with
            | some ty => isCopy ty
            | none => pure false
          | _ => pure true
        let xid ← localId x
        -- another field moved out of `x` (`log: x.log.push(e)`): `x` is
        -- partly moved, so it cannot be cloned whole; the copied fields
        -- that must be clones are written out and the rest moves as `..x`
        if !clean && rest.any (fun (_, e) => movesFrom x e) then
          let explicit ← copied.filterM fun (_, e) => do
            match e with
            | .prim .«&keep» [p] => match ← typeOf p with
              | some ty => return !(← isCopy ty)
              | none => return true
            | _ => return false
          let rest := rest ++ explicit
          structLit tn (rest.map fun (n, e) => do fieldInit n e (fty n) (← isBoxed t "" n)) (some xid)
        else
        let base := if clean then xid else s!"{xid}.clone()"
        if rest.isEmpty then return (base, 19)
        structLit tn (rest.map fun (n, e) => do fieldInit n e (fty n) (← isBoxed t "" n)) (some base)
      else
        structLit tn (fs.map fun (n, e) => do fieldInit n e (fty n) (← isBoxed t "" n))
    | none =>
      if fs.isEmpty then return (s!"{tn} \{}", 20)
      structLit tn (fs.map fun (n, e) => do fieldInit n e (fty n) (← isBoxed t "" n))

partial def paramName (n : String) (b : List Stmt) : PM String := do
  let used := countBlock none {} b
  let id ← localId n
  return if used.contains n then id else "_" ++ id

/-- `fun x => f x`: the function itself. -/
partial def eta? (ps : List (String × Ty)) (b : List Stmt) : Option Expr :=
  let isParams (as : List Expr) : Bool :=
    !ps.isEmpty && as.length == ps.length &&
      (as.zip ps).all fun (a, (p, _)) => match unkeep a with | .var x => x == p | _ => false
  match b with
  | [.return_ (.call g as)] => if isParams as then some (.call g []) else none
  | [.return_ (.apply f as)] =>
    let fv := refsE {} f
    if isParams as && ps.all (fun (p, _) => !fv.contains p) then some f else none
  | _ => none

/-- `eta?`, except for a function with a borrowed parameter: its closure
takes the value and lends it (`|s| f(&s)`). -/
partial def etaP (ps : List (String × Ty)) (b : List Stmt) : PM (Option Expr) := do
  match eta? ps b with
  | some (.call g as) => return if (← read).borrowed.contains g then none else some (.call g as)
  | r => return r

/-- A closure body: an expression, or a block. -/
partial def lambdaBody (r : Ty) (b : List Stmt) : PM String := withReader ({ · with retTy := r }) do
  match b with
  -- a closure returning a closure (`fun a => fun b => …`): its return type
  -- is inferred, as `Arc<{closure}>`, unless the inner one is cast
  | [.return_ (.prim .«&lam» [.lit (.str pre), .lambda ps r' b'])] => return (← arcLambda ps r' b' pre true).1
  | [.return_ (.lambda ps r' b')] => return (← arcLambda ps r' b' "" true).1
  | [.return_ e] => v e r 0
  | _ =>
    let ind := (← read).ind
    return s!"\{\n{← block b (ind + 1) .tail}{padOf ind}}"

/-- `fun x => x`. -/
partial def isIdLam (f : Expr) : Bool :=
  match f with
  | .prim .«&lam» [_, .lambda [(x, _)] _ [.return_ e]] | .lambda [(x, _)] _ [.return_ e] =>
    match unkeep e with
    | .var y => x == y
    | _ => false
  | _ => false

/-- A closure passed to a runtime method (`map`, `fold`, …): a plain closure
that borrows what it captures. -/
partial def fnArg (f : Expr) (lend : Bool := false) : PM String := do
  match f with
  | .prim .«&lam» [_, .lambda ps r b] | .lambda ps r b =>
    match ← (if lend then pure none else etaP ps b) with
    | some (.call g _) => useSymbol g
    | some f => return s!"&*{← pl f 17}"
    | none =>
      let ps' ← ps.mapM fun (n, _) => paramName n b
      let body ← if lend then
          withReader (fun c => { c with refLocals := ps.foldl (·.insert ·.1) c.refLocals }) (lambdaBody r b)
        else lambdaBody r b
      return s!"|{", ".intercalate ps'}| {body}"
  | e =>
    if !lend then return s!"&*{← pl e 17}"
    -- a function value given references: called with clones
    let ps ← match ← typeOf (unkeep e) with
      | some (.fn ps _) => pure ps
      | _ => pure [Ty.unit]
    let names := (List.range ps.length).map fun i => s!"a{i}"
    let args ← (names.zip ps).mapM fun (n, t) => do
      return if (← isCopy t) then s!"*{n}" else s!"{n}.clone()"
    return s!"|{", ".intercalate names}| {← pl e 19}({", ".intercalate args})"

/-- A function value: `Arc::new(move |x: T| …)`; captured variables still
needed outside are cloned into it first (`pre`). -/
partial def arcLambda (ps : List (String × Ty)) (r : Ty) (b : List Stmt) (pre : String) (cast : Bool) :
    PM (String × Nat) := do
  useArc
  let fnTy ← ty (.fn (ps.map (·.2)) r)
  let wrap (s : String) : String := if cast then s!"{s} as {fnTy}" else s
  let wp : Nat := if cast then 16 else 19
  let preVars := ((pre.splitOn ",").filter (!·.isEmpty))
  match ← etaP ps b with
  | some (.call g _) => return (wrap s!"Arc::new({← useSymbol g})", wp)
  | some f =>
    match unkeep f with
    | .var x =>
      let id ← localId x
      return (if preVars.contains x then s!"{id}.clone()" else id, 19)
    | _ => return (s!"{← pl f 19}.clone()", 19)
  | none =>
  let params ← ps.mapM fun (n, t) => do pure s!"{← paramName n b}: {← ty t}"
  -- a lent element captured is cloned into the closure (`pre`): owned there
  let body ← withReader (fun c => { c with refLocals := preVars.foldl (·.erase ·) c.refLocals }) (lambdaBody r b)
  let arc := wrap s!"Arc::new(move |{", ".intercalate params}| {body})"
  let env := (← read).env
  let refLocals := (← read).refLocals
  let localFns := (← read).localFns
  let copies ← preVars.filterM fun x => do
    -- a local closure borrows what it captures: it is `Copy`
    if localFns.contains x then return true
    match env[x]? with
    | some t => isCopy t
    | none => return false
  let clones := preVars.filter fun x =>
    !localFns.contains x && (!copies.contains x || refLocals.contains x)
  if clones.isEmpty then return (arc, wp)
  let lets ← clones.mapM fun x => do
    let id ← localId x
    pure (if copies.contains x then s!"let {id} = *{id};" else s!"let {id} = {id}.clone();")
  return (s!"\{ {" ".intercalate lets} {arc} }", 20)

/-- `a o b` on `Nat`/`Int`: operands moved or borrowed, literals bare. -/
partial def arith (o : String) (p : Nat) (t : Ty) (a b : Expr) : PM (String × Nat) := do
  let minP := if o == "<<" || o == ">>" then 16 else p
  let l ← if isLit a && isLit b then useE a .val t minP else useE a .opnd t minP
  let r ← useE b .opnd t (if o == "<<" || o == ">>" then 16 else p + 1)
  return (s!"{l} {o} {r}", p)

partial def cmpOp (o : String) (t : Option Ty) (a b : Expr) : PM (String × Nat) := do
  -- a `UInt64` (or `USize`) as a `Nat` against another `Nat`: the runtime
  -- compares `u64` with `Nat` directly (no `Nat::from`, clippy's `cmp_owned`)
  -- a `UIntN` as a `Nat` against a literal that fits a `u64`: compared as
  -- `u64`s (`u64::from(x) < 65536`; `Nat::from(…) < 65536` is `cmp_owned`)
  let small (e : Expr) : Option Nat := match e with
    | .lit (.nat n) => if n < 2 ^ 64 then some n else none
    | _ => none
  let asU64 (e : Expr) : Option (Option Nat × Expr) := match e with
    | .prim .char_to_nat [x] => some (none, x)
    | .prim op [x] => [8, 16, 32, 64].find? (op.name == s!"uint{·}_to_nat") |>.map (fun b => (some b, x))
    | _ => none
  match asU64 a, asU64 b with
  -- (past `u64`, the runtime compares a `u64` with the `Nat` literal)
  | some (mbits, x), _ =>
    if b matches .lit (.nat _) then
      let xs ← v x (some (match mbits with | some bits => .uint bits | none => .char)) 19
      let l := if mbits == some 64 then xs else s!"u64::from({xs})"
      let r ← match small b with
        | some n => pure (toString n)
        | none => useE b .cmp t 10
      return (s!"{l} {o} {r}", 9)
  | _, some (mbits, y) =>
    if a matches .lit (.nat _) then
      let ys ← v y (some (match mbits with | some bits => .uint bits | none => .char)) 19
      let r := if mbits == some 64 then ys else s!"u64::from({ys})"
      let l ← match small a with
        | some n => pure (toString n)
        | none => useE a .cmp t 10
      return (s!"{l} {o} {r}", 9)
  | _, _ => pure ()
  match a, b with
  | .prim (.uint 64 "to_nat") [x], _ =>
    if !isLit b && !(b matches .prim (.uint 64 "to_nat") _) then
      return (s!"{← v x (some (.uint 64)) 10} {o} {← useE b .cmp t 10}", 9)
  | _, .prim (.uint 64 "to_nat") [y] =>
    if !isLit a then
      return (s!"{← useE a .cmp t 10} {o} {← v y (some (.uint 64)) 10}", 9)
  | _, _ => pure ()
  let l ← if isLit a && isLit b then useE a .val t 10 else useE a .cmp t 10
  let r ← useE b .cmp t 10
  return (s!"{l} {o} {r}", 9)

/-- An operand of a bitwise operator: parenthesised unless atomic. -/
partial def bitOpnd (e : Expr) (t : Ty) : PM String := useE e .val t 16

/-- A `uN` receiver: a literal gets its type suffix. -/
partial def uRecv (e : Expr) (bits : Nat) : PM String := do
  match e with
  | .lit (.nat n) => return s!"{n}_u{bits}"
  | _ => v e (some (.uint bits)) 19

partial def uintPrim (bits : Nat) (name : String) (as : List Expr) : PM (Option (String × Nat)) := do
  let t := Ty.uint bits
  match name, as with
  | "add", [a, b] => return some (s!"{← uRecv a bits}.wrapping_add({← v b t})", 19)
  | "sub", [a, b] => return some (s!"{← uRecv a bits}.wrapping_sub({← v b t})", 19)
  | "mul", [a, b] => return some (s!"{← uRecv a bits}.wrapping_mul({← v b t})", 19)
  | "div", [a, b] => return some (s!"{← uRecv a bits}.checked_div({← v b t}).unwrap_or(0)", 19)
  | "mod", [a, b] =>
    -- modulo zero is the dividend
    if (pathOf? (unkeep a)).isSome || isLit a then
      return some (s!"{← uRecv a bits}.checked_rem({← v b t}).unwrap_or({← v a t})", 19)
    else
      return some (s!"\{ let a = {← v a t 0}; a.checked_rem({← v b t}).unwrap_or(a) }", 20)
  | "and", [a, b] => return some (s!"{← bitOpnd a t} & {← bitOpnd b t}", 12)
  | "or", [a, b] => return some (s!"{← bitOpnd a t} | {← bitOpnd b t}", 10)
  | "xor", [a, b] => return some (s!"{← bitOpnd a t} ^ {← bitOpnd b t}", 11)
  -- Lean shifts by the amount modulo the width
  | "shl", [a, .lit (.nat k)] => return some (s!"{← bitOpnd a t} << {k % bits}", 13)
  | "shr", [a, .lit (.nat k)] => return some (s!"{← bitOpnd a t} >> {k % bits}", 13)
  | "shl", [a, b] => return some (s!"{← uRecv a bits}.wrapping_shl({← shiftAmt b bits})", 19)
  | "shr", [a, b] => return some (s!"{← uRecv a bits}.wrapping_shr({← shiftAmt b bits})", 19)
  | "not", [a] => return some (s!"!{← v a t 17}", 17)
  | "eq", [a, b] => return some (← cmpOp "==" t a b)
  | "lt", [a, b] => return some (← cmpOp "<" t a b)
  | "le", [a, b] => return some (← cmpOp "<=" t a b)
  | "to_nat", [a] =>
    let n ← useRt "Nat"
    if bits == 64 then return some (s!"{n}::from({← v a t})", 19)
    return some (s!"{n}::from(u64::from({← v a t}))", 19)
  | "of_nat", [a] => return some (s!"{← pl a}.to_u{bits}_wrapping()", 19)
  | _, _ => return none

/-- `sint<bits>_<op>` and the inter-width / uint-to-sint conversions: `iN`
values. `wrapping_*` for the wrap; `/` `%` are `checked_div`/`checked_rem`
with Lean's by-0 results (0 and the dividend, `min / -1` wraps to `min`);
shifts move by the amount modulo the width; `as` between integer types
truncates sign-extends for the inter-width and uint255-to-sint conversions.
`to_nat` clamps negatives to 0; `of_nat`/`of_int`/`pow`/`to_int` need `Nat`
or `Int`, which pull in the `bigint` feature (their helpers are gated there). -/
partial def sintPrim (bits : Nat) (name : String) (as : List Expr) : PM (Option (String × Nat)) := do
  let t := Ty.sint bits
  let sRecv (a : Expr) : PM String := match a with
    | .lit (.sint _ k) => return s!"{k}i{bits}"
    | _ => v a (some t) 19
  let shiftBy (b : Expr) : PM String := match b with
    | .lit (.sint _ k) => return s!"{k % (bits : Int)}u32"
    | _ => do
      let s ← v b (some t)
      return s!"({s}.rem_euclid({bits})) as u32"
  let zero := s!"0i{bits}"
  let minv := if bits == 64 then "i64::MIN" else s!"{-(2 ^ (bits - 1))}i{bits}"
  match name, as with
  | "add", [a, b] => return some (s!"{← sRecv a}.wrapping_add({← v b t})", 19)
  | "sub", [a, b] => return some (s!"{← sRecv a}.wrapping_sub({← v b t})", 19)
  | "mul", [a, b] => return some (s!"{← sRecv a}.wrapping_mul({← v b t})", 19)
  | "div", [a, b] => return some (s!"{← sRecv a}.checked_div({← v b t}).unwrap_or(if {← v b t} == 0 \{ {zero} } else \{ {minv} })", 20)
  | "mod", [a, b] =>
    -- `checked_rem` is `None` for both divisors of 0 and `min % -1` (which
    -- Lean gives as the dividend and 0)
    return some (s!"{← sRecv a}.checked_rem({← v b t}).unwrap_or(if {← v b t} == 0 \{ {← v a t} } else \{ {zero} })", 20)
  | "and", [a, b] => return some (s!"{← bitOpnd a t} & {← bitOpnd b t}", 12)
  | "or", [a, b] => return some (s!"{← bitOpnd a t} | {← bitOpnd b t}", 10)
  | "xor", [a, b] => return some (s!"{← bitOpnd a t} ^ {← bitOpnd b t}", 11)
  | "not", [a] => return some (s!"!{← v a t 17}", 17)
  | "neg", [a] => return some (s!"{← sRecv a}.wrapping_neg()", 19)
  | "abs", [a] => return some (s!"{← sRecv a}.wrapping_abs()", 19)
  | "shl", [a, b] => return some (s!"{← sRecv a}.wrapping_shl({← shiftBy b})", 19)
  | "shr", [a, b] => return some (s!"{← sRecv a}.wrapping_shr({← shiftBy b})", 19)
  | "eq", [a, b] => return some (s!"{← v a t 10} == {← v b t 10}", 9)
  | "lt", [a, b] => return some (s!"{← v a t 10} < {← v b t 10}", 9)
  | "le", [a, b] => return some (s!"{← v a t 10} <= {← v b t 10}", 9)
  | "pow", [a, b] => return some (s!"crate::rt::sint_pow{bits}({← sRecv a}, {← rf b (some .nat)})", 19)
  | "to_nat", [a] => do
    let n ← useRt "Nat"
    let x ← v a t 10
    return some (s!"if {x} < 0 \{ {n}::from(0u64) } else \{ {n}::from({x} as u64) }", 20)
  | "to_int", [a] => do
    let i ← useRt "Int"
    let x ← v a t 10
    return some (s!"{i}::from({if bits == 64 then x else s!"{x} as i64"})", 19)
  | "to_uint", [a] => return some (s!"{← v a t 19} as u{bits}", 19)
  | "of_nat", [a] => return some (s!"{← pl a}.to_i{bits}_wrapping()", 19)
  | "of_int", [a] => return some (s!"crate::rt::sint_of_int{bits}({← rf a (some .int)})", 19)
  | "of_bool", [a] => return some (s!"if {← v a (some .bool) 1} \{ 1i{bits} } else \{ 0i{bits} }", 20)
  | "of_uint", [a] => return some (s!"{← v a (some (.uint bits)) 19} as i{bits}", 19)
  | name', [a] =>
    if name'.startsWith "to_sint" then
      -- `sint<s>_to_sint<t>`: truncate to the target width `t` (in the name)
      let toBits := (name'.drop 7).toNat!
      return some (s!"{← v a (some (.sint bits)) 19} as i{toBits}", 19)
    else return none
  | _, _ => return none

/-- A shift amount as the `u32` that `wrapping_shl` takes. -/
partial def shiftAmt (b : Expr) (bits : Nat) : PM String := do
  let s ← v b (some (.uint bits))
  if bits == 32 then return s
  if bits == 64 then return s!"{← v b (some (.uint bits)) 16} as u32"
  return s!"u32::from({s})"

/-- A map's type: the expected one first (a literal's guess otherwise). -/
partial def mapTyOf (m : Expr) (exp : Option Ty) : PM (Option Ty) := do
  match exp with
  | some (.map k v) => return some (.map k v)
  | some (.tmap k v) => return some (.tmap k v)
  | _ => typeOf m

/-- A map's key and value types. -/
partial def mapKV (m : Expr) (exp : Option Ty) : PM (Option Ty × Option Ty) := do
  match ← mapTyOf m exp with
  | some (.map k v) | some (.tmap k v) => return (some k, some v)
  | _ => return (none, none)

partial def elemTy (xs : Expr) : PM (Option Ty) := do
  match ← typeOf xs with
  | some (.list t) | some (.array t) => return some t
  | _ => return none

partial def primP (op : IR.Prim) (as : List Expr) (exp : Option Ty) : PM (String × Nat) := do
  if let some (bits, name) := uintOp? op then
    if let some r ← uintPrim bits name as then return r
  -- the signed fixed-width primitives (`Common.sintOpAny?` gives both the
  -- width and the op: `sint<bits>_<op>`, `sint<s>_to_sint<t>`, and the
  -- reinterpret `uint<bits>_to_sint<bits>`)
  if let some (b, name) := Common.sintOpAny? op then
    if let some r ← sintPrim b name as then return r
  let listTy : PM (Option Ty) := match exp with
    | some (.list t) | some (.array t) => pure (some t)
    | _ => pure none
  match op, as with
  | .«&keep», [p] => useP (.prim .«&keep» [p]) .val exp
  | .nat_add, [a, b] => arith "+" 14 .nat a b
  | .nat_sub, [a, b] => arith "-" 14 .nat a b
  | .nat_mul, [a, b] => arith "*" 15 .nat a b
  | .nat_div, [a, b] => arith "/" 15 .nat a b
  | .nat_mod, [a, b] => arith "%" 15 .nat a b
  | .nat_shr, [a, b] => arith ">>" 13 .nat a b
  | .nat_land, [a, b] => arith "&" 12 .nat a b
  | .nat_xor, [a, b] => arith "^" 11 .nat a b
  | .nat_lor, [a, b] => arith "|" 10 .nat a b
  | .nat_pow, [a, b] => return (s!"{← v a Ty.nat 19}.pow({← rf b (some .nat)})", 19)
  | .nat_shl, [a, b] => arith "<<" 13 .nat a b
  | .nat_eq, [a, b] => cmpOp "==" (some .nat) a b
  | .nat_lt, [a, b] => cmpOp "<" (some .nat) a b
  | .nat_le, [a, b] => cmpOp "<=" (some .nat) a b
  | .nat_max, [a, b] => return (s!"{← v a Ty.nat 19}.max({← v b Ty.nat})", 19)
  | .nat_min, [a, b] => return (s!"{← v a Ty.nat 19}.min({← v b Ty.nat})", 19)
  | .nat_repr, [n] | .int_repr, [n] => return (s!"{← pl n}.to_string()", 19)
  | .string_intercalate, [sep, xs] => do
    let _ ← useRt "self"
    return (s!"rt::str_intercalate({← rf sep}, {← rf xs})", 19)
  | .int_add, [a, b] => arith "+" 14 .int a b
  | .int_sub, [a, b] => arith "-" 14 .int a b
  | .int_mul, [a, b] => arith "*" 15 .int a b
  | .int_div, [a, b] => arith "/" 15 .int a b
  | .int_mod, [a, b] => arith "%" 15 .int a b
  | .int_eq, [a, b] => cmpOp "==" (some .int) a b
  | .int_lt, [a, b] => cmpOp "<" (some .int) a b
  | .int_le, [a, b] => cmpOp "<=" (some .int) a b
  | .int_neg, [.prim .int_of_nat [.lit (.nat n)]] =>
    if n < 2 ^ 63 then return (s!"{← useRt "Int"}::from(-{n})", 19)
    return (s!"-{← v (.prim .int_of_nat [.lit (.nat n)]) Ty.int 17}", 17)
  | .int_neg, [a] =>
    -- `-(-a)`, not `--a` (clippy's `double_neg`)
    let s ← useE a .opnd Ty.int 17
    return (s!"-{if s.startsWith "-" then s!"({s})" else s}", 17)
  | .int_of_nat, [a] => return (s!"{← useRt "Int"}::from({← v a Ty.nat})", 19)
  | .int_to_nat, [a] => return (s!"{← pl a}.to_nat()", 19)
  | .int_nat_abs, [a] => return (s!"{← pl a}.nat_abs()", 19)
  | (IR.Prim.float .add), [a, b] => do
    let _ ← useRt "self"
    return (s!"rt::float_add({← v a Ty.float}, {← v b Ty.float})", 19)
  | (IR.Prim.float .sub), [a, b] => do
    let _ ← useRt "self"
    return (s!"rt::float_sub({← v a Ty.float}, {← v b Ty.float})", 19)
  | (IR.Prim.float .mul), [a, b] => do
    let _ ← useRt "self"
    return (s!"rt::float_mul({← v a Ty.float}, {← v b Ty.float})", 19)
  | (IR.Prim.float .div), [a, b] => do
    let _ ← useRt "self"
    return (s!"rt::float_div({← v a Ty.float}, {← v b Ty.float})", 19)
  | (IR.Prim.float .eq), [a, b] => cmpOp "==" (some .float) a b
  | (IR.Prim.float .lt), [a, b] => cmpOp "<" (some .float) a b
  | (IR.Prim.float .le), [a, b] => cmpOp "<=" (some .float) a b
  | (IR.Prim.float .neg), [a] => do
    let _ ← useRt "self"
    return (s!"rt::float_neg({← v a Ty.float})", 19)
  -- a NaN result must be Lean's one canonical NaN: the host's methods would
  -- keep a NaN operand's payload on some platforms (Lean's all give 0x7ff8…)
  | (IR.Prim.float .floor), [a] => do
    let _ ← useRt "self"
    return (s!"rt::float_floor({← v a Ty.float})", 19)
  | (IR.Prim.float .ceil), [a] => do
    let _ ← useRt "self"
    return (s!"rt::float_ceil({← v a Ty.float})", 19)
  | (IR.Prim.float .round), [a] => do
    let _ ← useRt "self"
    return (s!"rt::float_round({← v a Ty.float})", 19)
  | (IR.Prim.float .abs), [a] => do
    let _ ← useRt "self"
    return (s!"rt::float_abs({← v a Ty.float})", 19)
  | (IR.Prim.float .sqrt), [a] => do
    let _ ← useRt "self"
    return (s!"rt::float_sqrt({← v a Ty.float})", 19)
  | (IR.Prim.float .min), [a, b] => do
    let _ ← useRt "self"
    return (s!"rt::float_min({← v a Ty.float}, {← v b Ty.float})", 19)
  | (IR.Prim.float .max), [a, b] => do
    let _ ← useRt "self"
    return (s!"rt::float_max({← v a Ty.float}, {← v b Ty.float})", 19)
  | (IR.Prim.float .is_nan), [a] => return (s!"{← v a Ty.float}.is_nan()", 19)
  | (IR.Prim.float .is_inf), [a] => return (s!"{← v a Ty.float}.is_infinite()", 19)
  | (IR.Prim.float .is_finite), [a] => return (s!"{← v a Ty.float}.is_finite()", 19)
  | (IR.Prim.float .pow), [a, b] => do
    let _ ← useRt "self"
    return (s!"rt::float_pow({← v a Ty.float}, {← v b Ty.float})", 19)
  | (IR.Prim.float .to_string), [a] => do
    let _ ← useRt "self"
    return (s!"rt::float_to_string({← v a Ty.float})", 19)
  | (IR.Prim.float .to_bits), [a] => return (s!"{← v a Ty.float}.to_bits()", 19)
  | (IR.Prim.float .of_bits), [a] => do
    let _ ← useRt "self"
    return (s!"rt::float_of_bits({← v a (some (.uint 64))})", 19)
  | (IR.Prim.float .of_nat), [n] => do
    let _ ← useRt "self"
    return (s!"rt::float_of_nat({← v n Ty.nat})", 19)
  | (IR.Prim.float .of_int), [n] => do
    let _ ← useRt "self"
    return (s!"rt::float_of_int({← v n Ty.int})", 19)
  | (IR.Prim.float .from_uint64), [n] => return (s!"{← v n (some (.uint 64))} as f64", 19)
  | (IR.Prim.float .from_uint32), [n] => return (s!"{← v n (some (.uint 32))} as f64", 19)
  | (IR.Prim.float .from_uint16), [n] => return (s!"{← v n (some (.uint 16))} as f64", 19)
  | (IR.Prim.float .from_uint8), [n] => return (s!"{← v n (some (.uint 8))} as f64", 19)
  | (IR.Prim.float .to_uint64), [x] => return (s!"{← v x Ty.float} as u64", 19)
  | (IR.Prim.float .to_uint32), [x] => return (s!"{← v x Ty.float} as u32", 19)
  | (IR.Prim.float .to_uint16), [x] => return (s!"{← v x Ty.float} as u16", 19)
  | (IR.Prim.float .to_uint8), [x] => return (s!"{← v x Ty.float} as u8", 19)
  | (IR.Prim.float .to_int8), [x] => return (s!"{← v x Ty.float} as i8", 19)
  | (IR.Prim.float .to_int16), [x] => return (s!"{← v x Ty.float} as i16", 19)
  | (IR.Prim.float .to_int32), [x] => return (s!"{← v x Ty.float} as i32", 19)
  | (IR.Prim.float .to_int64), [x] => return (s!"{← v x Ty.float} as i64", 19)
  | (IR.Prim.float .from_int8), [n] => return (s!"crate::rt::float_from_int8({← v n (some (.sint 8))})", 19)
  | (IR.Prim.float .from_int16), [n] => return (s!"crate::rt::float_from_int16({← v n (some (.sint 16))})", 19)
  | (IR.Prim.float .from_int32), [n] => return (s!"crate::rt::float_from_int32({← v n (some (.sint 32))})", 19)
  | (IR.Prim.float .from_int64), [n] => return (s!"crate::rt::float_from_int64({← v n (some (.sint 64))})", 19)
  | (IR.Prim.float .of_scientific), [m, s, e] => do
    let _ ← useRt "self"
    return (s!"rt::float_of_scientific(&{← v m Ty.nat}, {← v s Ty.bool}, &{← v e Ty.nat})", 19)
  | .string_append, [a, b] =>
    let r ← match b with
      | .lit (.str s) => pure (strLit s)
      | _ => useE b .ref (some .string) 15
    return (s!"{← v a Ty.string 14} + {r}", 14)
  -- clippy's `comparison_to_empty`
  | .string_eq, [a, .lit (.str "")] | .string_eq, [.lit (.str ""), a] =>
    return (s!"{← pl a}.is_empty()", 19)
  | .string_eq, [a, b] => cmpOp "==" (some .string) a b
  | .string_lt, [a, b] => cmpOp "<" (some .string) a b
  | .char_eq, [a, b] => cmpOp "==" (some .char) a b
  | .char_lt, [a, b] => cmpOp "<" (some .char) a b
  | .char_le, [a, b] => cmpOp "<=" (some .char) a b
  | .char_of_nat, [n] => do
    let _ ← useRt "self"
    return (s!"rt::char_of_nat({← rf n})", 19)
  | .char_to_nat, [c] => return (s!"{← useRt "Nat"}::from(u64::from({← v c Ty.char}))", 19)
  | .char_val, [c] => return (s!"u32::from({← v c Ty.char})", 19)
  | .string_to_list, [s] => do
    let _ ← useRt "self"
    return (s!"rt::str_chars({← rf s})", 19)
  | .string_to_utf8, [s] => do
    let _ ← useRt "self"
    return (s!"rt::str_utf8({← rf s})", 19)
  | .string_of_list, [cs] => return (s!"{← pl cs}.iter().collect::<String>()", 19)
  | .string_push, [s, c] => do
    let _ ← useRt "self"
    return (s!"rt::str_push({← v s Ty.string}, {← v c Ty.char})", 19)
  | .string_singleton, [c] => return (s!"{← v c Ty.char 19}.to_string()", 19)
  | .panic, [m, d] => do
    let _ ← useRt "self"
    return (s!"rt::panic({← rf m}, {← v d exp})", 19)
  | .panic_unless, [c, m, d] => do
    let _ ← useRt "self"
    return (s!"rt::panic_unless({← v c Ty.bool}, {← rf m}, {← v d exp})", 19)
  | .string_split_on, [s, sep] => do
    let _ ← useRt "self"
    return (s!"rt::str_split_on({← rf s}, {← rf sep})", 19)
  | .string_contains, [s, p] => do
    let _ ← useRt "self"
    return (s!"rt::str_contains({← rf s}, {← rf p})", 19)
  | .string_utf8_size, [s] => do
    let _ ← useRt "self"
    return (s!"rt::str_utf8_size({← rf s})", 19)
  | .string_get, [s, p] => do
    let _ ← useRt "self"
    return (s!"rt::str_get({← rf s}, {← rf p Ty.nat})", 19)
  | .string_is_valid, [s, p] => do
    let _ ← useRt "self"
    return (s!"rt::str_is_valid({← rf s}, {← rf p Ty.nat})", 19)
  | .string_prev, [s, p] => do
    let _ ← useRt "self"
    return (s!"rt::str_prev({← rf s}, {← rf p Ty.nat})", 19)
  | .string_extract, [s, b, e] => do
    let _ ← useRt "self"
    return (s!"rt::str_extract({← rf s}, {← rf b Ty.nat}, {← rf e Ty.nat})", 19)
  | .string_find, [s, p, q] | .string_rev_find, [s, p, q] => do
    let _ ← useRt "self"
    let f := if op == .string_find then "str_find" else "str_rev_find"
    let g ← fnArg p
    let g := if g.startsWith "&" then g else "&" ++ g
    return (s!"rt::{f}({← rf s}, {g}, {← rf q Ty.nat})", 19)
  | .string_find_str, [s, p, q] => do
    let _ ← useRt "self"
    return (s!"rt::str_find_str({← rf s}, {← rf p}, {← rf q Ty.nat})", 19)
  | .string_replace, [s, p, r] => do
    let _ ← useRt "self"
    return (s!"rt::str_replace({← rf s}, {← rf p}, {← rf r})", 19)
  | .string_length, [s] => do
    let _ ← useRt "self"
    return (s!"rt::str_length({← rf s})", 19)
  | .bool_and, [a, b] => return (s!"{← v a Ty.bool 8} && {← v b Ty.bool 9}", 8)
  | .bool_or, [a, b] => return (s!"{← v a Ty.bool 7} || {← v b Ty.bool 8}", 7)
  | .bool_eq, [a, b] => cmpOp "==" (some .bool) a b
  | .enum_eq, [a, b] => cmpOp "==" none a b
  | .bool_not, [.prim eq [a, b]] =>
    match eq with
    | .nat_eq => cmpOp "!=" (some .nat) a b
    | .int_eq => cmpOp "!=" (some .int) a b
    | .string_eq =>
      match a, b with
      | e, .lit (.str "") | .lit (.str ""), e => return (s!"!{← pl e}.is_empty()", 17)
      | _, _ => cmpOp "!=" (some .string) a b
    | .char_eq => cmpOp "!=" (some .char) a b
    | .bool_eq => cmpOp "!=" (some .bool) a b
    | .enum_eq => cmpOp "!=" none a b
    | _ => return (s!"!{← v (.prim eq [a, b]) Ty.bool 17}", 17)
  | .bool_not, [a] => return (s!"!{← v a Ty.bool 17}", 17)
  | .index_zero, [] => return ("0", 20)
  | .index_add, [i, k] => return (s!"{← v i Ty.index 14} + {← v k Ty.index 15}", 14)
  | .index_lt, [i, k] => return (s!"{← v i Ty.index 10} < {← v k Ty.index 10}", 9)
  | .list_done, [xs, i] => return (s!"{← v i Ty.index 10} >= {← pl xs}.len()", 9)
  | .list_at, [xs, i] =>
    let s := s!"{← pl xs}[{← v i Ty.index 0}]"
    let copy ← match ← elemTy xs with
      | some t => isCopy t
      | none => pure false
    return (if copy then s else s!"{s}.clone()", 19)
  | .list_drop, [xs, i] => return (s!"{← recv xs}.skip({← v i Ty.index})", 19)
  | .list_nil, [] | .array_empty, _ => return (s!"{← useRt "List"}::new()", 19)
  | .list_cons, [h, t] =>
    -- the expected type first: the tail's own type may be a literal's guess
    -- (`[1, 2] : List UInt8`)
    let et ← match ← listTy with
      | some et => pure (some et)
      | none => match ← typeOf t with
        | some (.list et) => pure (some et)
        | _ => pure none
    -- `cons(head: T, tail: List<T>)` takes `T` from the head: a closure
    -- must be cast to `Arc<dyn Fn>` there (no coercion to the tail's type)
    let h ← match h with
      | .prim .«&lam» [.lit (.str pre), .lambda ps r b] => do
        let (s, p) ← arcLambda ps r b pre true
        pure (paren p 1 s)
      | _ => elemStr h et
    return (s!"{← useRt "List"}::cons({h}, {← v t (et.map .list)})", 19)
  | .array_push, [a, x] =>
    let et ← match ← listTy with
      | some et => pure (some et)
      | none => elemTy a
    return (s!"{← v a (et.map .array) 19}.push({← elemStr x et})", 19)
  | .n53_add, [x, y] => return (s!"{← useRt "add_n53"}({← v x (Ty.bounded false) 0}, {← v y (Ty.bounded false) 0})", 19)
  | .n53_sub, [x, y] => return (s!"{← useRt "sub_n53"}({← v x (Ty.bounded false) 0}, {← v y (Ty.bounded false) 0})", 19)
  | .n53_mul, [x, y] => return (s!"{← useRt "mul_n53"}({← v x (Ty.bounded false) 0}, {← v y (Ty.bounded false) 0})", 19)
  | .n53_div, [x, y] => return (s!"{← useRt "div_n53"}({← v x (Ty.bounded false) 0}, {← v y (Ty.bounded false) 0})", 19)
  | .n53_mod, [x, y] => return (s!"{← useRt "mod_n53"}({← v x (Ty.bounded false) 0}, {← v y (Ty.bounded false) 0})", 19)
  | .i53_add, [x, y] => return (s!"{← useRt "add_i53"}({← v x (Ty.bounded true) 0}, {← v y (Ty.bounded true) 0})", 19)
  | .i53_sub, [x, y] => return (s!"{← useRt "sub_i53"}({← v x (Ty.bounded true) 0}, {← v y (Ty.bounded true) 0})", 19)
  | .i53_mul, [x, y] => return (s!"{← useRt "mul_i53"}({← v x (Ty.bounded true) 0}, {← v y (Ty.bounded true) 0})", 19)
  | .i53_div, [x, y] => return (s!"{← useRt "div_i53"}({← v x (Ty.bounded true) 0}, {← v y (Ty.bounded true) 0})", 19)
  | .i53_mod, [x, y] => return (s!"{← useRt "mod_i53"}({← v x (Ty.bounded true) 0}, {← v y (Ty.bounded true) 0})", 19)
  | .n53_lit, [.lit (.nat k)] => return (s!"{k}u64", 20)
  | .i53_lit, [.lit (.nat k)] => return (s!"{k}i64", 20)
  | .n53_of_nat, [x] => return (s!"{← useRt (IR.Prim.name .n53_of_nat)}(&{← pl x})", 19)
  | .i53_of_int, [x] => return (s!"{← useRt (IR.Prim.name .i53_of_int)}(&{← pl x})", 19)
  | .i53_of_nat, [x] => return (s!"{← useRt (IR.Prim.name .i53_of_int)}(&{← useRt "Int"}::from({← v x Ty.nat 0}))", 19)
  | .n53_to_nat, [x] => return (s!"{← useRt "Nat"}::from({← v x (Ty.bounded false) 0})", 19)
  | .i53_to_int, [x] => return (s!"{← useRt "Int"}::from({← v x (Ty.bounded true) 0})", 19)
  | .n53_to_i53, [x] => return (s!"{← useRt (IR.Prim.name .n53_to_i53)}({← v x (Ty.bounded false) 0})", 19)
  | .i53_to_n53, [x] => return (s!"{← useRt (IR.Prim.name .i53_to_n53)}({← v x (Ty.bounded true) 0})", 19)
  | .n53_min, [x, y] | .i53_min, [x, y] => return (s!"{← v x (Ty.bounded false) 19}.min({← v y (Ty.bounded false) 0})", 19)
  | .n53_max, [x, y] | .i53_max, [x, y] => return (s!"{← v x (Ty.bounded false) 19}.max({← v y (Ty.bounded false) 0})", 19)
  | .i53_neg, [x] => return (s!"{← useRt "neg_i53"}({← v x (Ty.bounded true) 0})", 19)
  | .n53_eq, [x, y] | .i53_eq, [x, y] => cmpOp "==" none x y
  | .n53_lt, [x, y] | .i53_lt, [x, y] => cmpOp "<" none x y
  | .n53_le, [x, y] | .i53_le, [x, y] => cmpOp "<=" none x y
  | .stack_new, [] => return (s!"{← useRt "List"}::new()", 19)
  | .stack_push, [a, x] => return (s!"{← recv a}.push({← argStr x (← elemTy a)})", 19)
  | .stack_top, [a] => return (s!"{← pl a}.last().unwrap()", 19)
  | .stack_take, [a] => return (s!"{← pl a}.take_last()", 19)
  | .stack_pop, [a] => return (s!"{← recv a}.pop()", 19)
  | .list_append, [a, b] => return (s!"{← recv a}.append({← v b})", 19)
  | .array_to_list_aux, [xs, acc] => return (s!"{← recv acc}.append({← v xs})", 19)
  | .array_to_list, [xs] => useP xs .val exp
  | .list_reverse, [xs] => return (s!"{← recv xs}.reverse()", 19)
  -- an empty literal's element type cannot be inferred from `.length()`
  | .list_length, [.prim .list_nil []] | .array_size, [.prim .array_empty _] =>
    return (← v (.lit (.nat 0)) (some .nat), 19)
  | .list_is_empty, [.prim .list_nil []] | .list_is_empty, [.prim .array_empty _] => return ("true", 20)
  | .list_length, [xs] | .array_size, [xs] => return (s!"{← pl xs}.length()", 19)
  | .list_is_empty, [xs] => return (s!"{← pl xs}.is_empty()", 19)
  | .list_head, [xs] => return (s!"{← pl xs}.head()", 19)
  | .list_last, [xs] => return (s!"{← pl xs}.last()", 19)
  | .list_head_d, [xs, d] => return (s!"{← pl xs}.head_d({← v d (← elemTy xs)})", 19)
  | .list_sum, [xs] => return (s!"{← pl xs}.sum()", 19)
  | .list_contains, [xs, x] => return (s!"{← pl xs}.contains({← rf x (← elemTy xs)})", 19)
  | .list_foldl, [f, init, xs] => return (s!"{← recv xs}.fold({← v init exp}, {← fnArg f})", 19)
  | .list_map, [f, xs] => do
    -- the list's elements are the function's parameter (`[1, 2].map (· + 1)`
    -- at `UInt8`)
    let pt ← match f with
      | .prim .«&lam» [_, .lambda ((_, t) :: _) _ _] | .lambda ((_, t) :: _) _ _ => pure (some t)
      | _ => match ← typeOf f with
        | some (.fn (t :: _) _) => pure (some t)
        | _ => pure none
    return (s!"{← v xs (pt.map .list) 19}.map({← fnArg f})", 19)
  | .list_filter, [p, xs] => return (s!"{← recv xs}.filter({← fnArg p true})", 19)
  | .list_filter_map, [f, xs] => return (s!"{← recv xs}.filter_map({← fnArg f})", 19)
  | .list_any, [xs, p] => return (s!"{← pl xs}.any({← fnArg p true})", 19)
  | .list_all, [xs, p] => return (s!"{← pl xs}.all({← fnArg p true})", 19)
  | .list_find, [p, xs] => return (s!"{← pl xs}.find({← fnArg p true})", 19)
  | .list_partition, [p, xs] => return (s!"{← recv xs}.partition({← fnArg p true})", 19)
  | .list_zip, [xs, ys] => return (s!"{← recv xs}.zip({← v ys})", 19)
  | .list_zip_with, [f, xs, ys] => return (s!"{← recv xs}.zip_with({← v ys}, {← fnArg f})", 19)
  | .list_foldr, [f, init, xs] => return (s!"{← recv xs}.foldr({← v init exp}, {← fnArg f})", 19)
  | .list_map_idx, [f, xs] => return (s!"{← recv xs}.map_idx({← fnArg f})", 19)
  | .list_zip_idx, [xs, k] => return (s!"{← recv xs}.zip_idx({← rf k (some .nat)})", 19)
  | .list_take, [n, xs] => return (s!"{← recv xs}.take({← rf n Ty.nat})", 19)
  | .list_dropn, [n, xs] => return (s!"{← recv xs}.drop({← rf n Ty.nat})", 19)
  | .list_erase_idx, [xs, i] => return (s!"{← recv xs}.erase_idx({← rf i Ty.nat})", 19)
  | .list_range, [n] => return (s!"{← useRt "List"}::range({← rf n Ty.nat})", 19)
  | .list_replicate, [n, a] => return (s!"{← useRt "List"}::replicate({← rf n Ty.nat}, {← v a})", 19)
  | .list_merge_sort, [xs, le] => return (s!"{← recv xs}.merge_sort({← fnArg le})", 19)
  | .array_set, [xs, i, x] =>
    return (s!"{← recv xs}.set({← rf i Ty.nat}, {← argStr x (← elemTy xs)})", 19)
  | .array_get, [xs, i] => return (s!"{← pl xs}.at({← rf i Ty.nat})", 19)
  | .array_get_d, [xs, i, d] => return (s!"{← pl xs}.get_d({← rf i Ty.nat}, {← v d (← elemTy xs)})", 19)
  | .array_modify, [xs, i, f] => return (s!"{← recv xs}.modify({← rf i Ty.nat}, {← fnArg f})", 19)
  | .array_erase_idx_bang, [xs, i] => return (s!"{← recv xs}.erase_idx_bang({← rf i Ty.nat})", 19)
  | .array_extract, [xs, a, b] =>
    return (s!"{← recv xs}.extract({← rf a Ty.nat}, {← rf b Ty.nat})", 19)
  | .array_foldl, [f, init, xs, a, b] =>
    return (s!"{← recv xs}.fold_range({← v init exp}, {← fnArg f}, {← rf a Ty.nat}, {← rf b Ty.nat})", 19)
  | .array_any, [xs, f, a, b] =>
    return (s!"{← pl xs}.any_range({← fnArg f true}, {← rf a Ty.nat}, {← rf b Ty.nat})", 19)
  | .array_all, [xs, f, a, b] =>
    return (s!"{← pl xs}.all_range({← fnArg f true}, {← rf a Ty.nat}, {← rf b Ty.nat})", 19)
  | .array_filter, [f, xs, a, b] =>
    return (s!"{← recv xs}.filter_range({← fnArg f true}, {← rf a Ty.nat}, {← rf b Ty.nat})", 19)
  | .option_none, [] => return ("None", 20)
  | .option_some, [x] =>
    let it := match exp with | some (.option t) => some t | _ => none
    return (s!"Some({← argStr x it})", 19)
  | .option_map, [f, o] =>
    -- `Option::map` is generic over `FnOnce`: lend a shared closure with
    -- `as_ref` (clippy reads `&*f` as a needless borrow)
    -- `.map(|x| x)` is the option itself (clippy's `map_identity`)
    if isIdLam f then return (← recv o, 19)
    let g ← fnArg f
    let g := if g.startsWith "&*" then s!"{(g.drop 2).toString}.as_ref()" else g
    return (s!"{← recv o}.map({g})", 19)
  | .«&try», [o] => return (s!"{← v o}?", 19)
  | .option_get_d, [o, d] => do
    let et ← match ← typeOf o with
      | some (.option t) => pure (some t)
      | _ => pure exp
    return (← unwrapOr (← recv o) (← v d et), 19)
  | .option_is_some, [o] => return (s!"{← pl o}.is_some()", 19)
  | .option_is_none, [o] => return (s!"{← pl o}.is_none()", 19)
  | .prod_mk, [a, b] =>
    let (ta, tb) := match exp with | some (.prod a b) => (some a, some b) | _ => (none, none)
    let ind := (← read).ind
    let (sa, sb) ← withReader ({ · with ind := ind + 1 }) do pure (← argStr a ta, ← argStr b tb)
    let one := s!"({sa}, {sb})"
    -- long tuples (`(state, messages)`) one element per line
    if (padOf ind).length + one.length <= 100 then return (one, 20)
    let pad1 := padOf (ind + 1)
    return (s!"(\n{pad1}{sa},\n{pad1}{sb},\n{padOf ind})", 20)
  | .prod_fst, [p] => return (s!"{← recv p}.0", 19)
  | .prod_snd, [p] => return (s!"{← recv p}.1", 19)
  | .except_ok, [x] =>
    let t := match exp with | some (.except _ a) => some a | _ => none
    return (s!"Ok({← argStr x t})", 19)
  | .except_error, [x] =>
    let t := match exp with | some (.except e _) => some e | _ => none
    return (s!"Err({← argStr x t})", 19)
  | .map_empty, [] => return (s!"{← useRt "Map"}::new()", 19)
  | .map_insert, [m, k, x] => do
    let (kt, vt) ← mapKV m exp
    return (s!"{← v m (← mapTyOf m exp) 19}.insert({← v k kt}, {← v x vt})", 19)
  | .map_insert_if_new, [m, k, x] => do
    let (kt, vt) ← mapKV m exp
    return (s!"{← v m (← mapTyOf m exp) 19}.insert_if_new({← v k kt}, {← v x vt})", 19)
  | .map_get, [m, k] => return (s!"{← pl m}.get_opt({← rf k})", 19)
  | .map_get_present, [m, k] => return (s!"{← pl m}.at({← rf k})", 19)
  | .map_get_d, [m, k, d] => do
    let (kt, vt) ← mapKV m none
    return (s!"{← pl m}.get_d({← rf k kt}, {← v d vt})", 19)
  | .map_contains, [m, k] => return (s!"{← pl m}.contains_key({← rf k})", 19)
  | .map_erase, [m, k] => return (s!"{← recv m}.erase({← rf k})", 19)
  | .map_size, [m] => return (s!"{← pl m}.size()", 19)
  | .map_is_empty, [m] => return (s!"{← pl m}.is_empty()", 19)
  | .map_alter, [m, k, f] => return (s!"{← recv m}.alter({← v k}, {← fnArg f})", 19)
  | .map_modify, [m, k, f] => return (s!"{← recv m}.modify({← v k}, {← fnArg f})", 19)
  | .map_union, [a, b] => return (s!"{← recv a}.union({← rf b})", 19)
  | .map_inter, [a, b] => return (s!"{← recv a}.inter({← rf b})", 19)
  | .map_diff, [a, b] => return (s!"{← recv a}.diff({← rf b})", 19)
  | .map_filter, [f, m] => return (s!"{← recv m}.filter({← fnArg f true})", 19)
  | .map_all, [m, f] => return (s!"{← pl m}.all({← fnArg f true})", 19)
  | .map_any, [m, f] => return (s!"{← pl m}.any({← fnArg f true})", 19)
  | .map_of_list, [xs] => return (s!"{← useRt "Map"}::new().insert_many({← v xs})", 19)
  | .map_insert_many, [m, xs] => return (s!"{← recv m}.insert_many({← v xs})", 19)
  | .set_filter, [f, m] => return (s!"{← recv m}.set_filter({← fnArg f true})", 19)
  | .set_all, [m, f] => return (s!"{← pl m}.set_all({← fnArg f true})", 19)
  | .set_any, [m, f] => return (s!"{← pl m}.set_any({← fnArg f true})", 19)
  | .set_of_list, [xs] => return (s!"{← useRt "Map"}::new().set_insert_many({← v xs})", 19)
  | .set_insert_many, [m, xs] => return (s!"{← recv m}.set_insert_many({← v xs})", 19)
  | .set_eq, [a, b] => return (s!"{← pl a 10} == {← pl b 10}", 9)
  | .map_keys, [m] => return (s!"{← pl m}.key_list()", 19)
  | .map_to_list, [m] => return (s!"{← pl m}.to_list()", 19)
  | .map_values, [m] => return (s!"{← pl m}.value_list()", 19)
  -- ordered maps (`Std.TreeMap`, `Std.TreeSet`; docs/design.md §3.3.1): a persistent AVL tree
  | (IR.Prim.tmap .empty), [_] => return (s!"{← useRt "TreeMap"}::new()", 19)
  | (IR.Prim.tmap .insert), [m, k, x] => do
    let (kt, vt) ← mapKV m exp
    return (s!"{← v m (← mapTyOf m exp) 19}.insert({← v k kt}, {← v x vt})", 19)
  | (IR.Prim.tmap .erase), [m, k] => return (s!"{← recv m}.erase({← rf k})", 19)
  | (IR.Prim.tmap .get), [m, k] => return (s!"{← pl m}.get_opt({← rf k})", 19)
  | (IR.Prim.tmap .get_d), [m, k, d] => do
    let (kt, vt) ← mapKV m none
    return (s!"{← pl m}.get_d({← rf k kt}, {← v d vt})", 19)
  | (IR.Prim.tmap .contains), [m, k] => return (s!"{← pl m}.contains_key({← rf k})", 19)
  | (IR.Prim.tmap .size), [m] => return (s!"{← pl m}.size()", 19)
  | (IR.Prim.tmap .is_empty), [m] => return (s!"{← pl m}.is_empty()", 19)
  | (IR.Prim.tmap .to_list), [m] => return (s!"{← pl m}.to_list()", 19)
  | (IR.Prim.tmap .keys), [m] => return (s!"{← pl m}.key_list()", 19)
  | (IR.Prim.tmap .values), [m] => return (s!"{← pl m}.value_list()", 19)
  | (IR.Prim.tmap .min_key), [m] => return (s!"{← pl m}.min_key()", 19)
  | (IR.Prim.tmap .max_key), [m] => return (s!"{← pl m}.max_key()", 19)
  | (IR.Prim.tmap .foldl), [f, init, m] => return (s!"{← pl m}.foldl({← v init}, {← fnArg f})", 19)
  | (IR.Prim.tmap .set_foldl), [f, init, m] => return (s!"{← pl m}.foldl_keys({← v init}, {← fnArg f})", 19)
  | (IR.Prim.tmap .filter), [f, m] => return (s!"{← recv m}.filter({← fnArg f true})", 19)
  | (IR.Prim.tmap .set_filter), [f, m] => return (s!"{← recv m}.filter_keys({← fnArg f true})", 19)
  | (IR.Prim.tmap .all), [m, f] => return (s!"{← pl m}.all({← fnArg f true})", 19)
  | (IR.Prim.tmap .any), [m, f] => return (s!"{← pl m}.any({← fnArg f true})", 19)
  | (IR.Prim.tmap .set_all), [m, f] => return (s!"{← pl m}.all_keys({← fnArg f true})", 19)
  | (IR.Prim.tmap .set_any), [m, f] => return (s!"{← pl m}.any_keys({← fnArg f true})", 19)
  | (IR.Prim.tmap .of_list), [_, xs] => return (s!"{← useRt "TreeMap"}::of_list({← v xs})", 19)
  | (IR.Prim.tmap .set_of_list), [_, xs] => return (s!"{← useRt "TreeMap"}::of_keys({← v xs})", 19)
  | op, _ => return (s!"compile_error!(\"leanto: no Rust mapping for {op}\")", 19)

-- Statements

/-- `match o { None => return None, Some(x) => … }` as `let x = o?; …`: the
`None` arm leaves the function, so the `Some` arm's body (and what follows the
match) runs after the `?`. -/
partial def optTry : List Stmt → List Stmt
  | [] => []
  | st@(.match_ d (.option et) arms dflt) :: rest =>
    let arm (c : String) : List (String × String) × List Stmt :=
      match arms.find? (fun | .mk n _ _ => n == c) with
      | some (.mk _ bs b) => (bs, b)
      | none => ([], dflt.getD [.unreachable_])
    let (sbs, someB) := arm "some"
    let used := countBlock none {} someB
    match arm "none", sbs.filter (used.contains ·.2) with
    | (_, [.return_ (.prim .option_none [])]), [(_, l)] =>
      optTry (.let_ l et (.prim .«&try» [d]) :: someB ++ rest)
    | _, _ => st :: optTry rest
  | st :: rest => st :: optTry rest

/-- Print a block. In `.tail`/`.value` mode, its last statement is its value. -/
partial def block (b : List Stmt) (ind : Nat) (mode : BMode) : PM String := do
  let b := optTry b
  -- `let x = e; x` at the end of a block is `e`
  let b : List Stmt := match mode, (b.reverse : List Stmt) with
    | .tail, Stmt.return_ (.var x) :: Stmt.let_ y _ e :: rest =>
      if x == y then (Stmt.return_ e :: rest).reverse else b
    | .value [_], Stmt.assign [(t2, .var x)] :: Stmt.let_ y _ e :: rest =>
      if x == y then (Stmt.assign [(t2, e)] :: rest).reverse else b
    | _, _ => b
  -- join point variables initialised by the statement that assigns them
  let arr := b.toArray
  let mut inits : Std.HashMap Nat (List String) := {}
  let mut skip : Std.HashSet Nat := {}
  for i in [0:arr.size] do
    let Stmt.declare n _ := (arr[i]! : Stmt) | continue
    if skip.contains i then continue
    let mut j := i + 1
    while j < arr.size && !(assignTargets [arr[j]!]).contains n do
      j := j + 1
    if j >= arr.size || inits.contains j then continue
    let some (some ts) := termB [arr[j]!] | continue
    if !ts.contains n then continue
    -- every target declared here, before `j`, and not assigned after it
    let decls := (List.range j).filter fun k => match arr[k]! with
      | .declare m _ => ts.contains m
      | _ => false
    if decls.length != ts.length then continue
    if !(assignTargets (arr.toList.drop (j + 1))).toList.all (!ts.contains ·) then continue
    inits := inits.insert j ts
    for k in decls do skip := skip.insert k
  let mut out := ""
  let n := arr.size
  for i in [0:n] do
    if skip.contains i then continue
    let s := arr[i]!
    let m := if i + 1 == n then mode else .stmt
    match inits[i]? with
    | some ts =>
      let pad := padOf ind
      let ids ← ts.mapM fun x => localId x
      let pat := match ids with | [x] => x | _ => s!"({", ".intercalate ids})"
      out := out ++ s!"{pad}let {pat} = {← stmtExpr s ind (.value ts)};\n"
    | none =>
      let mutable := match s with
        | .declare n _ => (loopAssigned (arr.toList.drop (i + 1))).contains n
        | _ => false
      out := out ++ (← stmt s ind m mutable)
  return out

/-- The value of an `assign` in `.value` mode. -/
partial def assignValue (ts : List (String × Expr)) : PM String := do
  let env := (← read).env
  let vs ← ts.mapM fun (n, e) => v e env[n]? 0
  return match vs with | [x] => x | _ => s!"({", ".intercalate vs})"

partial def stmt (s : Stmt) (ind : Nat) (m : BMode) (mutable : Bool := false) : PM String :=
    withReader ({ · with ind }) do
  let pad := padOf ind
  match s with
  | .let_ n t e =>
    let id ← localId n
    if (← read).localFns.contains n then
      match e with
      | .prim .«&lam» [_, .lambda ps r b] | .lambda ps r b =>
        let params ← ps.mapM fun (p, t) => do pure s!"{← paramName p b}: {← ty t}"
        return s!"{pad}let {id} = |{", ".intercalate params}| {← lambdaBody r b};\n"
      | _ => pure ()
    -- a function value: `Arc<dyn Fn>`, not `Arc<{closure}>`, so that it has
    -- one type wherever it goes, and passing it on as `&*f` is a borrow the
    -- callee needs (of a closure that is `Copy`, clippy's
    -- needless_borrows_for_generic_args)
    match e with
    | .prim .«&lam» [.lit (.str pre), .lambda ps r b] =>
      return s!"{pad}let {id} = {(← arcLambda ps r b pre true).1};\n"
    | .lambda ps r b => return s!"{pad}let {id} = {(← arcLambda ps r b "" true).1};\n"
    | _ => pure ()
    let annot ← if needsAnnot e then (do pure s!": {← ty t}") else pure ""
    return s!"{pad}let {id}{annot} = {← argStr e t};\n"
  | .declare n t => return s!"{pad}let {if mutable then "mut " else ""}{← localId n}: {← ty t};\n"
  | .var_ n t e =>
    let annot ← if needsAnnot e then (do pure s!": {← ty t}") else pure ""
    return s!"{pad}let mut {← localId n}{annot} = {← v e t 0};\n"
  | .assign ts =>
    if let .value tgs := m then
      if ts.map (·.1) == tgs then return s!"{pad}{← assignValue ts}\n"
    let env := (← read).env
    match ts with
    | [(n, .prim .index_add [i, k])] =>
      if (match unkeep i with | .var x => x == n | _ => false) then
        return s!"{pad}{← localId n} += {← v k Ty.index 0};\n"
      return s!"{pad}{← localId n} = {← v (.prim .index_add [i, k]) Ty.index 0};\n"
    | [(n, e)] => return s!"{pad}{← localId n} = {← argStr e env[n]?};\n"
    | _ =>
      let ids ← ts.mapM (localId ·.1)
      let vs ← ts.mapM fun (n, e) => argStr e env[n]?
      return s!"{pad}({", ".intercalate ids}) = ({", ".intercalate vs});\n"
  | .continue_ => return s!"{pad}continue;\n"
  | .return_ e =>
    let r ← argStr e (← read).retTy
    if m == .tail then return s!"{pad}{r}\n"
    return s!"{pad}return {r};\n"
  | .unreachable_ =>
    match m with
    | .stmt => return s!"{pad}unreachable!();\n"
    | _ => return s!"{pad}unreachable!()\n"
  | .loop b => return s!"{pad}loop \{\n{← block b (ind + 1) .stmt}{pad}}\n"
  | .if_ .. | .match_ .. => return s!"{pad}{← stmtExpr s ind m}\n"

/-- An `if` or `match` statement as text starting at the current column. -/
partial def stmtExpr (s : Stmt) (ind : Nat) (m : BMode) : PM String := withReader ({ · with ind }) do
  match s with
  | .if_ c t e => ifExpr (← v c Ty.bool 0) t e ind m (neg := some (← v (.prim .bool_not [c]) Ty.bool 0))
  | .match_ d t arms dflt => matchExpr d t arms dflt ind m
  | .assign ts =>
    if let .value tgs := m then
      if ts.map (·.1) == tgs then return ← assignValue ts
    return "()"
  | _ => return "()"

/-- `{ … }` for a branch; `pre` are binding lines that open it. -/
partial def blockBody (b : List Stmt) (ind : Nat) (m : BMode) (pre : String := "") : PM String := do
  if pre.isEmpty then
    if let some vs := singleValue? b m then
      let s ← match m, vs with
        | .tail, [(_, e)] => argStr e (← read).retTy
        | _, _ => assignValue vs
      if !s.contains '\n' && s.length <= 60 then return s!"\{ {s} }"
  return s!"\{\n{pre}{← block b (ind + 1) m}{padOf ind}}"

/-- `neg` is `cond` negated; without it, `cond` must be a postfix
expression (`x.is_none()`), so that `!cond` negates all of it. -/
partial def ifExpr (cond : String) (t e : List Stmt) (ind : Nat) (m : BMode)
    (tPre : String := "") (ePre : String := "") (eVal : Option String := none)
    (neg : Option String := none) : PM String := do
  if let some ev := eVal then
    return s!"if {cond} {← blockBody t ind m tPre} else \{ {ev} }"
  if t.isEmpty && tPre.isEmpty && !e.isEmpty then
    return s!"if {neg.getD s!"!{cond}"} {← blockBody e ind m ePre}"
  let tb ← blockBody t ind m tPre
  if e.isEmpty && ePre.isEmpty then return s!"if {cond} {tb}"
  if ePre.isEmpty then
    if let [s@(.if_ ..)] := e then
      return s!"if {cond} {tb} else {← stmtExpr s ind m}"
    if let [s@(.match_ ..)] := e then
      let es ← stmtExpr s ind m
      if es.startsWith "if " then return s!"if {cond} {tb} else {es}"
  return s!"if {cond} {tb} else {← blockBody e ind m ePre}"

partial def armOf (arms : List Arm) (dflt : Option (List Stmt)) (c : String) :
    List (String × String) × List Stmt :=
  match arms.find? (fun | .mk n _ _ => n == c) with
  | some (.mk _ bs b) => (bs, b)
  | none => ([], dflt.getD [.unreachable_])

/-- Bindings an arm's body uses. -/
partial def usedBinds (bs : List (String × String)) (b : List Stmt) : List (String × String) :=
  let used := countBlock none {} b
  bs.filter fun (_, l) => used.contains l

/-- One match arm. -/
partial def armStr (pat : String) (b : List Stmt) (ind : Nat) (m : BMode) (pre : String := "") :
    PM String := do
  let pad1 := padOf (ind + 1)
  if pre.isEmpty then
    if let some vs := singleValue? b m then
      let s ← match m, vs with
        | .tail, [(_, e)] => argStr e (← read).retTy
        | _, _ => assignValue vs
      if !s.contains '\n' then return s!"{pad1}{pat} => {s},\n"
    if let [.return_ e] := b then
      if m != .tail then return s!"{pad1}{pat} => return {← argStr e (← read).retTy},\n"
  return s!"{pad1}{pat} => \{\n{pre}{← block b (ind + 2) m}{pad1}}\n"

/-- A literal `Bool` body (for `matches!`). -/
partial def boolBody? (b : List Stmt) (m : BMode) : Option Bool :=
  match b with
  | [.return_ (.lit (.bool x))] => if m == .tail then some x else none
  | [.assign [(_, .lit (.bool x))]] => match m with | .value [_] => some x | _ => none
  | _ => none

/-- A `match` whose arms all return, printed as the one expression `s`. -/
partial def retSimple (s : String) (m : BMode) (isRet : Bool := true) : PM (Option String) := do
  match m, isRet with
  | .tail, true => return some s
  | .stmt, true => return some s!"return {s};"
  | .value [_], false => return some s
  | _, _ => return none

/-- The value an arm returns or assigns (`return e` / `x = e`), and which. -/
partial def armValue? (b : List Stmt) : Option (Expr × Bool) :=
  match b with
  | [.return_ e] => some (e, true)
  | [.assign [(_, e)]] => some (e, false)
  | _ => none

partial def matchExpr (d : Expr) (t : Ty) (arms : List Arm) (dflt : Option (List Stmt)) (ind : Nat)
    (m : BMode) : PM String := do
  let pad := padOf ind
  let pad1 := padOf (ind + 1)
  match t with
  | .option et =>
    let (_, noneB) := armOf arms dflt "none"
    let (sbs, someB) := armOf arms dflt "some"
    match usedBinds sbs someB with
    | [] =>
      -- `match o { None => None, Some(_) => o }` is `o` (clippy's `question_mark`)
      let same := match noneB, someB with
        | [.return_ (.prim .option_none [])], [.return_ e] => match pathOf? (unkeep e), pathOf? (unkeep d) with
          | some p, some q => p == q
          | _, _ => false
        | _, _ => false
      if same then
        if let some r ← retSimple (← v (unkeep d)) m then return r
      ifExpr s!"{← pl d}.is_none()" noneB someB ind m
    | (_, l) :: _ =>
      -- `match o { None => d, Some(x) => x }` is `o.unwrap_or(d)`
      let isBound (b : List Stmt) : Bool := match b with
        | [.return_ e] | [.assign [(_, e)]] => match unkeep e with | .var x => x == l | _ => false
        | _ => false
      let dval? : Option Expr := match noneB, someB with
        | [.return_ e], [.return_ _] => some e
        -- `{}`: an empty map bound to a typed `let` first
        | [.let_ x _ e, .return_ r], [.return_ _] => match unkeep r with
          | .var y => if x == y then some e else none
          | _ => none
        | [.assign [(x, e)]], [.assign [(y, _)]] => if x == y then some e else none
        | _, _ => none
      if isBound someB then
        if let some dv := dval? then
          let isRet := match noneB.getLast? with | some (.return_ _) => true | _ => false
          let s ← unwrapOr (← recv d) (← v dv et)
          match m, isRet with
          | .tail, true => return s
          | .value _, false => return s
          | .stmt, true => return s!"return {s};"
          | _, _ => pure ()
      let lid ← localId l
      return s!"match {← v d} \{\n{← armStr "None" noneB ind m}{← armStr s!"Some({lid})" someB ind m}{pad}}"
  | .list et =>
    let (_, nilB) := armOf arms dflt "nil"
    let (cbs, consB) := armOf arms dflt "cons"
    let used := usedBinds cbs consB
    -- `| x :: _ => x`: the head itself
    let headOnly := match used, consB, m with
      | [("head", h)], [.return_ e], .tail | [("head", h)], [.assign [(_, e)]], .value [_] =>
        match unkeep e with | .var x => x == h | _ => false
      | _, _, _ => false
    if headOnly then
      let copy ← isCopy et
      let hv := s!"{← pl d}[0]{if copy then "" else ".clone()"}"
      return ← ifExpr s!"{← pl d}.is_empty()" nilB [] ind m "" "" (some hv)
    let mut pre := ""
    for (f, l) in used do
      let lid ← localId l
      if f == "head" then
        let copy ← isCopy et
        pre := pre ++ s!"{pad1}let {lid} = {← pl d}[0]{if copy then "" else ".clone()"};\n"
      else
        pre := pre ++ s!"{pad1}let {lid} = {← recv d}.skip(1);\n"
    ifExpr s!"{← pl d}.is_empty()" nilB consB ind m "" pre
  | .except .. =>
    let (obs, okB) := armOf arms dflt "ok"
    let (ebs, errB) := armOf arms dflt "error"
    let okU := usedBinds obs okB
    let errU := usedBinds ebs errB
    -- `Ok(a) => Some(a), Err(_) => None` is `.ok()`, and the mirror `.err()`
    -- (clippy's `manual_ok_err`)
    let someOf (u : List (String × String)) (b : List Stmt) : Bool := match u, armValue? b with
      | [(_, l)], some (.prim .option_some [e], _) => match unkeep e with
        | .var x => x == l
        | _ => false
      | _, _ => false
    let isNone (b : List Stmt) : Bool := match armValue? b with
      | some (.prim .option_none [], _) => true
      | _ => false
    let isRet := (armValue? okB).map (·.2) == some true
    let sameKind := (armValue? okB).map (·.2) == (armValue? errB).map (·.2)
    if sameKind && someOf okU okB && isNone errB then
      if let some r ← retSimple s!"{← v (if isRet then unkeep d else d) none 19}.ok()" m isRet then return r
    if sameKind && someOf errU errB && isNone okB then
      if let some r ← retSimple s!"{← v (if isRet then unkeep d else d) none 19}.err()" m isRet then return r
    let pat (c : String) (u : List (String × String)) : PM String := do
      match u with
      | (_, l) :: _ => return s!"{c}({← localId l})"
      | [] => return s!"{c}(_)"
    let scrut ← if okU.isEmpty && errU.isEmpty then pl d 0 else v d none 0
    return s!"match {scrut} \{\n{← armStr (← pat "Ok" okU) okB ind m}{← armStr (← pat "Err" errU) errB ind m}{pad}}"
  | .named n _ =>
    let decl := (← read).types[n]?
    let tn ← useSymbol n
    let ctors : List (String × List Field) := match decl with
      | some (.enum _ cs _) => cs.map (·, [])
      | some (.union _ _ cs) => cs.map fun c => (c.name, c.fields)
      | _ => []
    let pat (c : String) (bs : List (String × String)) (b : List Stmt) : PM String := do
      let fs := ((ctors.find? (·.1 == c)).map (·.2)).getD []
      if fs.isEmpty then return s!"{tn}::{ctorName c}"
      let used := usedBinds bs b
      if used.isEmpty then return s!"{tn}::{ctorName c} \{ .. }"
      let parts ← used.mapM fun (f, l) => do
        let lid ← localId l
        pure (if lid == member f then lid else s!"{member f}: {lid}")
      let rest := if used.length < fs.length then [".."] else []
      return s!"{tn}::{ctorName c} \{ {", ".intercalate (parts ++ rest)} }"
    let covered := ctors.all fun (c, _) => arms.any fun | .mk a _ _ => a == c
    let dflt := if covered then none else some (dflt.getD [.unreachable_])
    -- a match that only answers true/false is `matches!`
    let bools := arms.map fun | .mk c bs b => (c, bs, b, boolBody? b m)
    let dBool := dflt.map (boolBody? · m)
    if !arms.isEmpty && bools.all (·.2.2.2.isSome) && (dBool.map Option.isSome).getD true then
      let dv := (dBool.getD none).getD false
      let pick := bools.filter fun (_, _, _, b) => b == some (!dv)
      let pats ← pick.mapM fun (c, bs, b, _) => pat c bs b
      let s := s!"matches!({← pl d 0}, {" | ".intercalate pats})"
      let s := if dv then "!" ++ s else s
      match m with
      | .stmt => pure ()
      | _ => return s
    let anyBind := arms.any fun | .mk _ bs b => !(usedBinds bs b).isEmpty
    let scrut ← if anyBind then v d none 0 else pl d 0
    let mut out := s!"match {scrut} \{\n"
    for .mk c bs b in arms do
      -- a `Box`ed field is unboxed where it is bound
      let mut pre := ""
      for (f, l) in usedBinds bs b do
        if ← isBoxed n c f then
          let lid ← localId l
          pre := pre ++ s!"{padOf (ind + 2)}let {lid} = {← useRt "Rec"}::unwrap_or_clone({lid});\n"
      out := out ++ (← armStr (← pat c bs b) b ind m pre)
    if let some b := dflt then
      out := out ++ (← armStr "_" b ind m)
    return out ++ s!"{pad}}"
  | _ => return "unreachable!(\"leanto: unsupported match\")"
end

/-! ## Declarations -/

def typeParams (tys : Std.HashSet String) (ps : List String) (bound : String := "") : String :=
  if ps.isEmpty then "" else s!"<{", ".intercalate (ps.map fun p => typeVar p tys ++ bound)}>"

/-! ### Host traits (audit/rs R8)

A type derives `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Hash`, unless the
Lean type has a hand-written instance (`IR.Module.traitImpls`): then the
trait calls it, or is left out where deriving it would contradict Lean's
`==`. A type also lacks a derived trait one of its fields lacks. -/

/-- The type a copy at nullable type arguments (`n._boxed.<shape>`,
`Lower.namedTy`) copies. -/
def copiedType? (n : Name) : Option Name :=
  match n with
  | .str (.str orig "_boxed") _ => some orig
  | _ => none

/-- The trait each class of `IR.Module.traitImpls` defines. -/
def traitOfClass : List (String × String) := [("BEq", "Eq"), ("Ord", "Ord"), ("Hashable", "Hash")]

/-- The (type, trait) pairs of `Eq`, `Ord`, `Hash` that types in `all` do
not implement: left out by `traits`, or derived over a field that lacks it. -/
def lackedTraits (all : List TypeDecl) (traits : Std.HashMap (Name × String) (Option Name)) :
    Std.HashSet (Name × String) := Id.run do
  let own (t : Name) (cls : String) : Bool := match traits[(t, cls)]? with
    | some (some _) => true
    | _ => false
  let mut lacks : Std.HashSet (Name × String) := {}
  for d in all do
    for (cls, tr) in traitOfClass do
      if traits[(d.name, cls)]? == some none then lacks := lacks.insert (d.name, tr)
  let mut changed := true
  while changed do
    changed := false
    for d in all do
      let fields := d.fieldTys.flatMap Ty.names
      -- a `Float` field: `f64` has no `Eq`/`Ord`/`Hash` (Lean's `Float` has
      -- a `BEq`, but no lawful `Ord`/`Hash` for the type to build on)
      let float := d.fieldTys.any hasFloat
      for (cls, tr) in traitOfClass do
        if lacks.contains (d.name, tr) then continue
        let fieldLack := fields.any fun u => lacks.contains (u, tr)
        -- a hand-written `==`, hash or order needs nothing of the fields
        let needsFields := !own d.name cls
        if float || (tr != "Eq" && lacks.contains (d.name, "Eq")) || (fieldLack && needsFields) then
          lacks := lacks.insert (d.name, tr)
          changed := true
  return lacks

/-- The `impl` blocks of the traits `d` (named `name`) implements by calling
its Lean instances, and the traits it derives. -/
def traitImplsOf (d : TypeDecl) (name : String) : PM (List String × String) := do
  let ctx ← read
  let user (cls : String) : Option Name := match ctx.traits[(d.name, cls)]? with
    | some (some f) => some f
    | _ => none
  let lacks (tr : String) := ctx.lacks.contains (d.name, tr)
  let isEnum := d matches .enum ..
  let (sv, ov) := if isEnum then ("*self", "*other") else ("self.clone()", "other.clone()")
  let mut derives := []
  let mut impls := ""
  if !lacks "Eq" then
    match user "BEq" with
    | some f =>
      -- `isolated`: the instance may build values while a deep `==` runs
      -- (rt.rs, "Recursive fields and deep values")
      impls := impls ++ s!"\nimpl std::cmp::PartialEq for {name} \{\n    fn eq(&self, other: &Self) -> bool \{\n        crate::rt::isolated(|| ({← useSymbol f}().{member "beq"})({sv}, {ov}))\n    }\n}\n\nimpl std::cmp::Eq for {name} \{}\n"
    | none => derives := derives ++ ["PartialEq", "Eq"]
  -- Lean's `compare` as a method, whether or not it is also `Ord` (it is
  -- when Lean proves it agrees with `==`, `Lower.traitImpls`)
  if let some f := (user "Ord").orElse fun _ => user "Compare" then
    let ord ← useSymbol ``Ordering
    let why := if (user "Ord").isSome then "It is also this type's `Ord` (Lean proves it agrees with `==`)."
      else "Not this type's `Ord`: Lean does not prove it agrees with `==` (a `Std.LawfulBEqOrd` instance would), which Rust's `Ord` must. Sort with `sort_by(T::lean_compare)`, stable like Lean's sorts."
    impls := impls ++ s!"\nimpl {name} \{\n    /// Lean's `compare` on this type. {why}\n    pub fn lean_compare(&self, other: &Self) -> std::cmp::Ordering \{\n        match crate::rt::isolated(|| ({← useSymbol f}().{member "compare"})({sv}, {ov})) \{\n            {ord}::{ctorName "lt"} => std::cmp::Ordering::Less,\n            {ord}::{ctorName "eq"} => std::cmp::Ordering::Equal,\n            {ord}::{ctorName "gt"} => std::cmp::Ordering::Greater,\n        }\n    }\n}\n"
  if !lacks "Ord" then
    match user "Ord" with
    | some _ =>
      impls := impls ++ s!"\nimpl std::cmp::PartialOrd for {name} \{\n    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> \{\n        Some(std::cmp::Ord::cmp(self, other))\n    }\n}\n" ++
        s!"\n/// Lean's `compare` (`lean_compare`).\nimpl std::cmp::Ord for {name} \{\n    fn cmp(&self, other: &Self) -> std::cmp::Ordering \{\n        self.lean_compare(other)\n    }\n}\n"
    | none => derives := derives ++ ["PartialOrd", "Ord"]
  if !lacks "Hash" then
    match user "Hashable" with
    | some f =>
      impls := impls ++ s!"\nimpl std::hash::Hash for {name} \{\n    fn hash<H: std::hash::Hasher>(&self, state: &mut H) \{\n        state.write_u64(({← useSymbol f}().{member "hash"})({sv}));\n    }\n}\n"
    | none => derives := derives ++ ["Hash"]
  if let some f := user "Inhabited" then
    impls := impls ++ s!"\nimpl std::default::Default for {name} \{\n    fn default() -> Self \{\n        {← useSymbol f}().{member "default"}\n    }\n}\n"
  return (derives, impls)

/-- Lean docstring `d` as `///` lines indented by `pad`. -/
def docComment (pad : String) (d : String) : String :=
  let ls := (d.trimAscii.toString.splitOn "\n").map fun (l : String) =>
    if l.trimAscii.isEmpty then s!"{pad}///" else s!"{pad}/// {l.trimAsciiEnd.toString}"
  String.join (ls.map (· ++ "\n"))

/-- The docstring of type `t`, or of its member `c` (a constructor or a
structure field, by its Lean name), as `///` lines (`IR.Module.docs`). -/
def docOf (pad : String) (t : Name) (c : Option String := none) : PM String := do
  let key := match c with
    | some c => t ++ .mkSimple c
    | none => t
  return match (← read).mod.docs.lookup key with
    | some d => docComment pad d
    | none => ""

def typeDecl (d : TypeDecl) : PM String := do
  let name ← useSymbol d.name
  let hasFn ← match d with
    | .struct _ _ fs => fs.anyM fun f => containsFn [d.name] f.ty
    | .union _ _ cs => cs.anyM fun c => c.fields.anyM fun f => containsFn [d.name] f.ty
    | .enum .. => pure false
  -- hidden (not `@[leanto]`): crate-private; the type mirrors its Lean
  -- definition, so a variant or field the program never uses is expected
  let vis := if (← read).mod.isHidden d.name then "#[allow(dead_code)]\npub(crate) " else "pub "
  -- `Ord` (any order) so that values can be keys of a `Map` (a `BTreeMap`);
  -- the Lean type's own `BEq`/`Ord`/`Hashable` where it has one
  let (traits, impls) ← if hasFn then pure ([], "") else traitImplsOf d name
  let derived := if hasFn then ["Clone"] else
    ["Clone"] ++ (if d matches .enum .. then ["Copy"] else []) ++ ["Debug"] ++ traits
  -- a hand-written Lean `BEq` with a derived `Hashable`: Lean's own choice
  let lint := if traits.contains "Hash" && !traits.contains "PartialEq" && !hasFn
    then "#[allow(clippy::derived_hash_with_manual_eq)]\n" else ""
  let derive := s!"{lint}#[derive({", ".intercalate derived})]"
  let fty (c : String) (f : Field) : PM String := do
    let t ← ty f.ty
    if ← isBoxed d.name c f.name then return s!"{← useRt "Rec"}<{t}>"
    return t
  -- the Lean docstrings (a copy at an `Option` names what it copies)
  let tdoc ← docOf "" d.name
  let tdoc := match copiedType? d.name with
    | some orig =>
      let line := s!"/// Lean's `{orig}` at an `Option` argument: a type of its own in every language (docs/design.md §3.3).\n"
      if tdoc.isEmpty then line else tdoc ++ "///\n" ++ line
    | none => tdoc
  let derive := tdoc ++ derive
  match d with
  | .struct _ ps fs =>
    if fs.isEmpty then return s!"{derive}\n{vis}struct {name}{typeParams (← read).typeIdents ps} \{}\n{impls}"
    let lines ← fs.mapM fun f => do
      pure s!"{← docOf "    " d.name (some (if f.key.isEmpty then f.name else f.key))}    pub {member f.name}: {← fty "" f},\n"
    return s!"{derive}\n{vis}struct {name}{typeParams (← read).typeIdents ps} \{\n{String.join lines}}\n{impls}"
  | .enum _ cs ts =>
    let lines ← cs.mapM fun c => do pure s!"{← docOf "    " d.name (some (enumTag cs ts c))}    {ctorName c},\n"
    return s!"{derive}\n{vis}enum {name} \{\n{String.join lines}}\n{impls}"
  | .union _ ps cs =>
    let lines ← cs.mapM fun c => do
      let doc ← docOf "    " d.name (some c.jsonTag)
      if c.fields.isEmpty then return s!"{doc}    {ctorName c.name},\n"
      let fs ← c.fields.mapM fun f => do pure s!"{member f.name}: {← fty c.name f}"
      return s!"{doc}    {ctorName c.name} \{ {", ".intercalate fs} },\n"
    return s!"{derive}\n{vis}enum {name}{typeParams (← read).typeIdents ps} \{\n{String.join lines}}\n{impls}"

/-! ## JSON codecs (docs/design.md §3.5)

For each codable type `T`, a function `t_codec(c_a, …) -> rt::Codec<T<A, …>>`
(the codecs of its parameters, as in TypeScript) built from the runtime's
codecs, and for a type without parameters `T::to_json` / `T::from_json`.
The text is the TypeScript codecs' and Lean's `Leanto.EncodeJson`'s. -/

/-- Whether values of `t` have a JSON encoding (given the codable types). -/
partial def codableTy (ok : Name → Bool) : Ty → Bool
  | .fn .. | .index => false
  | .list t | .array t | .option t => codableTy ok t
  | .except a b | .prod a b | .map a b | .tmap a b => codableTy ok a && codableTy ok b
  | .named n as => ok n && as.all (codableTy ok)
  | _ => true

/-- The name of the codec function of the type with Rust identifier `ident`
(`<t>_api_codec` for the API JSON codec, `api`). -/
def codecIdent (fnIdents : Std.HashSet String) (ident : String) (api : Bool := false) : String :=
  let n := String.ofList ((snakeId ident).toList.reverse.dropWhile (· == '_')).reverse ++
    (if api then "_api_codec" else "_codec")
  if fnIdents.contains n then n ++ "_json" else n

/-- The codec function of type `n`, as referred to from this module (the API
JSON one when `ctx.api`). -/
def codecRef (n : Name) : PM String := do
  let ctx ← read
  match ctx.symbols[n]? with
  | some s =>
    let c := (if ctx.api then ctx.apiCodecNames[n]? else ctx.codecNames[n]?)
      |>.getD (codecIdent ctx.fnIdents s.ident ctx.api)
    return if s.module == ctx.module then c else s!"{modRust s.module}::{c}"
  | none => return snakeId n.toString ++ (if ctx.api then "_api_codec" else "_codec")

mutual

/-- An expression building the codec of `t`. `vars` gives the codec variable
of each type parameter; `direct` (the codec is used once, by reference) leaves
a variable uncloned. In API mode (docs/proposals/api-json.md) the API leaves
and the string-keyed maps are their API codecs, and the containers over them
are the canonical ones. -/
partial def codecOf (vars : List (String × String)) (direct : Bool) (t : Ty) : PM String := do
  if (← read).api then
    match t with
    | .nat => return "crate::rt::api_nat_codec()"
    | .int => return "crate::rt::api_int_codec()"
    | .uint b => if [8, 16, 32].contains b then return s!"crate::rt::api_uint{b}_codec()" else return s!"crate::rt::api_uint{b}_codec()"
    | .sint b => return s!"crate::rt::api_sint{b}_codec()"
    | .bounded false => return "crate::rt::api_n53_codec()"
    | .bounded true => return "crate::rt::api_i53_codec()"
    | .bool => return "crate::rt::api_bool_codec()"
    | .float => return "crate::rt::api_float_codec()"
    | .string => return "crate::rt::api_string_codec()"
    | .char => return "crate::rt::api_char_codec()"
    | .unit => return "crate::rt::api_unit_codec()"
    | .list t | .array t => return s!"crate::rt::api_list_codec({← codecOf vars false t})"
    | .option t => return s!"crate::rt::api_option_codec({← codecOf vars false t})"
    | .except e a => return s!"crate::rt::api_except_codec({← codecOf vars false e}, {← codecOf vars false a})"
    | .prod a b => return s!"crate::rt::api_prod_codec({← codecOf vars false a}, {← codecOf vars false b})"
    | .map .string .unit => return s!"crate::rt::api_set_codec({← codecOf vars false .string})"
    | .map .string v => return s!"crate::rt::api_object_codec({← codecOf vars false v})"
    | .map k .unit => return s!"crate::rt::api_set_codec({← codecOf vars false k})"
    | .map k v => return s!"crate::rt::api_map_codec({← codecOf vars false k}, {← codecOf vars false v})"
    | .tmap k .unit => return s!"crate::rt::api_tree_set_codec({← codecOf vars false k})"
    | .tmap k v => return s!"crate::rt::api_tree_map_codec({← codecOf vars false k}, {← codecOf vars false v})"
    | _ => pure ()
  codecOfCanon vars direct t

/-- The canonical codec of `t` (`codecOf`'s other cases). -/
partial def codecOfCanon (vars : List (String × String)) (direct : Bool) : Ty → PM String
  | .nat => return "crate::rt::nat_codec()"
  | .int => return "crate::rt::int_codec()"
  | .uint b => return s!"crate::rt::uint{b}_codec()"
  | .sint b => return s!"crate::rt::sint{b}_codec()"
  | .bounded false => return "crate::rt::n53_codec()"
  | .bounded true => return "crate::rt::i53_codec()"
  | .bool => return "crate::rt::bool_codec()"
  | .float => return "crate::rt::float_codec()"
  | .string => return "crate::rt::string_codec()"
  | .char => return "crate::rt::char_codec()"
  | .unit => return "crate::rt::unit_codec()"
  | .list t | .array t => return s!"crate::rt::list_codec({← codecOf vars false t})"
  | .option t => return s!"crate::rt::option_codec({← codecOf vars false t})"
  | .except e a => return s!"crate::rt::except_codec({← codecOf vars false e}, {← codecOf vars false a})"
  | .prod a b => return s!"crate::rt::prod_codec({← codecOf vars false a}, {← codecOf vars false b})"
  | .map k .unit => return s!"crate::rt::set_codec({← codecOf vars false k})"
  | .map k v => return s!"crate::rt::map_codec({← codecOf vars false k}, {← codecOf vars false v})"
  | .tmap k .unit => return s!"crate::rt::tree_set_codec({← codecOf vars false k})"
  | .tmap k v => return s!"crate::rt::tree_map_codec({← codecOf vars false k}, {← codecOf vars false v})"
  | .named n [] => return s!"{← codecRef n}()"
  | .named n as => return s!"{← codecRef n}({", ".intercalate (← as.mapM (codecOf vars false))})"
  | .var v => match vars.lookup v with
    | some c => return if direct then c else s!"{c}.clone()"
    | none => return "crate::rt::unit_codec()"
  | .fn .. | .index | .strBuf => return "crate::rt::unit_codec()"

end

/-- The codec of `t`, checking what `r` refines (`Fin`'s bound, `Vector`'s
size) when it decodes. -/
partial def codecOfR (vars : List (String × String)) (direct : Bool) (r : Refine) (t : Ty) : PM String := do
  match r, t with
  | .plain, t => codecOf vars direct t
  | .fin n, _ => do
    let f := if (← read).api then "api_fin_codec" else "fin_codec"
    return s!"crate::rt::{f}({strLit (toString n)})"
  | .vector n e, .array t => do
    let inner ← codecOfR vars false e t
    let f := if (← read).api then "api_vector_codec" else "vector_codec"
    return s!"crate::rt::{f}({inner}, {min n 9223372036854775807})"
  | r, t =>
    let rs := match r with | .args rs => rs | _ => []
    let sub (i : Nat) (t : Ty) : PM String := codecOfR vars false (rs.getD i .plain) t
    -- a string-keyed map is an object in the API encoding (a set is not)
    if let .map .string v := t then
      if (← read).api && !(v matches .unit) then return s!"crate::rt::api_object_codec({← sub 1 v})"
    let api := (← read).api
    match t with
    | .list t | .array t => do
      let f := if api then "api_list_codec" else "list_codec"
      return s!"crate::rt::{f}({← sub 0 t})"
    | .option t => do
      let f := if api then "api_option_codec" else "option_codec"
      return s!"crate::rt::{f}({← sub 0 t})"
    | .except e a => do
      let f := if api then "api_except_codec" else "except_codec"
      let ce ← sub 0 e
      let ca ← sub 1 a
      return s!"crate::rt::{f}({ce}, {ca})"
    | .prod a b => do
      let f := if api then "api_prod_codec" else "prod_codec"
      let ca ← sub 0 a
      let cb ← sub 1 b
      return s!"crate::rt::{f}({ca}, {cb})"
    | .map k .unit => do
      let f := if api then "api_set_codec" else "set_codec"
      return s!"crate::rt::{f}({← sub 0 k})"
    | .map k v => do
      let f := if api then "api_map_codec" else "map_codec"
      let ck ← sub 0 k
      let cv ← sub 1 v
      return s!"crate::rt::{f}({ck}, {cv})"
    | .tmap k .unit => do
      let f := if api then "api_tree_set_codec" else "tree_set_codec"
      return s!"crate::rt::{f}({← sub 0 k})"
    | .tmap k v => do
      let f := if api then "api_tree_map_codec" else "tree_map_codec"
      let ck ← sub 0 k
      let cv ← sub 1 v
      return s!"crate::rt::{f}({ck}, {cv})"
    | .named n as@(_ :: _) =>
      return s!"{← codecRef n}({", ".intercalate (← as.zipIdx.mapM fun (a, i) => sub i a)})"
    | t => codecOf vars direct t

/-- Whether type variable `v` occurs in `t` (`key`: as, or in, a map key). -/
partial def mentionsVar (v : String) (key : Bool) : Ty → Bool
  | .var w => !key && v == w
  | .list t | .array t | .option t => mentionsVar v key t
  | .except a b | .prod a b => mentionsVar v key a || mentionsVar v key b
  | .map k x | .tmap k x => mentionsVar v false k || (if key then mentionsVar v true x else mentionsVar v false x)
  | .named _ as => as.any (mentionsVar v key)
  | .fn as r => as.any (mentionsVar v key) || mentionsVar v key r
  | _ => false

def codecDecl (d : TypeDecl) : PM String := do
  let ctx ← read
  let decObjF := if ctx.api then "api_decode_object" else "decode_object"
  let decEnumF := if ctx.api then "api_decode_enum" else "decode_enum"
  let decTagF := if ctx.api then "api_decode_tag" else "decode_tag"
  let some sym := ctx.symbols[d.name]? | return ""
  let rustName := sym.ident
  -- errors name the type as the TypeScript codecs do
  let tsName := Common.declIdent sym.module d.name
  let fn := (if ctx.api then ctx.apiCodecNames[d.name]? else ctx.codecNames[d.name]?)
    |>.getD (codecIdent ctx.fnIdents rustName ctx.api)
  let ps := declParams d
  let fieldTys : List Ty := match d with
    | .struct _ _ fs => fs.map (·.ty)
    | .union _ _ cs => cs.flatMap (·.fields.map (·.ty))
    | .enum .. => []
  let used := ps.filter fun p => fieldTys.any (mentionsVar p false)
  let tys := (← read).typeIdents
  let selfTy := rustName ++ typeParams tys ps
  let pv (p : String) : String := (typeVar p tys).toLower
  let encVars := used.map fun p => (p, s!"e_{pv p}")
  let decVars := used.map fun p => (p, s!"d_{pv p}")
  let fieldCodec (vars : List (String × String)) (c : String) (f : Field) (r : Refine := .plain) : PM String := do
    if ← isBoxed d.name c f.name then return s!"crate::rt::rec_codec({← codecOfR vars false r f.ty})"
    codecOfR vars true r f.ty
  let encField (c : String) (f : Field) (val : String) : PM String := do
    return s!"crate::rt::json_key(out, {strLit f.jsonKey});\n" ++
      s!"{← fieldCodec encVars c f}.encode_into({val}, out);\n"
  let decExpr (c : String) (f : Field) : PM String := do
    -- an API field that is missing reads as null when its type can be null (`api_decode_field`)
    let decodeField := if (← read).api then "api_decode_field" else "decode_field"
    return s!"crate::rt::{decodeField}(o, path, {strLit f.jsonKey}, &{← fieldCodec decVars c f f.refine})?"
  let decField (c : String) (f : Field) : PM String := do
    return s!"{member f.name}: {← decExpr c f}"
  -- with invariants (constructor `c`, `""` for a structure's), the fields
  -- are decoded into locals `f_<field>`, checked (returning the error),
  -- then the value built, last (`build` from `<field>: f_<field>` items):
  -- `none` without invariants
  let checkedDec (c : String) (fs : List Field) (build : List String → String) : PM (Option String) := do
    let chks := ctx.mod.checksOf d.name c
    if chks.isEmpty then return none
    let loc (f : String) := s!"f_{member f}"
    let lets ← fs.mapM fun f => do return s!"let {loc f.name} = {← decExpr c f};\n"
    let tests ← chks.mapM fun (i, fn, as) => do
      let bs := ctx.borrowed.getD fn []
      let args ← as.zipIdx.mapM fun (a, j) => do
        let some f := fs.find? (·.name == a) | return loc a
        -- a check that only reads the field borrows it
        if bs.contains j then
          if ← isBoxed d.name c f.name then return s!"&*{loc a}"
          return s!"&{loc a}"
        if ← isCopy f.ty then return loc a
        return s!"{loc a}.clone()"
      let msg := s!"{strLit i.message}.to_string()"
      return s!"if !{← useSymbol fn}({", ".intercalate args}) \{\n" ++
        s!"    return Err(crate::rt::DecodeError \{ path: path.to_string(), message: {msg} });\n}\n"
    return some (String.join lets ++ String.join tests ++ build (fs.map fun f => s!"{member f.name}: {loc f.name}"))
  -- `s` with every line indented `n` levels
  let ind (n : Nat) (s : String) : String :=
    "\n".intercalate ((s.splitOn "\n").map fun l => if l.isEmpty then l else padOf n ++ l)
  -- `{ s }` as a block whose closing brace is at level `n`
  let block (n : Nat) (s : String) : String := "{\n" ++ ind (n + 1) s ++ "\n" ++ padOf n ++ "}"
  let (enc, dec) ← match d with
    | .struct _ _ fs =>
      let enc ← if fs.isEmpty then pure "out.push_str(\"{}\");" else do
        let parts ← fs.zipIdx.mapM fun (f, i) => do
          return (if i > 0 then "out.push(',');\n" else "") ++ (← encField "" f s!"&v.{member f.name}")
        pure s!"out.push('\{');\n{String.join parts}out.push('}');"
      let fields ← fs.mapM (decField "")
      let what := strLit s!"{Leanto.withArticle tsName} (an object)"
      let checked ← checkedDec "" fs fun items =>
        if items.isEmpty then s!"{rustName} \{}" else s!"{rustName} \{ {", ".intercalate items} }"
      let dec := match checked with
        | some body =>
          let obj := if fs.isEmpty then s!"crate::rt::{decObjF}(j, path, {what})?;\n"
            else s!"let o = crate::rt::{decObjF}(j, path, {what})?;\n"
          obj ++ s!"Ok(\{\n{ind 1 body}\n})"
        | none =>
        if fs.isEmpty then
          s!"crate::rt::{decObjF}(j, path, {what})?;\nOk({rustName} \{})"
        else
          s!"let o = crate::rt::{decObjF}(j, path, {what})?;\nOk({rustName} \{\n{ind 1 (",\n".intercalate fields)},\n})"
      pure (enc, dec)
    | .enum _ cs ts =>
      let arms := cs.map fun c => s!"{rustName}::{ctorName c} => {strLit (enumTag cs ts c)},"
      let enc := s!"crate::rt::json_str(out, match v \{\n{ind 1 ("\n".intercalate arms)}\n});"
      let tags := ", ".intercalate (cs.map (strLit ∘ enumTag cs ts))
      let call := s!"crate::rt::{decEnumF}(j, path, {strLit tsName}, &[{tags}])?"
      let dec := match cs with
        | [c] => s!"{call};\nOk({rustName}::{ctorName c})"
        | _ =>
          let darms := cs.zipIdx.map fun (c, i) =>
            s!"{if i + 1 == cs.length then "_" else toString i} => {rustName}::{ctorName c},"
          s!"Ok(match {call} \{\n{ind 1 ("\n".intercalate darms)}\n})"
      pure (enc, dec)
    | .union _ _ cs =>
      let arms ← cs.mapM fun c => do
        -- `{"tag":"<ctor>"`, the name escaped by the runtime as any string
        let open_ := s!"out.push_str({strLit "{\"tag\":"});\ncrate::rt::json_str(out, {strLit c.jsonTag});\n"
        if c.fields.isEmpty then
          return s!"{rustName}::{ctorName c.name} => " ++ block 0 (open_ ++ "out.push('}');")
        -- fields bound to `f0`, `f1`, …: a field's own name (`out`, `v`)
        -- would shadow the encoder's parameters
        let binds := ", ".intercalate (c.fields.zipIdx.map fun (f, i) => s!"{member f.name}: f{i}")
        let parts ← c.fields.zipIdx.mapM fun (f, i) => do
          return "out.push(',');\n" ++ (← encField c.name f s!"f{i}")
        return s!"{rustName}::{ctorName c.name} \{ {binds} } => " ++
          block 0 (open_ ++ String.join parts ++ "out.push('}');")
      let enc := s!"match v \{\n{ind 1 ("\n".intercalate arms)}\n}"
      let tags := ", ".intercalate (cs.map (strLit ·.jsonTag))
      let what := strLit s!"{Leanto.withArticle tsName} (an object with a \"tag\")"
      let build (c : Ctor) : PM String := do
        let checked ← checkedDec c.name c.fields fun items =>
          if items.isEmpty then s!"{rustName}::{ctorName c.name}"
          else s!"{rustName}::{ctorName c.name} \{ {", ".intercalate items} }"
        if let some body := checked then return block 0 body
        if c.fields.isEmpty then return s!"{rustName}::{ctorName c.name}"
        let fields ← c.fields.mapM (decField c.name)
        return s!"{rustName}::{ctorName c.name} \{\n{ind 1 (",\n".intercalate fields)},\n}"
      let call := s!"crate::rt::{decTagF}(o, path, {strLit tsName}, &[{tags}])?"
      let dec ← match cs with
        | [c] => pure s!"let o = crate::rt::{decObjF}(j, path, {what})?;\n{call};\nOk({← build c})"
        | _ => do
          let darms ← cs.zipIdx.mapM fun (c, i) => do
            return s!"{if i + 1 == cs.length then "_" else toString i} => {← build c},"
          pure s!"let o = crate::rt::{decObjF}(j, path, {what})?;\nOk(match {call} \{\n{ind 1 ("\n".intercalate darms)}\n})"
      pure (enc, dec)
  let doc := if ctx.api then s!"/// API JSON codec of `{rustName}` (Lean `{d.name}`, docs/proposals/api-json.md).\n"
    else s!"/// JSON codec of `{rustName}` (Lean `{d.name}`, docs/design.md §3.5).\n"
  let keyBound (p : String) : String :=
    if fieldTys.any (mentionsVar p true) then ": Ord + 'static" else ": 'static"
  let generics := if ps.isEmpty then "" else
    s!"<{", ".intercalate (ps.map fun p => typeVar p tys ++ keyBound p)}>"
  let args := ", ".intercalate <| ps.map fun p =>
    s!"{if used.contains p then "" else "_"}c_{pv p}: crate::rt::Codec<{typeVar p tys}>"
  let clones := String.join <| used.map fun p => s!"    let (e_{pv p}, d_{pv p}) = (c_{pv p}.clone(), c_{pv p});\n"
  let mv := if used.isEmpty then "" else "move "
  -- without parameters, built once (`Codec` is `Send + Sync`)
  let lvl := if ps.isEmpty then 2 else 1
  let new_ :=
    s!"{padOf lvl}crate::rt::Codec::new(\n" ++
    s!"{padOf (lvl + 1)}{mv}|v: &{selfTy}, out: &mut String| {block (lvl + 1) enc},\n" ++
    s!"{padOf (lvl + 1)}{mv}|j: &crate::rt::JsonValue, path: &crate::rt::Path<'_>| -> Result<{selfTy}, crate::rt::DecodeError> {block (lvl + 1) dec},\n" ++
    s!"{padOf lvl})"
  let body := if ps.isEmpty then
      s!"    static CODEC: std::sync::LazyLock<crate::rt::Codec<{selfTy}>> = std::sync::LazyLock::new(|| \{\n" ++
      new_ ++ "\n    });\n    CODEC.clone()\n"
    else clones ++ new_ ++ "\n"
  let codecFn := doc ++ s!"pub fn {fn}{generics}({args}) -> crate::rt::Codec<{selfTy}> \{\n{body}}\n"
  -- (the API codec has no `to_json`/`from_json`: the canonical ones are those)
  if !ps.isEmpty || ctx.api then return codecFn
  -- a type without parameters: `to_json` and `from_json` on its values
  let selfArg := match d with | .enum .. => "self" | _ => "&self"
  let selfRef := match d with | .enum .. => "&self" | _ => "self"
  return codecFn ++ s!"\nimpl {rustName} \{\n" ++
    s!"    /// This value as JSON text (docs/design.md §3.5).\n" ++
    s!"    pub fn to_json({selfArg}) -> String \{\n        {fn}().encode({selfRef})\n    }\n\n" ++
    s!"    /// A value from JSON text; the error names the JSON path of the first\n    /// malformed value.\n" ++
    s!"    pub fn from_json(text: &str) -> Result<{rustName}, crate::rt::DecodeError> \{\n        {fn}().decode(text)\n    }\n}\n"

/-- Types of every local of a function (parameters, `let`s, match bindings,
closure parameters). -/
partial def collectEnv (b : List Stmt) (env : Std.HashMap String Ty) : PM (Std.HashMap String Ty) := do
  let mut env := env
  for st in b do
    match st with
    | .let_ n t e | .var_ n t e => env := ← collectEnvE e (env.insert n t)
    | .declare n t => env := env.insert n t
    | .assign ts => for (_, e) in ts do env := ← collectEnvE e env
    | .return_ e => env := ← collectEnvE e env
    | .match_ s t arms d =>
      env := ← collectEnvE s env
      for .mk c bs body in arms do
        for (f, l) in bs do env := env.insert l (← bindTy t c f)
        env := ← collectEnv body env
      if let some body := d then env := ← collectEnv body env
    | .if_ c t e => env := ← collectEnv e (← collectEnv t (← collectEnvE c env))
    | .loop body => env := ← collectEnv body env
    | _ => pure ()
  return env
where
  collectEnvE (e : Expr) (env : Std.HashMap String Ty) : PM (Std.HashMap String Ty) := do
    match e with
    | .lambda ps _ b => collectEnv b (ps.foldl (fun m (n, t) => m.insert n t) env)
    | .call _ as | .prim _ as => as.foldlM (fun m a => collectEnvE a m) env
    | .apply f as => as.foldlM (fun m a => collectEnvE a m) (← collectEnvE f env)
    | .field e _ => collectEnvE e env
    | .construct _ _ as => as.foldlM (fun m (_, a) => collectEnvE a m) env
    | _ => return env

partial def hasLambda (b : List Stmt) : Bool :=
  let rec goE : Expr → Bool
    | .lambda .. => true
    | .call _ as | .prim _ as => as.any goE
    | .apply f as => goE f || as.any goE
    | .field e _ => goE e
    | .construct _ _ as => as.any (goE ·.2)
    | _ => false
  b.any fun st => match st with
    | .let_ _ _ e | .var_ _ _ e | .return_ e => goE e
    | .assign ts => ts.any (goE ·.2)
    | .match_ s _ arms d => goE s || arms.any (fun | .mk _ _ b => hasLambda b) || (d.map hasLambda).getD false
    | .if_ c t e => goE c || hasLambda t || hasLambda e
    | .loop b => hasLambda b
    | _ => false

/-- Does a type hold a function? -/
def hasFnTy : Ty → Bool
  | .fn .. => true
  | .list t | .array t | .option t => hasFnTy t
  | .except a b | .prod a b | .map a b | .tmap a b => hasFnTy a || hasFnTy b
  | .named _ as => as.any hasFnTy
  | _ => false

/-- The generic functions whose type parameters must be `Send + Sync +
'static`: those that build a closure (closures are `Send + Sync`, and so
must be what they capture) or take or return a function, and those that
call such a function (`[BEq α]` code comparing `Option α` builds
`instBEqOption inst`, a closure: its `α` must be `'static` too). -/
def staticFns (fns : List FnDecl) : Std.HashSet Name := Id.run do
  let generic : Std.HashSet Name := fns.foldl (fun s f => if f.typeParams.isEmpty then s else s.insert f.name) {}
  let gfns := fns.filter (generic.contains ·.name)
  let calls : Std.HashMap Name (List Name) :=
    gfns.foldl (fun m f => m.insert f.name ((blockNames f.body).filter generic.contains)) {}
  let mut out : Std.HashSet Name := gfns.foldl (fun s f =>
    if hasLambda f.body || f.params.any (fun (_, t) => hasFnTy t) || hasFnTy f.ret then s.insert f.name else s) {}
  let mut changed := true
  while changed do
    changed := false
    for f in gfns do
      if !out.contains f.name && (calls.getD f.name []).any out.contains then
        out := out.insert f.name
        changed := true
  return out

/-- Drop the arguments of self calls that pass parameter `i` on unchanged. -/
partial def dropSelfArgs (self : Name) (ps : List String) : Expr → Expr
  | .call g as =>
    let as := as.map (dropSelfArgs self ps)
    if g != self then .call g as else
    .call g ((as.zip (List.range as.length)).map fun (a, i) =>
      match a, ps[i]? with | .var x, some p => if x == p then .lit .unit else a | _, _ => a)
  | .prim op as => .prim op (as.map (dropSelfArgs self ps))
  | .apply f as => .apply (dropSelfArgs self ps f) (as.map (dropSelfArgs self ps))
  | .field e f => .field (dropSelfArgs self ps e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, dropSelfArgs self ps e))
  | .lambda ps' r b => .lambda ps' r (mapExprs (dropSelfArgs self ps) b)
  | e => e

/-- Parameters used only to pass themselves on to a self call get a leading
`_` (clippy's `only_used_in_recursion`). -/
def markRecursionOnly (f : FnDecl) : FnDecl :=
  let names := f.params.map (·.1)
  let used := countBlock none {} (mapExprs (dropSelfArgs f.name names) f.body)
  let all := countBlock none {} f.body
  let only := names.filter fun n => all.contains n && !used.contains n && !n.startsWith "_"
  if only.isEmpty then f else
  let r (n : String) : String := if only.contains n then "_" ++ n else n
  { f with params := f.params.map fun (n, t) => (r n, t), body := IR.renameBlock r f.body }

/-- Assigns `x` anywhere in `b`? -/
partial def assignsVar (x : String) (b : List Stmt) : Bool :=
  b.any fun st => match st with
    | .assign ts => ts.any (·.1 == x)
    | .if_ _ t e => assignsVar x t || assignsVar x e
    | .match_ _ _ arms d => arms.any (fun (.mk _ _ b) => assignsVar x b) || (d.map (assignsVar x)).getD false
    | .loop b => assignsVar x b
    | _ => false

/-- In the arm of a `match` on `x` for a constructor without fields, `x`
read as that constructor (`return x` in `| .leaf => .leaf`, as Lean compiles
it): otherwise `x` is still used after the `match` and Rust clones the whole
value to match on it (a deep copy, for a tree). -/
partial def rebuildNullary (types : Std.HashMap Name TypeDecl) (b : List Stmt) : List Stmt :=
  b.map fun st => match st with
    | .match_ (.var x) ty@(.named t _) arms d =>
      let arms := arms.map fun (.mk c bs body) =>
        let body := rebuildNullary types body
        let nullary := match types[t]? with
          | some (.union _ _ ctors) => ctors.any fun k => k.name == c && k.fields.isEmpty
          | _ => false
        if nullary && !assignsVar x body then
          .mk c bs (IR.substBlock {} ((({} : Std.HashMap String Expr)).insert x (.construct t c [])) body)
        else .mk c bs body
      .match_ (.var x) ty arms (d.map (rebuildNullary types))
    | .match_ sc ty arms d =>
      .match_ sc ty (arms.map fun (.mk c bs body) => .mk c bs (rebuildNullary types body))
        (d.map (rebuildNullary types))
    | .if_ c t e => .if_ c (rebuildNullary types t) (rebuildNullary types e)
    | .loop body => .loop (rebuildNullary types body)
    | st => st

/-! ### Arguments before the receiver

A primitive printed as a method taking its receiver by value
(`recvPrims`: `m.insert(k, v)`) evaluates the receiver first, so an
argument that reads it (`m.insert k ((m.getD k #[]).push x)`) keeps it
alive, and the receiver is cloned: a copy of the whole map on every call,
where Lean, which evaluates the argument first (its IR is in A-normal form),
updates in place. `hoistB` evaluates such an argument into a `let` before
the statement, so the receiver can move. The receiver is a path (a field
read, which cannot fail), and expressions are pure, so evaluating the
argument first changes nothing observable. Nothing is hoisted out of a
closure or the right operand of `&&`/`||`, which may not run. -/

/-- Does `e` read a path of `x` overlapping `p` outside closures? -/
partial def readsPath (x : String) (p : List String) (e : Expr) : Bool :=
  match pathOf? e with
  | some (y, q) => y == x && overlap p q
  | none => match e with
    | .call _ as | .prim _ as => as.any (readsPath x p)
    | .apply f as => readsPath x p f || as.any (readsPath x p)
    | .field e _ => readsPath x p e
    | .construct _ _ as => as.any (readsPath x p ·.2)
    | _ => false

/-- The name of an argument hoisted out of primitive `op` at index `i`. -/
def hoistName (op : IR.Prim) (i : Nat) : String :=
  match op, i with
  | .map_insert, 2 | .map_insert_if_new, 2 | .array_set, 2 | (IR.Prim.tmap .insert), 2 => "value"
  | .map_insert, 1 | .map_insert_if_new, 1 | .map_alter, 1 | .map_modify, 1
  | .map_erase, 1 | (IR.Prim.tmap .insert), 1 | (IR.Prim.tmap .erase), 1 => "key"
  | .array_set, 1 | .array_modify, 1 | .array_erase_idx_bang, 1 | .list_erase_idx, 1 => "idx"
  | _, _ => "arg"

structure HSt where
  /-- The `let`s hoisted out of the current statement. -/
  lets : Array Stmt := #[]
  /-- The Rust identifiers of the function's locals. -/
  used : VSet := {}
  /-- The types of the hoisted locals. -/
  env : Std.HashMap String Ty := {}

abbrev HM := StateT HSt PM

/-- A fresh local named `base` (or `base2`, …) whose Rust identifier no
other local has. -/
def freshLocal (base : String) : HM String := do
  let fnIdents := (← read).fnIdents
  let used := (← get).used
  let taken (n : String) : Bool := used.contains (localIdent fnIdents n)
  let mut n := base
  let mut i := 2
  while taken n do
    n := s!"{base}{i}"
    i := i + 1
  modify fun st => { st with used := used.insert (localIdent fnIdents n) }
  return n

mutual
partial def hoistE (e : Expr) : HM Expr := do
  match e with
  | .prim op (a0 :: rest) =>
    if op == .bool_and || op == .bool_or then
      return .prim op ((← hoistE a0) :: rest)
    let a0 ← hoistE a0
    let rest ← rest.mapM hoistE
    match recvPrims.contains op, pathOf? a0 with
    | true, some (x, p) =>
      let rest ← rest.zipIdx.mapM fun (a, i) => do
        if a matches .lambda .. || !readsPath x p a then return a
        let extra := (← get).env
        let some t ← withReader (fun c => { c with env := extra.fold (·.insert ·  ·) c.env }) (typeOf a)
          | return a
        let n ← freshLocal (hoistName op (i + 1))
        modify fun st => { st with lets := st.lets.push (.let_ n t a), env := st.env.insert n t }
        return .var n
      return .prim op (a0 :: rest)
    | _, _ => return .prim op (a0 :: rest)
  | .call f as => return .call f (← as.mapM hoistE)
  | .apply f as => return .apply (← hoistE f) (← as.mapM hoistE)
  | .field b f => return .field (← hoistE b) f
  | .construct t c fs => return .construct t c (← fs.mapM fun (n, a) => do pure (n, ← hoistE a))
  | .lambda ps r b => return .lambda ps r (← hoistB b)
  | e => return e

/-- `hoistE` on each statement's expressions; the hoisted `let`s go just
before it. -/
partial def hoistB (b : List Stmt) : HM (List Stmt) := do
  let mut out : Array Stmt := #[]
  for st in b do
    let saved := (← get).lets
    modify fun st => { st with lets := #[] }
    let st ← match st with
      | .let_ n t e => do pure (.let_ n t (← hoistE e))
      | .var_ n t e => do pure (.var_ n t (← hoistE e))
      | .assign ts => do pure (.assign (← ts.mapM fun (n, e) => do pure (n, ← hoistE e)))
      | .return_ e => do pure (.return_ (← hoistE e))
      | .if_ c t e => do
        let c ← hoistE c
        let hs := (← get).lets
        let t ← hoistB t
        let e ← hoistB e
        modify fun st => { st with lets := hs }
        pure (.if_ c t e)
      | .match_ sc ty arms d => do
        let sc ← hoistE sc
        let hs := (← get).lets
        let arms ← arms.mapM fun (.mk c bs body) => do pure (Arm.mk c bs (← hoistB body))
        let d ← d.mapM hoistB
        modify fun st => { st with lets := hs }
        pure (.match_ sc ty arms d)
      | .loop body => do pure (.loop (← hoistB body))
      | st => pure st
    out := (out ++ (← get).lets).push st
    modify fun st => { st with lets := saved }
  return out.toList
end

/-- The `let`s of a block, outside closures. -/
partial def blockLets (b : List Stmt) : List (String × Expr) :=
  b.flatMap fun st => match st with
    | .let_ n _ e => [(n, e)]
    | .match_ _ _ arms d => arms.flatMap (fun | .mk _ _ b => blockLets b) ++ (d.map blockLets).getD []
    | .if_ _ t e => blockLets t ++ blockLets e
    | .loop b => blockLets b
    | _ => []

/-- Readable names for the compiler's temporaries (`x63`): one bound to a
field read is named after the field (`let owner = s.owner`), one bound to a
call after the function (`let quorum = quorum(n)` is `quorum2`); others keep
theirs (samples/Rust friction 13). Locals are unique (`uniqueLocals`), so a
renaming is a substitution. -/
def nameTemps (fnIdents : Std.HashSet String) (ps : List (String × Ty)) (b : List Stmt) : List Stmt := Id.run do
  let isTemp (n : String) : Bool :=
    let id := localIdent fnIdents n
    id.startsWith "x" && id.length > 1 && (id.drop 1).all Char.isDigit
  let mut used : VSet := (bindsB (refsB {} b) b).fold (init := {}) fun acc n => acc.insert (localIdent fnIdents n)
  used := ps.foldl (fun acc (n, _) => acc.insert (localIdent fnIdents n)) used
  let mut ren : Std.HashMap String String := {}
  for (n, e) in blockLets b do
    if !isTemp n then continue
    let base? : Option String := match e with
      | .field _ f => if f == "0" || f == "1" then none else some (snakeId f)
      | .call g _ => match g.componentsRev with
        | .str _ c :: _ => if c.startsWith "inst" then none else some (snakeId c)
        | _ => none
      | _ => none
    let some base := base? | continue
    let mut cand := base
    let mut i := 2
    while used.contains cand || fnIdents.contains cand || keywords.contains cand do
      cand := s!"{base}{i}"
      i := i + 1
    used := used.insert cand
    ren := ren.insert n cand
  if ren.isEmpty then return b
  return IR.renameBlock (fun n => ren.getD n n) b

/-! ## The tree of a function body (Leanto/Backend/RustAst.lean)

`buildBlock` mirrors `block`/`stmt`/`useP`/`primP` for the part of the IR it
covers and produces a tree (`Ast.RStmt`) instead of text; whatever it does not
cover it refuses, with a reason. Nothing here is trusted: `fnDecl` accepts the
tree only when `Ast.chkFn` (proved sound, Correctness/Target/Rust/Check.lean)
accepts it against the function's IR and its printed text is exactly what
`block` printed, so the file a user gets is the same either way and a
function printed from its tree has the tree's proof. -/

abbrev BM := ExceptT String PM

/-- `a_r.name(a_i, …)`: a method call whose receiver is argument `r` and whose other arguments
are the listed ones, for a primitive whose IR order is not the Rust one. -/
def mcall (r : Nat) (name : String) (rest : List Nat) : Ast.Form :=
  .tmpl ([.a r 19, .s s!".{name}("] ++ ((rest.map fun i => [Ast.Piece.a i 1]).intersperse [.s ", "]).flatten ++ [.s ")"]) 19

def refuseB {α : Type} (why : String) : BM α := throw why

/-- The path `x.f.g` of a read, as a tree (`pathStrB`'s text); a boxed or
recursive field is refused. -/
partial def bPathB (e : Expr) : BM (Ast.RExpr × Bool) := do
  let some (x, fs) := pathOf? e | refuseB "not a path"
  let ctx ← read
  let mut t := ctx.env[x]?
  let mut boxed := false
  for f in fs do
    boxed := match t with
      | some (.named n _) => ctx.boxed.contains (boxKey n "" f)
      | _ => false
    t := ← match t with | some ft => fieldTy ft f | none => pure none
  let rec go : Expr → BM Ast.RExpr
    | .var x => do return .var x (← localId x)
    | .field b f => do return .field (← go b) f (if f == "0" || f == "1" then f else member f)
    | .prim .prod_fst [b] => do return .prim .prod_fst (.postfix ".0") [← go b]
    | .prim .prod_snd [b] => do return .prim .prod_snd (.postfix ".1") [← go b]
    | _ => refuseB "not a path"
  return (← go e, boxed)

/-- `bPathB`, a boxed field read through its box: `(*x.f)`. -/
partial def bPath (e : Expr) : BM Ast.RExpr := do
  let (r, boxed) ← bPathB e
  return if boxed then .parenDeref r else r

/-- A literal (`litP`). -/
def bLit (l : Lit) (m : Mode) (exp : Option Ty) : BM Ast.RExpr := do
  let lit (txt : String) (p : Nat) : Ast.RExpr := .lit l txt p
  let amp (r : Ast.RExpr) : Ast.RExpr := if m == .ref then .borrow r else r
  match l with
  | .nat n =>
    match exp with
    | some .int =>
      if n < 2 ^ 63 && (m == .opnd || m == .cmp) then return lit (toString n) 20
      let i ← useRt "Int"
      if n ≥ 2 ^ 63 then return amp (lit s!"{i}::lit(\"{n}\")" 19)
      match m with
      | .opnd | .cmp => return lit (toString n) 20
      | .ref => return .borrow (lit s!"{i}::from({n})" 19)
      | _ => return lit s!"{i}::from({n})" 19
    | some (.uint _) | some .index => return amp (lit (toString n) 20)
    | _ =>
      if n < 2 ^ 64 && (m == .opnd || m == .cmp) then return lit (toString n) 20
      let t ← useRt "Nat"
      if n ≥ 2 ^ 64 then return amp (lit s!"{t}::lit(\"{n}\")" 19)
      match m with
      | .opnd | .cmp => return lit (toString n) 20
      | .ref => return .borrow (lit s!"{t}::from({n})" 19)
      | _ => return lit s!"{t}::from({n})" 19
  | .char c => return amp (lit (charLit c) 20)
  | .str s =>
    match m with
    | .val => return lit s!"String::from({strLit s})" 19
    | .ref => return .borrow (lit s!"String::from({strLit s})" 19)
    | _ => return lit (strLit s) 20
  | .bool b => return lit (toString b) 20
  | .unit => return lit "()" 20
  | .float b => return lit s!"f64::from_bits(0x{bitsHex b}u64)" 20
  | .sint b n => return lit s!"{n}i{b}" 20

/-- `rt::name`, importing the runtime module. -/
def rtFn (n : String) : BM String := do
  let _ ← useRt "self"
  return s!"rt::{n}"

/-- `n` as an `Int` (`useP`'s `int_of_nat` of a literal). -/
def bIntLit (n : Nat) (m : Mode) : BM Ast.RExpr := do
  let l : Ast.RExpr := .lit (.nat n) (toString n) 20
  if n < 2 ^ 63 && (m == .opnd || m == .cmp) then return .prim .int_of_nat .id [l]
  let i ← useRt "Int"
  if n ≥ 2 ^ 63 then
    let r : Ast.RExpr := .prim .int_of_nat (.func s!"{i}::lit") [.lit (.nat n) s!"\"{n}\"" 20]
    return if m == .ref then .borrow r else r
  match m with
  | .opnd | .cmp => return .prim .int_of_nat .id [l]
  | .ref => return .borrow (.prim .int_of_nat (.func s!"{i}::from") [l])
  | _ => return .prim .int_of_nat (.func s!"{i}::from") [l]

mutual
/-- `useP`: an expression in a mode. -/
partial def bUse (e : Expr) (m : Mode) (exp : Option Ty) : BM Ast.RExpr := do
  match e with
  | .prim .«&keep» [p] =>
    let path ← bPath p
    let copy ← match ← typeOf p with
      | some t => isCopy t
      | none => pure false
    if let .var x := p then
      if (← read).refLocals.contains x then
        match m with
        | .val => return if copy then .deref path else .clone path
        | .opnd => return if copy then .deref path else path
        | .cmp => return .deref path
        | .place | .ref => return path
    match m with
    | .val => return if copy then path else .clone path
    | .opnd => return if copy then path else .borrow path
    | .place | .cmp => return path
    | .ref => return if (← isRefParam p) then path else .borrow path
  | .lit l => bLit l m exp
  | .prim .int_of_nat [.lit (.nat n)] => bIntLit n m
  | _ =>
    if (pathOf? e).isSome then
      let (r, arc) ← bPathB e
      if arc && (m == .val || m == .opnd) then
        return .recCall s!"{← useRt "Rec"}::unwrap_or_clone" r
      let r := if arc then Ast.RExpr.parenDeref r else r
      return if m == .ref && !(← isRefParam e) then .borrow r else r
    let r ← bExpr e exp
    return if m == .ref then .borrow r else r

/-- `exprP`. -/
partial def bExpr (e : Expr) (exp : Option Ty) : BM Ast.RExpr := do
  match e with
  | .call f as => bCall f as exp
  | .field b f => return .field (← bUse b .place none) f (member f)
  | .prim .«&lam» [.lit (.str pre), .lambda ps r b] => bArcLambda ps r b pre false
  | .lambda ps r b => bArcLambda ps r b "" false
  | .apply f as => do
    let pts ← match ← typeOf f with
      | some (.fn ps _) => pure (ps.map some)
      | _ => pure []
    let args ← as.mapIdxM fun i a => bArg a (pts[i]?.getD none)
    match unkeep f with
    | .var x => return .apply (.var x (← localId x)) false args
    | _ => return .apply (← bUse f .place none) true args
  | .prim op as => bPrim op as exp
  | .construct t c fs => bConstruct t c fs exp
  | _ => refuseB "an expression form (apply)"

/-- `constructP`, without the `..base` form. -/
partial def bConstruct (t : Name) (c : String) (fs : List (String × Expr)) (exp : Option Ty) : BM Ast.RExpr := do
  let tn ← useSymbol t
  let decl := (← read).types[t]?
  let args := match exp with | some (.named n as) => if n == t then as else [] | _ => []
  let ps := (decl.map declParams).getD []
  let s := ps.zip args
  let ind := (← read).ind
  let field (n : String) (e : Expr) (ft : Option Ty) (boxed : Bool) : BM Ast.RField := do
    let r ← withReader ({ · with ind := ind + 1 }) (bArg e ft)
    let r ← if boxed then do pure (Ast.RExpr.recCall s!"{← useRt "Rec"}::new" r) else pure r
    return .mk n (member n) (Ast.exprText (ind + 1) r == member n) r
  match decl with
  | some (.enum ..) =>
    if !fs.isEmpty then refuseB "an enum with fields"
    return .construct t c s!"{tn}::{ctorName c}" false []
  | some (.union _ _ cs) =>
    let dfs := ((cs.find? (·.name == c)).map (·.fields)).getD []
    if dfs.isEmpty then
      if !fs.isEmpty then refuseB "fields of a constructor without any"
      return .construct t c s!"{tn}::{ctorName c}" false []
    let inits ← fs.mapM fun (n, e) => do
      field n e ((dfs.find? (·.name == n)).map fun f => subst s f.ty) (← isBoxed t c n)
    return .construct t c s!"{tn}::{ctorName c}" false inits
  | _ =>
    let dfs := match decl with | some (.struct _ _ fs) => fs | _ => []
    let fty (n : String) : Option Ty := (dfs.find? (·.name == n)).map fun f => subst s f.ty
    let env := (← read).env
    let copiedFrom (x : String) (n : String) (e : Expr) : Bool :=
      match unkeep e with | .field (.var y) f => y == x && f == n | _ => false
    let bases := (fs.filterMap fun (_, e) => match unkeep e with
      | .field (.var y) _ => some y
      | _ => none).eraseDups.filter fun x => match (env[x]? : Option Ty) with
        | some (Ty.named n _) => n == t
        | _ => false
    let best := bases.foldl (init := (none : Option (String × Nat))) fun best x =>
      let k := (fs.filter fun (n, e) => copiedFrom x n e).length
      match best with
      | some (_, kb) => if k > kb then some (x, k) else best
      | none => some (x, k)
    match best with
    | some (x, k') =>
      if k' >= 2 && 2 * k' >= fs.length then
        let copied := fs.filter fun (n, e) => copiedFrom x n e
        let rest := fs.filter fun (n, e) => !copiedFrom x n e
        let clean ← copied.allM fun (_, e) => do
          match e with
          | .prim .«&keep» [p] => match ← typeOf p with
            | some ty => isCopy ty
            | none => pure false
          | _ => pure true
        let xid ← localId x
        let mut skipped : List String := copied.map (·.1)
        let mut base := if clean then xid else s!"{xid}.clone()"
        if !clean && rest.any (fun (_, e) => movesFrom x e) then
          let explicit ← copied.filterM fun (_, e) => do
            match e with
            | .prim .«&keep» [p] => match ← typeOf p with
              | some ty => return !(← isCopy ty)
              | none => return true
            | _ => return false
          skipped := skipped.filter fun n => !explicit.any (·.1 == n)
          base := xid
        let inits ← fs.mapM fun (n, e) => do
          let f ← field n e (fty n) (← isBoxed t "" n)
          pure (if skipped.contains n then (match f with | .mk a _ _ r => Ast.RField.mk a s!"..{base}" false r) else f)
        return .construct t c tn true inits
      else
        let inits ← fs.mapM fun (n, e) => do field n e (fty n) (← isBoxed t "" n)
        return .construct t c tn true inits
    | none =>
      let inits ← fs.mapM fun (n, e) => do field n e (fty n) (← isBoxed t "" n)
      return .construct t c tn true inits

/-- An argument of declared type `t` (`argStr`). -/
partial def bArg (a : Expr) (t : Option Ty) : BM Ast.RExpr := do
  match a with
  | .prim .«&lam» [.lit (.str pre), .lambda ps r b] =>
    let cast := match t with | some t => hasVar t | none => true
    bArcLambda ps r b pre cast
  | .prim .«&lam» _ => refuseB "a closure"
  | _ => bUse a .val t

/-- `lambdaBody`: the body of a closure, as a tree (one `ret` is written as an expression). -/
partial def bLamBody (r : Ty) (b : List Stmt) : BM (List Ast.RStmt) := withReader ({ · with retTy := r }) do
  let ind := (← read).ind
  match b with
  | [.return_ (.prim .«&lam» [.lit (.str pre), .lambda ps r' b'])] => return [.ret true (← bArcLambda ps r' b' pre true)]
  | [.return_ (.lambda ps r' b')] => return [.ret true (← bArcLambda ps r' b' "" true)]
  | [.return_ e] => return [.ret true (← bUse e .val (some r))]
  | _ => bStmts b .tail (ind + 1)

/-- `fnArg`: a closure the runtime calls in place (`.map(|x| …)`); `lend`: it is given references. -/
partial def bFnArg (f : Expr) (lend : Bool) : BM Ast.RExpr := do
  match f with
  | .prim .«&lam» [_, .lambda ps r b] | .lambda ps r b =>
    match ← (if lend then pure none else etaP ps b) with
    | some (.call g _) => return .lam ps r (← bLamBody r b) (.name (← useSymbol g))
    | some _ => refuseB "an eta-expanded function value"
    | none =>
      let ps' ← ps.mapM fun (n, _) => paramName n b
      let body ← if lend then
          withReader (fun c => { c with refLocals := ps.foldl (·.insert ·.1) c.refLocals }) (bLamBody r b)
        else bLamBody r b
      return .lam ps r body (.bar ps')
  | _ => refuseB "a function value passed to the runtime"

/-- `arcLambda`: a function value, `Arc::new(move |x: T| …)`. -/
partial def bArcLambda (ps : List (String × Ty)) (r : Ty) (b : List Stmt) (pre : String) (cast : Bool) :
    BM Ast.RExpr := do
  useArc
  let fnTy ← ty (.fn (ps.map (·.2)) r)
  let castO := if cast then some fnTy else none
  let preVars := ((pre.splitOn ",").filter (!·.isEmpty))
  match ← etaP ps b with
  | some (.call g _) => return .lam ps r (← bLamBody r b) (.arc [] (some (← useSymbol g)) [] castO)
  | some _ => refuseB "an eta-expanded function value"
  | none =>
  let params ← ps.mapM fun (n, t) => do pure s!"{← paramName n b}: {← ty t}"
  let body ← withReader (fun c => { c with refLocals := preVars.foldl (·.erase ·) c.refLocals }) (bLamBody r b)
  let env := (← read).env
  let refLocals := (← read).refLocals
  let localFns := (← read).localFns
  let copies ← preVars.filterM fun x => do
    if localFns.contains x then return true
    match env[x]? with
    | some t => isCopy t
    | none => return false
  let clones := preVars.filter fun x =>
    !localFns.contains x && (!copies.contains x || refLocals.contains x)
  let lets ← clones.mapM fun x => do pure ((← localId x), copies.contains x)
  return .lam ps r body (.arc lets none params castO)

partial def bCall (f : Name) (as : List Expr) (exp : Option Ty) : BM Ast.RExpr := do
  let id ← useSymbol f
  let (pts, fish) ← match (← read).sigs[f]? with
    | some d => do
      let ats ← as.mapM fun a => typeOf a
      let s0 := match exp with | some e => unify [] d.ret e | none => []
      let s := (d.params.zip ats).foldl (fun s ((_, p), a) => match a with
        | some a => unify s p a
        | none => s) s0
      let emptyArg : Expr → Bool
        | .prim .option_none [] | .prim .list_nil _ | .prim .array_empty _ | .prim .map_empty [] | .prim (IR.Prim.tmap .empty) _ => true
        | _ => false
      let mentions (v : String) (t : Ty) : Bool := subst [(v, .unit)] t != t
      let free := d.typeParams.filter fun v =>
        let uses := (d.params.zip as).filter fun ((_, p), _) => mentions v p
        (s.lookup v).isNone && !uses.isEmpty && uses.all (emptyArg ·.2) && !mentions v d.ret
      let s := free.map (·, Ty.unit) ++ s
      let fish := if free.isEmpty then "" else
        s!"::<{", ".intercalate (d.typeParams.map fun v => if free.contains v then "()" else "_")}>"
      pure (d.params.map (fun (_, p) => some (subst s p)), fish)
    | none => pure ([], "")
  let bs := (← read).borrowed.getD f []
  let args ← as.mapIdxM fun i a =>
    if bs.contains i then
      match a, pts[i]?.getD none with
      | .lit (.str s), _ => pure (Ast.RExpr.lit (.str s) (strLit s) 20)
      | _, some .string => bUse a .ref (some .string)
      | _, t => bUse a .ref t
    else bArg a (pts[i]?.getD none)
  return .call f s!"{id}{fish}" args

/-- An element of a list literal (`elemStr`). -/
partial def bElem (a : Expr) (t : Option Ty) : BM Ast.RExpr := do
  match a, t with
  | .lit (.nat n), some (.uint bits) => return .lit (.nat n) s!"{n}_u{bits}" 20
  | .prim .«&lam» [.lit (.str pre), .lambda ps r b], _ => bArcLambda ps r b pre true
  | .lambda ps r b, _ => bArcLambda ps r b "" true
  | _, _ => bArg a t

/-- A `uN` receiver: a literal gets its type suffix (`uRecv`). -/
partial def bURecv (e : Expr) (bits : Nat) : BM Ast.RExpr := do
  match e with
  | .lit (.nat n) => return .lit (.nat n) s!"{n}_u{bits}" 20
  | _ => bUse e .val (some (.uint bits))

/-- The unsigned fixed-width primitives (`uintPrim`), those of them that are simple. -/
partial def bUint (op : IR.Prim) (bits : Nat) (name : String) (as : List Expr) : BM (Option Ast.RExpr) := do
  let t := Ty.uint bits
  let bitOp (sym : String) (p : Nat) (a b : Expr) : BM (Option Ast.RExpr) := do
    return some (.prim op (.infix sym p 16 16) [← bUse a .val (some t), ← bUse b .val (some t)])
  match name, as with
  | "add", [a, b] => return some (.prim op (.method "wrapping_add") [← bURecv a bits, ← bUse b .val (some t)])
  | "sub", [a, b] => return some (.prim op (.method "wrapping_sub") [← bURecv a bits, ← bUse b .val (some t)])
  | "mul", [a, b] => return some (.prim op (.method "wrapping_mul") [← bURecv a bits, ← bUse b .val (some t)])
  | "div", [a, b] =>
    return some (.prim op (.tmpl [.a 0 19, .s ".checked_div(", .a 1 1, .s ").unwrap_or(0)"] 19)
      [← bURecv a bits, ← bUse b .val (some t)])
  | "mod", [a, b] =>
    -- modulo zero is the dividend
    if (pathOf? (unkeep a)).isSome || isLit a then
      return some (.prim op (.tmpl [.a 0 19, .s ".checked_rem(", .a 1 1, .s ").unwrap_or(", .a 0 1, .s ")"] 19)
        [← bURecv a bits, ← bUse b .val (some t)])
    return some (.prim op (.tmpl [.s "{ let a = ", .a 0 0, .s "; a.checked_rem(", .a 1 1, .s ").unwrap_or(a) }"] 20)
      [← bUse a .val (some t), ← bUse b .val (some t)])
  | "and", [a, b] => bitOp "&" 12 a b
  | "or", [a, b] => bitOp "|" 10 a b
  | "xor", [a, b] => bitOp "^" 11 a b
  | "shl", [a, .lit (.nat k)] =>
    return some (.prim op (.infix "<<" 13 16 16) [← bUse a .val (some t), .lit (.nat k) (toString (k % bits)) 20])
  | "shr", [a, .lit (.nat k)] =>
    return some (.prim op (.infix ">>" 13 16 16) [← bUse a .val (some t), .lit (.nat k) (toString (k % bits)) 20])
  | "shl", [a, b] | "shr", [a, b] =>
    let m := if name == "shl" then "wrapping_shl" else "wrapping_shr"
    let amt : List Ast.Piece :=
      if bits == 32 then [.a 1 1, .s ")"]
      else if bits == 64 then [.grp [.a 1 16, .s " as u32"], .s ")"]
      else [.s "u32::from(", .a 1 1, .s "))"]
    return some (.prim op (.tmpl ([.a 0 19, .s s!".{m}("] ++ amt) 19) [← bURecv a bits, ← bUse b .val (some t)])
  | "not", [a] => return some (.prim op (.prefix "!") [← bUse a .val (some t)])
  | "eq", [a, b] => return some (← bCmp op "==" (some t) a b)
  | "lt", [a, b] => return some (← bCmp op "<" (some t) a b)
  | "le", [a, b] => return some (← bCmp op "<=" (some t) a b)
  | "to_nat", [a] =>
    let n ← useRt "Nat"
    if bits == 64 then
      return some (.prim op (.func s!"{n}::from") [← bUse a .val (some t)])
    return some (.prim op (.tmpl [.s s!"{n}::from(u64::from(", .a 0 1, .s "))"] 19) [← bUse a .val (some t)])
  | "of_nat", [a] =>
    return some (.prim op (.tmpl [.a 0 19, .s s!".to_u{bits}_wrapping()"] 19) [← bUse a .place none])
  | _, _ => return none


/-- A `sN` receiver: a literal gets its type suffix (`sRecv` of `sintPrim`). -/
partial def bSRecv (e : Expr) (bits : Nat) : BM Ast.RExpr := do
  match e with
  | .lit l@(.sint _ k) => return .lit l s!"{k}i{bits}" (if k < 0 then 17 else 20)
  | _ => bUse e .val (some (.sint bits))

/-- `sintPrim`. -/
partial def bSint (op : IR.Prim) (bits : Nat) (name : String) (as : List Expr) : BM (Option Ast.RExpr) := do
  let t := Ty.sint bits
  let zero := s!"0i{bits}"
  let minv := if bits == 64 then "i64::MIN" else s!"{(-(2 ^ (bits - 1) : Int))}i{bits}"
  let bitOp (sym : String) (p : Nat) (a b : Expr) : BM (Option Ast.RExpr) := do
    return some (.prim op (.infix sym p 16 16) [← bUse a .val (some t), ← bUse b .val (some t)])
  let cmp (sym : String) (a b : Expr) : BM (Option Ast.RExpr) := do
    return some (.prim op (.infix sym 9 10 10) [← bUse a .val (some t), ← bUse b .val (some t)])
  match name, as with
  | "add", [a, b] => return some (.prim op (.method "wrapping_add") [← bSRecv a bits, ← bUse b .val (some t)])
  | "sub", [a, b] => return some (.prim op (.method "wrapping_sub") [← bSRecv a bits, ← bUse b .val (some t)])
  | "mul", [a, b] => return some (.prim op (.method "wrapping_mul") [← bSRecv a bits, ← bUse b .val (some t)])
  | "div", [a, b] =>
    return some (.prim op (.tmpl [.a 0 19, .s ".checked_div(", .a 1 1, .s ").unwrap_or(if ", .grp [.a 1 10, .s " == 0"],
      .s s!" \{ {zero} } else \{ {minv} })"] 20) [← bSRecv a bits, ← bUse b .val (some t)])
  | "mod", [a, b] =>
    return some (.prim op (.tmpl [.a 0 19, .s ".checked_rem(", .a 1 1, .s ").unwrap_or(if ", .grp [.a 1 10, .s " == 0"],
      .s " { ", .a 0 1, .s s!" } else \{ {zero} })"] 20) [← bSRecv a bits, ← bUse b .val (some t)])
  | "and", [a, b] => bitOp "&" 12 a b
  | "or", [a, b] => bitOp "|" 10 a b
  | "xor", [a, b] => bitOp "^" 11 a b
  | "not", [a] => return some (.prim op (.prefix "!") [← bUse a .val (some t)])
  | "neg", [a] => return some (.prim op (.method "wrapping_neg") [← bSRecv a bits])
  | "abs", [a] => return some (.prim op (.method "wrapping_abs") [← bSRecv a bits])
  | "shl", [a, b] | "shr", [a, b] =>
    let m := if name == "shl" then "wrapping_shl" else "wrapping_shr"
    match b with
    | .lit l@(.sint _ k) =>
      return some (.prim op (.tmpl [.a 0 19, .s s!".{m}(", .a 1 1, .s ")"] 19)
        [← bSRecv a bits, .lit l s!"{k % (bits : Int)}u32" 20])
    | _ =>
      return some (.prim op (.tmpl [.a 0 19, .s s!".{m}(", .grp [.par [.a 1 19, .s s!".rem_euclid({bits})"], .s " as u32"], .s ")"] 19)
        [← bSRecv a bits, ← bUse b .val (some t)])
  | "eq", [a, b] => cmp "==" a b
  | "lt", [a, b] => cmp "<" a b
  | "le", [a, b] => cmp "<=" a b
  | "pow", [a, b] =>
    return some (.prim op (.func s!"crate::rt::sint_pow{bits}") [← bSRecv a bits, ← bUse b .ref (some .nat)])
  | "to_nat", [a] => do
    let n ← useRt "Nat"
    return some (.prim op (.tmpl [.s "if ", .grp [.a 0 10, .s " < 0"], .s s!" \{ {n}::from(0u64) } else \{ {n}::from(", .grp [.a 0 16, .s " as u64"],
      .s ") }"] 20) [← bUse a .val (some t)])
  | "to_int", [a] => do
    let i ← useRt "Int"
    return some (.prim op (.tmpl (if bits == 64 then [.s s!"{i}::from(", .a 0 1, .s ")"] else [.s s!"{i}::from(", .grp [.a 0 16, .s " as i64"], .s ")"]) 19)
      [← bUse a .val (some t)])
  | "to_uint", [a] => return some (.prim op (.tmpl [.a 0 16, .s s!" as u{bits}"] 16) [← bUse a .val (some t)])
  | "of_nat", [a] => return some (.prim op (.tmpl [.a 0 19, .s s!".to_i{bits}_wrapping()"] 19) [← bUse a .place none])
  | "of_int", [a] => return some (.prim op (.func s!"crate::rt::sint_of_int{bits}") [← bUse a .ref (some .int)])
  | "of_bool", [a] =>
    return some (.prim op (.tmpl [.s "if ", .a 0 1, .s s!" \{ 1i{bits} } else \{ 0i{bits} }"] 20) [← bUse a .val (some .bool)])
  | "of_uint", [a] =>
    return some (.prim op (.tmpl [.a 0 16, .s s!" as i{bits}"] 16) [← bUse a .val (some (.uint bits))])
  | name', [a] =>
    if name'.startsWith "to_sint" then
      let toBits := (name'.drop 7).toNat!
      return some (.prim op (.tmpl [.a 0 16, .s s!" as i{toBits}"] 16) [← bUse a .val (some (.sint bits))])
    else return none
  | _, _ => return none

/-- The `Float` primitives. -/
partial def bFloat (op : IR.Prim) (as : List Expr) : BM (Option Ast.RExpr) := do
  let fl : Option Ty := some .float
  let rtf (n : String) (args : List (Expr × Option Ty)) : BM (Option Ast.RExpr) := do
    let f ← rtFn n
    return some (.prim op (.func f) (← args.mapM fun (a, t) => bUse a .val t))
  let castTo (ty : String) (a : Expr) (t : Option Ty) : BM (Option Ast.RExpr) := do
    return some (.prim op (.tmpl [.a 0 16, .s s!" as {ty}"] 16) [← bUse a .val t])
  let meth (n : String) (a : Expr) : BM (Option Ast.RExpr) := do
    return some (.prim op (.method n) [← bUse a .val fl])
  match op, as with
  | IR.Prim.float .add, [a, b] => rtf "float_add" [(a, fl), (b, fl)]
  | IR.Prim.float .sub, [a, b] => rtf "float_sub" [(a, fl), (b, fl)]
  | IR.Prim.float .mul, [a, b] => rtf "float_mul" [(a, fl), (b, fl)]
  | IR.Prim.float .div, [a, b] => rtf "float_div" [(a, fl), (b, fl)]
  | IR.Prim.float .eq, [a, b] => return some (← bCmp op "==" fl a b)
  | IR.Prim.float .lt, [a, b] => return some (← bCmp op "<" fl a b)
  | IR.Prim.float .le, [a, b] => return some (← bCmp op "<=" fl a b)
  | IR.Prim.float .neg, [a] => rtf "float_neg" [(a, fl)]
  | IR.Prim.float .floor, [a] => rtf "float_floor" [(a, fl)]
  | IR.Prim.float .ceil, [a] => rtf "float_ceil" [(a, fl)]
  | IR.Prim.float .round, [a] => rtf "float_round" [(a, fl)]
  | IR.Prim.float .abs, [a] => rtf "float_abs" [(a, fl)]
  | IR.Prim.float .sqrt, [a] => rtf "float_sqrt" [(a, fl)]
  | IR.Prim.float .min, [a, b] => rtf "float_min" [(a, fl), (b, fl)]
  | IR.Prim.float .max, [a, b] => rtf "float_max" [(a, fl), (b, fl)]
  | IR.Prim.float .is_nan, [a] => meth "is_nan" a
  | IR.Prim.float .is_inf, [a] => meth "is_infinite" a
  | IR.Prim.float .is_finite, [a] => meth "is_finite" a
  | IR.Prim.float .pow, [a, b] => rtf "float_pow" [(a, fl), (b, fl)]
  | IR.Prim.float .to_string, [a] => rtf "float_to_string" [(a, fl)]
  | IR.Prim.float .to_bits, [a] => meth "to_bits" a
  | IR.Prim.float .of_bits, [a] => rtf "float_of_bits" [(a, some (.uint 64))]
  | IR.Prim.float .of_nat, [n] => rtf "float_of_nat" [(n, some .nat)]
  | IR.Prim.float .of_int, [n] => rtf "float_of_int" [(n, some .int)]
  | IR.Prim.float .from_uint64, [n] => castTo "f64" n (some (.uint 64))
  | IR.Prim.float .from_uint32, [n] => castTo "f64" n (some (.uint 32))
  | IR.Prim.float .from_uint16, [n] => castTo "f64" n (some (.uint 16))
  | IR.Prim.float .from_uint8, [n] => castTo "f64" n (some (.uint 8))
  | IR.Prim.float .to_uint64, [x] => castTo "u64" x fl
  | IR.Prim.float .to_uint32, [x] => castTo "u32" x fl
  | IR.Prim.float .to_uint16, [x] => castTo "u16" x fl
  | IR.Prim.float .to_uint8, [x] => castTo "u8" x fl
  | IR.Prim.float .to_int8, [x] => castTo "i8" x fl
  | IR.Prim.float .to_int16, [x] => castTo "i16" x fl
  | IR.Prim.float .to_int32, [x] => castTo "i32" x fl
  | IR.Prim.float .to_int64, [x] => castTo "i64" x fl
  | IR.Prim.float .from_int8, [n] =>
    return some (.prim op (.func "crate::rt::float_from_int8") [← bUse n .val (some (.sint 8))])
  | IR.Prim.float .from_int16, [n] =>
    return some (.prim op (.func "crate::rt::float_from_int16") [← bUse n .val (some (.sint 16))])
  | IR.Prim.float .from_int32, [n] =>
    return some (.prim op (.func "crate::rt::float_from_int32") [← bUse n .val (some (.sint 32))])
  | IR.Prim.float .from_int64, [n] =>
    return some (.prim op (.func "crate::rt::float_from_int64") [← bUse n .val (some (.sint 64))])
  | IR.Prim.float .of_scientific, [m, s, e] =>
    let f ← rtFn "float_of_scientific"
    return some (.prim op (.func f) [.borrow (← bUse m .val (some .nat)), ← bUse s .val (some .bool),
      .borrow (← bUse e .val (some .nat))])
  | _, _ => return none

/-- `arith`. -/
partial def bArith (op : IR.Prim) (o : String) (p : Nat) (t : Ty) (a b : Expr) : BM Ast.RExpr := do
  let sh := o == "<<" || o == ">>"
  let l ← if isLit a && isLit b then bUse a .val (some t) else bUse a .opnd (some t)
  let r ← bUse b .opnd (some t)
  return .prim op (.infix o p (if sh then 16 else p) (if sh then 16 else p + 1)) [l, r]

/-- `cmpOp`, without the cases that compare a `uN` as a `u64`. -/
partial def bCmp (op : IR.Prim) (o : String) (t : Option Ty) (a b : Expr) : BM Ast.RExpr := do
  let asU64 (e : Expr) : Bool := match e with
    | .prim .char_to_nat _ => true
    | .prim op [_] => [8, 16, 32, 64].any (op.name == s!"uint{·}_to_nat")
    | _ => false
  let side (e : Expr) : BM Ast.RExpr := match e with
    | .prim op0 [x] => do
      let bits? : Option Nat := [8, 16, 32, 64].find? (op0.name == s!"uint{·}_to_nat")
      let xt ← bUse x .val (some (match bits? with | some bits => .uint bits | none => .char))
      pure (.prim op0 .id [xt])
    | _ => refuseB "a comparison of a uN as a u64"
  let wide (e : Expr) : Bool := match e with | .prim op0 _ => op0.name == "uint64_to_nat" | _ => false
  let small (e : Expr) : Option Nat := match e with
    | .lit (.nat n) => if n < 2 ^ 64 then some n else none
    | _ => none
  if asU64 a && (b matches .lit (.nat _)) then
    let some n := small b | refuseB "a comparison of a uN with a literal past u64"
    return .prim op (.cmpU o false (wide a) (toString n)) [← side a, ← bUse b .val t]
  if asU64 b && (a matches .lit (.nat _)) then
    let some n := small a | refuseB "a comparison of a uN with a literal past u64"
    return .prim op (.cmpU o true (wide b) (toString n)) [← bUse a .val t, ← side b]
  -- a `u64` as a `Nat` against another `Nat`: the runtime compares them directly
  if wide a && !isLit b && !wide b then
    return .prim op (.infix o 9 10 10) [← side a, ← bUse b .cmp t]
  if wide b && !isLit a && !wide a then
    return .prim op (.infix o 9 10 10) [← bUse a .cmp t, ← side b]
  let l ← if isLit a && isLit b then bUse a .val t else bUse a .cmp t
  let r ← bUse b .cmp t
  return .prim op (.infix o 9 10 10) [l, r]

/-- `bool_not` of the comparison `eq a b`, written `a != b`. -/
partial def bNegCmp (op eq : IR.Prim) (a b : Expr) : BM Ast.RExpr := do
  let t : Option Ty := match eq with
    | .nat_eq => some .nat | .int_eq => some .int | .char_eq => some .char | .bool_eq => some .bool | _ => none
  let inner ← bCmp eq "==" t a b
  return .prim op (.negOf "!=") [inner]

partial def bPrim (op : IR.Prim) (as : List Expr) (exp : Option Ty) : BM Ast.RExpr := do
  if let some (bits, name) := uintOp? op then
    if let some r ← bUint op bits name as then return r
  if let some (bits, name) := Common.sintOpAny? op then
    if let some r ← bSint op bits name as then return r
    refuseB s!"the signed fixed-width primitive {op.name}"
  if let IR.Prim.float _ := op then
    if let some r ← bFloat op as then return r
  match op, as with
  | .nat_add, [a, b] => bArith op "+" 14 .nat a b
  | .nat_sub, [a, b] => bArith op "-" 14 .nat a b
  | .nat_mul, [a, b] => bArith op "*" 15 .nat a b
  | .nat_div, [a, b] => bArith op "/" 15 .nat a b
  | .nat_mod, [a, b] => bArith op "%" 15 .nat a b
  | .nat_eq, [a, b] => bCmp op "==" (some .nat) a b
  | .nat_lt, [a, b] => bCmp op "<" (some .nat) a b
  | .nat_le, [a, b] => bCmp op "<=" (some .nat) a b
  | .int_add, [a, b] => bArith op "+" 14 .int a b
  | .int_sub, [a, b] => bArith op "-" 14 .int a b
  | .int_mul, [a, b] => bArith op "*" 15 .int a b
  | .int_div, [a, b] => bArith op "/" 15 .int a b
  | .int_mod, [a, b] => bArith op "%" 15 .int a b
  | .int_eq, [a, b] => bCmp op "==" (some .int) a b
  | .int_lt, [a, b] => bCmp op "<" (some .int) a b
  | .int_le, [a, b] => bCmp op "<=" (some .int) a b
  | .bool_and, [a, b] => return .prim op (.infix "&&" 8 8 9) [← bUse a .val (some .bool), ← bUse b .val (some .bool)]
  | .bool_or, [a, b] => return .prim op (.infix "||" 7 7 8) [← bUse a .val (some .bool), ← bUse b .val (some .bool)]
  | .bool_eq, [a, b] => bCmp op "==" (some .bool) a b
  | .enum_eq, [a, b] => bCmp op "==" none a b
  | .char_eq, [a, b] => bCmp op "==" (some .char) a b
  | .bool_not, [.prim .string_eq [a, b]] =>
    if (a matches .lit (.str "")) || (b matches .lit (.str "")) then
      return .prim op (.prefix "!") [← bUse (.prim .string_eq [a, b]) .val (some .bool)]
    let inner ← bCmp .string_eq "==" (some .string) a b
    return .prim op (.negOf "!=") [inner]
  | .bool_not, [.prim eq [a, b]] =>
    match eq with
    | .nat_eq | .int_eq | .char_eq | .bool_eq | .enum_eq => bNegCmp op eq a b
    | _ => return .prim op (.prefix "!") [← bUse (.prim eq [a, b]) .val (some .bool)]
  | .bool_not, [a] => return .prim op (.prefix "!") [← bUse a .val (some .bool)]
  | .index_add, [i, k] => return .prim op (.infix "+" 14 14 15) [← bUse i .val (some .index), ← bUse k .val (some .index)]
  | .index_lt, [i, k] => return .prim op (.infix "<" 9 10 10) [← bUse i .val (some .index), ← bUse k .val (some .index)]
  | .list_done, [xs, i] =>
    return .prim op (.tmpl [.a 1 10, .s " >= ", .a 0 19, .s ".len()"] 9) [← bUse xs .place none, ← bUse i .val (some .index)]
  | .nat_shr, [a, b] => bArith op ">>" 13 .nat a b
  | .nat_shl, [a, b] => bArith op "<<" 13 .nat a b
  | .nat_land, [a, b] => bArith op "&" 12 .nat a b
  | .nat_xor, [a, b] => bArith op "^" 11 .nat a b
  | .nat_lor, [a, b] => bArith op "|" 10 .nat a b
  | .nat_pow, [a, b] => return .prim op (.method "pow") [← bUse a .val (some .nat), ← bUse b .ref (some .nat)]
  | .nat_max, [a, b] => return .prim op (.method "max") [← bUse a .val (some .nat), ← bUse b .val (some .nat)]
  | .nat_min, [a, b] => return .prim op (.method "min") [← bUse a .val (some .nat), ← bUse b .val (some .nat)]
  | .nat_repr, [n] | .int_repr, [n] => return .prim op (.method "to_string") [← bUse n .place none]
  | .int_neg, [a@(.prim .int_of_nat [.lit (.nat n)])] =>
    if n < 2 ^ 63 then
      return .prim op (.tmpl [.s s!"{← useRt "Int"}::from(-", .a 0 1, .s ")"] 19) [← bUse a .opnd (some .int)]
    refuseB "the negation of a literal"
  | .int_neg, [a] => return .prim op (.prefix "-") [← bUse a .opnd (some .int)]
  | .int_of_nat, [a] => do
    let i ← useRt "Int"
    return .prim op (.func s!"{i}::from") [← bUse a .val (some .nat)]
  | .int_to_nat, [a] => return .prim op (.method "to_nat") [← bUse a .place none]
  | .int_nat_abs, [a] => return .prim op (.method "nat_abs") [← bUse a .place none]
  | .string_append, [a, b] =>
    let r ← match b with
      | .lit (.str s) => pure (Ast.RExpr.lit (.str s) (strLit s) 20)
      | _ => bUse b .ref (some .string)
    return .prim op (.infix "+" 14 14 15) [← bUse a .val (some .string), r]
  -- clippy's `comparison_to_empty`: the literal stays in the tree, the template leaves it out
  | .string_eq, [a, b@(.lit (.str ""))] =>
    return .prim op (.tmpl [.a 0 19, .s ".is_empty()"] 19) [← bUse a .place none, ← bUse b .val (some .string)]
  | .string_eq, [a@(.lit (.str "")), b] =>
    return .prim op (.tmpl [.a 1 19, .s ".is_empty()"] 19) [← bUse a .val (some .string), ← bUse b .place none]
  | .string_eq, [a, b] => bCmp op "==" (some .string) a b
  | .string_lt, [a, b] => bCmp op "<" (some .string) a b
  | .char_lt, [a, b] => bCmp op "<" (some .char) a b
  | .char_le, [a, b] => bCmp op "<=" (some .char) a b
  | .index_zero, [] => return .prim op (.tmpl [.s "0"] 20) []
  | .stack_new, [] => return .prim op (.func s!"{← useRt "List"}::new") []
  | .stack_push, [a, x] => return .prim op (.method "push") [← bUse a .val none, ← bArg x (← elemTy a)]
  | .stack_top, [a] => return .prim op (.tmpl [.a 0 19, .s ".last().unwrap()"] 19) [← bUse a .place none]
  | .stack_take, [_] => refuseB "the primitive stack_take (a take of a non-local)"
  | .stack_pop, [a] => return .prim op (.method "pop") [← bUse a .val none]
  | .list_nil, [] | .array_empty, [] => return .prim op (.func s!"{← useRt "List"}::new") []
  | .list_at, [xs, i] =>
    let r : Ast.RExpr := .prim op .index [← bUse xs .place none, ← bUse i .val (some .index)]
    let copy ← match ← elemTy xs with
      | some t => isCopy t
      | none => pure false
    return if copy then r else .clone r
  | .list_append, [a, b] => return .prim op (.method "append") [← bUse a .val none, ← bUse b .val none]
  | .list_reverse, [xs] => return .prim op (.method "reverse") [← bUse xs .val none]
  | .list_length, [.prim .list_nil []] | .array_size, [.prim .array_empty _] => refuseB "the length of an empty list"
  | .list_is_empty, [.prim .list_nil []] | .list_is_empty, [.prim .array_empty _] => refuseB "an empty list is empty"
  | .list_length, [xs] | .array_size, [xs] => return .prim op (.tmpl [.a 0 19, .s ".length()"] 19) [← bUse xs .place none]
  | .list_is_empty, [xs] => return .prim op (.tmpl [.a 0 19, .s ".is_empty()"] 19) [← bUse xs .place none]
  | .option_none, [] => return .prim op (.tmpl [.s "None"] 20) []
  | .prod_fst, [p] => return .prim op (.postfix ".0") [← bUse p .val none]
  | .prod_snd, [p] => return .prim op (.postfix ".1") [← bUse p .val none]
  | .prod_mk, [a, b] =>
    let (ta, tb) := match exp with | some (.prod a b) => (some a, some b) | _ => (none, none)
    let ind := (← read).ind
    let (ra, rb) ← withReader ({ · with ind := ind + 1 }) do pure (← bArg a ta, ← bArg b tb)
    return .prim op .tuple [ra, rb]
  | .option_some, [x] =>
    let it := match exp with | some (.option t) => some t | _ => none
    return .prim op (.func "Some") [← bArg x it]
  | .list_cons, [h, t] =>
    let et ← match exp with
      | some (.list et) | some (.array et) => pure (some et)
      | _ => match ← typeOf t with
        | some (.list et) => pure (some et)
        | _ => pure none
    let h ← bElem h et
    return .prim op (.func s!"{← useRt "List"}::cons") [h, ← bUse t .val (et.map .list)]
  | .array_push, [a, x] =>
    let et ← match exp with
      | some (.list et) | some (.array et) => pure (some et)
      | _ => elemTy a
    return .prim op (.method "push") [← bUse a .val (et.map .array), ← bElem x et]
  | .n53_lit, [.lit (.nat k)] => return .prim op .id [.lit (.nat k) s!"{k}u64" 20]
  | .i53_lit, [.lit (.nat k)] => return .prim op .id [.lit (.nat k) s!"{k}i64" 20]
  | .string_length, [x] => return .prim op (.func (← rtFn "str_length")) [← bUse x .ref none]
  | .set_eq, [a, b] => return .prim op (.infix "==" 9 10 10) [← bUse a .place none, ← bUse b .place none]
  | .string_find_str, [x, p, q] =>
    return .prim op (.func (← rtFn "str_find_str")) [← bUse x .ref none, ← bUse p .ref none, ← bUse q .ref (some .nat)]
  | .string_replace, [x, p, r] =>
    return .prim op (.func (← rtFn "str_replace")) [← bUse x .ref none, ← bUse p .ref none, ← bUse r .ref none]
  | .string_find, [x, p, q] | .string_rev_find, [x, p, q] =>
    let f := if op == .string_find then "str_find" else "str_rev_find"
    let g ← bFnArg p true
    return .prim op (.tmpl [.s s!"{← rtFn f}(", .a 0 1, .s ", ", .grp [.s "&", .a 1 0], .s ", ", .a 2 1, .s ")"] 19)
      [← bUse x .ref none, g, ← bUse q .ref (some .nat)]
  | .string_utf8_size, [x] => return .prim op (.func (← rtFn "str_utf8_size")) [← bUse x .ref none]
  | .string_to_list, [x] => return .prim op (.func (← rtFn "str_chars")) [← bUse x .ref none]
  | .string_of_list, [x] => return .prim op (.tmpl [.a 0 19, .s ".iter().collect::<String>()"] 19) [← bUse x .place none]
  | .string_push, [x, c] => return .prim op (.func (← rtFn "str_push")) [← bUse x .val (some .string), ← bUse c .val (some .char)]
  | .string_contains, [x, p] => return .prim op (.func (← rtFn "str_contains")) [← bUse x .ref none, ← bUse p .ref none]
  | .string_split_on, [x, p] => return .prim op (.func (← rtFn "str_split_on")) [← bUse x .ref none, ← bUse p .ref none]
  | .n53_eq, [x, y] | .i53_eq, [x, y] => bCmp op "==" none x y
  | .n53_lt, [x, y] | .i53_lt, [x, y] => bCmp op "<" none x y
  | .n53_le, [x, y] | .i53_le, [x, y] => bCmp op "<=" none x y
  | .map_empty, [] => return .prim op (.func s!"{← useRt "Map"}::new") []
  | .panic, [m, d] => return .prim op (.func (← rtFn "panic")) [← bUse m .ref none, ← bUse d .val exp]
  | .panic_unless, [c, m, d] =>
    return .prim op (.func (← rtFn "panic_unless")) [← bUse c .val (some .bool), ← bUse m .ref none, ← bUse d .val exp]
  | .map_size, [m] => return .prim op (.tmpl [.a 0 19, .s ".size()"] 19) [← bUse m .place none]
  | .map_is_empty, [m] => return .prim op (.tmpl [.a 0 19, .s ".is_empty()"] 19) [← bUse m .place none]
  | .map_contains, [m, k] => return .prim op (.method "contains_key") [← bUse m .place none, ← bUse k .ref none]
  | .map_get, [m, k] => return .prim op (.method "get_opt") [← bUse m .place none, ← bUse k .ref none]
  | .map_get_present, [m, k] => return .prim op (.method "at") [← bUse m .place none, ← bUse k .ref none]
  | .map_erase, [m, k] => return .prim op (.method "erase") [← bUse m .val none, ← bUse k .ref none]
  | .map_union, [a, b] => return .prim op (.method "union") [← bUse a .val none, ← bUse b .ref none]
  | .map_inter, [a, b] => return .prim op (.method "inter") [← bUse a .val none, ← bUse b .ref none]
  | .map_diff, [a, b] => return .prim op (.method "diff") [← bUse a .val none, ← bUse b .ref none]
  | .list_head, [xs] => return .prim op (.tmpl [.a 0 19, .s ".head()"] 19) [← bUse xs .place none]
  | .list_last, [xs] => return .prim op (.tmpl [.a 0 19, .s ".last()"] 19) [← bUse xs .place none]
  | .list_sum, [xs] => return .prim op (.tmpl [.a 0 19, .s ".sum()"] 19) [← bUse xs .place none]
  | .list_head_d, [xs, d] => return .prim op (.method "head_d") [← bUse xs .place none, ← bUse d .val (← elemTy xs)]
  | .list_contains, [xs, x] => return .prim op (.method "contains") [← bUse xs .place none, ← bUse x .ref (← elemTy xs)]
  | .list_take, [n, xs] =>
    return .prim op (.tmpl [.a 1 19, .s ".take(", .a 0 1, .s ")"] 19) [← bUse n .ref (some .nat), ← bUse xs .val none]
  | .list_dropn, [n, xs] =>
    return .prim op (.tmpl [.a 1 19, .s ".drop(", .a 0 1, .s ")"] 19) [← bUse n .ref (some .nat), ← bUse xs .val none]
  | .list_drop, [xs, i] => return .prim op (.method "skip") [← bUse xs .val none, ← bUse i .val (some .index)]
  | .list_range, [n] => return .prim op (.func s!"{← useRt "List"}::range") [← bUse n .ref (some .nat)]
  | .array_get, [xs, i] => return .prim op (.method "at") [← bUse xs .place none, ← bUse i .ref (some .nat)]
  | .array_get_d, [xs, i, d] =>
    return .prim op (.method "get_d") [← bUse xs .place none, ← bUse i .ref (some .nat), ← bUse d .val (← elemTy xs)]
  | .array_extract, [xs, a, b] =>
    return .prim op (.method "extract") [← bUse xs .val none, ← bUse a .ref (some .nat), ← bUse b .ref (some .nat)]
  | .option_is_some, [o] => return .prim op (.tmpl [.a 0 19, .s ".is_some()"] 19) [← bUse o .place none]
  | .option_is_none, [o] => return .prim op (.tmpl [.a 0 19, .s ".is_none()"] 19) [← bUse o .place none]
  | .string_singleton, [c] => return .prim op (.tmpl [.a 0 19, .s ".to_string()"] 19) [← bUse c .val (some .char)]
  | .char_val, [c] => return .prim op (.func "u32::from") [← bUse c .val (some .char)]
  | .char_of_nat, [n] => return .prim op (.func (← rtFn "char_of_nat")) [← bUse n .ref none]
  | .string_intercalate, [sep, xs] => return .prim op (.func (← rtFn "str_intercalate")) [← bUse sep .ref none, ← bUse xs .ref none]
  | .string_get, [x, p] => return .prim op (.func (← rtFn "str_get")) [← bUse x .ref none, ← bUse p .ref (some .nat)]
  | .string_is_valid, [x, p] => return .prim op (.func (← rtFn "str_is_valid")) [← bUse x .ref none, ← bUse p .ref (some .nat)]
  | .string_prev, [x, p] => return .prim op (.func (← rtFn "str_prev")) [← bUse x .ref none, ← bUse p .ref (some .nat)]
  | .string_extract, [x, a, b] =>
    return .prim op (.func (← rtFn "str_extract")) [← bUse x .ref none, ← bUse a .ref (some .nat), ← bUse b .ref (some .nat)]
  | .map_get_d, [m, k, d] | (IR.Prim.tmap .get_d), [m, k, d] => do
    let (kt, vt) ← mapKV m none
    return .prim op (.method "get_d") [← bUse m .place none, ← bUse k .ref kt, ← bUse d .val vt]
  | .option_get_d, [o, d] => do
    let et ← match ← typeOf o with
      | some (.option t) => pure (some t)
      | _ => pure exp
    let r ← bUse o .val none
    let dd ← bUse d .val et
    let empties := ["List::new()", "rt::List::new()", "String::new()", "Map::new()", "rt::Map::new()"]
    if empties.contains (Ast.exprText 0 dd) then
      return .prim op (.tmpl [.a 0 19, .s ".unwrap_or_default()"] 19) [r, dd]
    return .prim op (.method "unwrap_or") [r, dd]
  | .array_set, [xs, i, x] =>
    return .prim op (.method "set") [← bUse xs .val none, ← bUse i .ref (some .nat), ← bArg x (← elemTy xs)]
  | .char_to_nat, [c] =>
    let n ← useRt "Nat"
    return .prim op (.tmpl [.s s!"{n}::from(u64::from(", .a 0 1, .s "))"] 19) [← bUse c .val (some .char)]
  | .map_insert, [m, k, x] | (IR.Prim.tmap .insert), [m, k, x] => do
    let (kt, vt) ← mapKV m exp
    return .prim op (.method "insert") [← bUse m .val (← mapTyOf m exp), ← bUse k .val kt, ← bUse x .val vt]
  | .map_insert_if_new, [m, k, x] => do
    let (kt, vt) ← mapKV m exp
    return .prim op (.method "insert_if_new") [← bUse m .val (← mapTyOf m exp), ← bUse k .val kt, ← bUse x .val vt]
  | .set_of_list, [xs] =>
    return .prim op (.tmpl [.s s!"{← useRt "Map"}::new().set_insert_many(", .a 0 1, .s ")"] 19) [← bUse xs .val none]
  | .map_of_list, [xs] =>
    return .prim op (.tmpl [.s s!"{← useRt "Map"}::new().insert_many(", .a 0 1, .s ")"] 19) [← bUse xs .val none]
  | .map_insert_many, [m, xs] => return .prim op (.method "insert_many") [← bUse m .val none, ← bUse xs .val none]
  | .set_insert_many, [m, xs] => return .prim op (.method "set_insert_many") [← bUse m .val none, ← bUse xs .val none]
  | .map_keys, [m] | (IR.Prim.tmap .keys), [m] =>
    return .prim op (.tmpl [.a 0 19, .s ".key_list()"] 19) [← bUse m .place none]
  | .map_to_list, [m] | (IR.Prim.tmap .to_list), [m] =>
    return .prim op (.tmpl [.a 0 19, .s ".to_list()"] 19) [← bUse m .place none]
  | .map_values, [m] | (IR.Prim.tmap .values), [m] =>
    return .prim op (.tmpl [.a 0 19, .s ".value_list()"] 19) [← bUse m .place none]
  | (IR.Prim.tmap .min_key), [m] => return .prim op (.tmpl [.a 0 19, .s ".min_key()"] 19) [← bUse m .place none]
  | (IR.Prim.tmap .max_key), [m] => return .prim op (.tmpl [.a 0 19, .s ".max_key()"] 19) [← bUse m .place none]
  | (IR.Prim.tmap .size), [m] => return .prim op (.tmpl [.a 0 19, .s ".size()"] 19) [← bUse m .place none]
  | (IR.Prim.tmap .is_empty), [m] => return .prim op (.tmpl [.a 0 19, .s ".is_empty()"] 19) [← bUse m .place none]
  | (IR.Prim.tmap .contains), [m, k] => return .prim op (.method "contains_key") [← bUse m .place none, ← bUse k .ref none]
  | (IR.Prim.tmap .get), [m, k] => return .prim op (.method "get_opt") [← bUse m .place none, ← bUse k .ref none]
  | (IR.Prim.tmap .erase), [m, k] => return .prim op (.method "erase") [← bUse m .val none, ← bUse k .ref none]
  | .list_foldl, [f, init, xs] =>
    return .prim op (mcall 2 "fold" [1, 0]) [← bFnArg f false, ← bUse init .val exp, ← bUse xs .val none]
  | .list_foldr, [f, init, xs] =>
    return .prim op (mcall 2 "foldr" [1, 0]) [← bFnArg f false, ← bUse init .val exp, ← bUse xs .val none]
  | .list_map, [f, xs] => do
    let pt ← match f with
      | .prim .«&lam» [_, .lambda ((_, t) :: _) _ _] | .lambda ((_, t) :: _) _ _ => pure (some t)
      | _ => match ← typeOf f with
        | some (.fn (t :: _) _) => pure (some t)
        | _ => pure none
    return .prim op (mcall 1 "map" [0]) [← bFnArg f false, ← bUse xs .val (pt.map .list)]
  | .list_filter, [p, xs] => return .prim op (mcall 1 "filter" [0]) [← bFnArg p true, ← bUse xs .val none]
  | .list_filter_map, [f, xs] => return .prim op (mcall 1 "filter_map" [0]) [← bFnArg f false, ← bUse xs .val none]
  | .list_any, [xs, p] => return .prim op (.method "any") [← bUse xs .place none, ← bFnArg p true]
  | .list_all, [xs, p] => return .prim op (.method "all") [← bUse xs .place none, ← bFnArg p true]
  | .list_find, [p, xs] => return .prim op (mcall 1 "find" [0]) [← bFnArg p true, ← bUse xs .place none]
  | .list_partition, [p, xs] => return .prim op (mcall 1 "partition" [0]) [← bFnArg p true, ← bUse xs .val none]
  | .list_zip_with, [f, xs, ys] =>
    return .prim op (mcall 1 "zip_with" [2, 0]) [← bFnArg f false, ← bUse xs .val none, ← bUse ys .val none]
  | .list_map_idx, [f, xs] => return .prim op (mcall 1 "map_idx" [0]) [← bFnArg f false, ← bUse xs .val none]
  | .list_merge_sort, [xs, le] => return .prim op (.method "merge_sort") [← bUse xs .val none, ← bFnArg le false]
  | .array_modify, [xs, i, f] =>
    return .prim op (.method "modify") [← bUse xs .val none, ← bUse i .ref (some .nat), ← bFnArg f false]
  | .option_map, [f, o] =>
    if isIdLam f then return .prim op (.tmpl [.a 1 19] 19) [← bFnArg f false, ← bUse o .val none]
    let g ← bFnArg f false
    return .prim op (mcall 1 "map" [0]) [g, ← bUse o .val none]
  | .map_alter, [m, k, f] => return .prim op (.method "alter") [← bUse m .val none, ← bUse k .val none, ← bFnArg f false]
  | .map_modify, [m, k, f] => return .prim op (.method "modify") [← bUse m .val none, ← bUse k .val none, ← bFnArg f false]
  | .map_filter, [f, m] => return .prim op (mcall 1 "filter" [0]) [← bFnArg f true, ← bUse m .val none]
  | .map_all, [m, f] => return .prim op (.method "all") [← bUse m .place none, ← bFnArg f true]
  | .map_any, [m, f] => return .prim op (.method "any") [← bUse m .place none, ← bFnArg f true]
  | .set_filter, [f, m] => return .prim op (mcall 1 "set_filter" [0]) [← bFnArg f true, ← bUse m .val none]
  | .set_all, [m, f] => return .prim op (.method "set_all") [← bUse m .place none, ← bFnArg f true]
  | .set_any, [m, f] => return .prim op (.method "set_any") [← bUse m .place none, ← bFnArg f true]
  | .array_foldl, [f, init, xs, a, b] =>
    return .prim op (mcall 2 "fold_range" [1, 0, 3, 4])
      [← bFnArg f false, ← bUse init .val exp, ← bUse xs .val none, ← bUse a .ref (some .nat), ← bUse b .ref (some .nat)]
  | .array_any, [xs, f, a, b] =>
    return .prim op (mcall 0 "any_range" [1, 2, 3])
      [← bUse xs .place none, ← bFnArg f true, ← bUse a .ref (some .nat), ← bUse b .ref (some .nat)]
  | .array_all, [xs, f, a, b] =>
    return .prim op (mcall 0 "all_range" [1, 2, 3])
      [← bUse xs .place none, ← bFnArg f true, ← bUse a .ref (some .nat), ← bUse b .ref (some .nat)]
  | .array_filter, [f, xs, a, b] =>
    return .prim op (mcall 1 "filter_range" [0, 2, 3])
      [← bFnArg f true, ← bUse xs .val none, ← bUse a .ref (some .nat), ← bUse b .ref (some .nat)]
  | (IR.Prim.tmap .foldl), [f, init, m] =>
    return .prim op (mcall 2 "foldl" [1, 0]) [← bFnArg f false, ← bUse init .val none, ← bUse m .place none]
  | (IR.Prim.tmap .set_foldl), [f, init, m] =>
    return .prim op (mcall 2 "foldl_keys" [1, 0]) [← bFnArg f false, ← bUse init .val none, ← bUse m .place none]
  | (IR.Prim.tmap .filter), [f, m] => return .prim op (mcall 1 "filter" [0]) [← bFnArg f true, ← bUse m .val none]
  | (IR.Prim.tmap .set_filter), [f, m] => return .prim op (mcall 1 "filter_keys" [0]) [← bFnArg f true, ← bUse m .val none]
  | (IR.Prim.tmap .all), [m, f] => return .prim op (.method "all") [← bUse m .place none, ← bFnArg f true]
  | (IR.Prim.tmap .any), [m, f] => return .prim op (.method "any") [← bUse m .place none, ← bFnArg f true]
  | (IR.Prim.tmap .set_all), [m, f] => return .prim op (.method "all_keys") [← bUse m .place none, ← bFnArg f true]
  | (IR.Prim.tmap .set_any), [m, f] => return .prim op (.method "any_keys") [← bUse m .place none, ← bFnArg f true]
  | (IR.Prim.tmap .empty), [a] => return .prim op (.tmpl [.s s!"{← useRt "TreeMap"}::new()"] 19) [← bUse a .val none]
  | (IR.Prim.tmap .set_of_list), [a, xs] =>
    return .prim op (.tmpl [.s s!"{← useRt "TreeMap"}::of_keys(", .a 1 1, .s ")"] 19) [← bUse a .val none, ← bUse xs .val none]
  | (IR.Prim.tmap .of_list), [a, xs] =>
    return .prim op (.tmpl [.s s!"{← useRt "TreeMap"}::of_list(", .a 1 1, .s ")"] 19) [← bUse a .val none, ← bUse xs .val none]
  | .except_ok, [x] =>
    let t := match exp with | some (.except _ a) => some a | _ => none
    return .prim op (.func "Ok") [← bArg x t]
  | .except_error, [x] =>
    let t := match exp with | some (.except e _) => some e | _ => none
    return .prim op (.func "Err") [← bArg x t]
  | .list_replicate, [n, a] =>
    return .prim op (.func s!"{← useRt "List"}::replicate") [← bUse n .ref (some .nat), ← bUse a .val none]
  | .array_to_list, [xs] => return .prim op .id [← bUse xs .val exp]
  | .array_to_list_aux, [xs, acc] => return .prim op (mcall 1 "append" [0]) [← bUse xs .val none, ← bUse acc .val none]
  | .list_zip, [xs, ys] => return .prim op (.method "zip") [← bUse xs .val none, ← bUse ys .val none]
  | .list_zip_idx, [xs, k] => return .prim op (.method "zip_idx") [← bUse xs .val none, ← bUse k .ref (some .nat)]
  | .list_erase_idx, [xs, i] => return .prim op (.method "erase_idx") [← bUse xs .val none, ← bUse i .ref (some .nat)]
  | .array_erase_idx_bang, [xs, i] =>
    return .prim op (.method "erase_idx_bang") [← bUse xs .val none, ← bUse i .ref (some .nat)]
  | .string_to_utf8, [x] => return .prim op (.func (← rtFn "str_utf8")) [← bUse x .ref none]
  | .n53_add, [x, y] => return .prim op (.func (← useRt "add_n53")) [← bUse x .val (some (.bounded false)), ← bUse y .val (some (.bounded false))]
  | .n53_sub, [x, y] => return .prim op (.func (← useRt "sub_n53")) [← bUse x .val (some (.bounded false)), ← bUse y .val (some (.bounded false))]
  | .n53_mul, [x, y] => return .prim op (.func (← useRt "mul_n53")) [← bUse x .val (some (.bounded false)), ← bUse y .val (some (.bounded false))]
  | .n53_div, [x, y] => return .prim op (.func (← useRt "div_n53")) [← bUse x .val (some (.bounded false)), ← bUse y .val (some (.bounded false))]
  | .n53_mod, [x, y] => return .prim op (.func (← useRt "mod_n53")) [← bUse x .val (some (.bounded false)), ← bUse y .val (some (.bounded false))]
  | .i53_add, [x, y] => return .prim op (.func (← useRt "add_i53")) [← bUse x .val (some (.bounded true)), ← bUse y .val (some (.bounded true))]
  | .i53_sub, [x, y] => return .prim op (.func (← useRt "sub_i53")) [← bUse x .val (some (.bounded true)), ← bUse y .val (some (.bounded true))]
  | .i53_mul, [x, y] => return .prim op (.func (← useRt "mul_i53")) [← bUse x .val (some (.bounded true)), ← bUse y .val (some (.bounded true))]
  | .i53_div, [x, y] => return .prim op (.func (← useRt "div_i53")) [← bUse x .val (some (.bounded true)), ← bUse y .val (some (.bounded true))]
  | .i53_mod, [x, y] => return .prim op (.func (← useRt "mod_i53")) [← bUse x .val (some (.bounded true)), ← bUse y .val (some (.bounded true))]
  | .n53_of_nat, [x] => return .prim op (.func (← useRt (IR.Prim.name .n53_of_nat))) [.borrow (← bUse x .place none)]
  | .i53_of_int, [x] => return .prim op (.func (← useRt (IR.Prim.name .i53_of_int))) [.borrow (← bUse x .place none)]
  | .n53_to_nat, [x] => return .prim op (.func s!"{← useRt "Nat"}::from") [← bUse x .val (some (.bounded false))]
  | .i53_to_int, [x] => return .prim op (.func s!"{← useRt "Int"}::from") [← bUse x .val (some (.bounded true))]
  | .n53_to_i53, [x] => return .prim op (.func (← useRt (IR.Prim.name .n53_to_i53))) [← bUse x .val (some (.bounded false))]
  | .i53_to_n53, [x] => return .prim op (.func (← useRt (IR.Prim.name .i53_to_n53))) [← bUse x .val (some (.bounded true))]
  | .i53_neg, [x] => return .prim op (.func (← useRt "neg_i53")) [← bUse x .val (some (.bounded true))]
  | .n53_min, [x, y] | .i53_min, [x, y] =>
    return .prim op (.method "min") [← bUse x .val (some (.bounded false)), ← bUse y .val (some (.bounded false))]
  | .n53_max, [x, y] | .i53_max, [x, y] =>
    return .prim op (.method "max") [← bUse x .val (some (.bounded false)), ← bUse y .val (some (.bounded false))]
  | _, _ => refuseB s!"the primitive {op.name}"

/-- The tree arms `ts` in the order of the IR's `arms` (the tree is checked arm by arm). -/
partial def inIrOrder (arms : List Arm) (ts : List Ast.RArm) : List Ast.RArm :=
  arms.filterMap fun | .mk n _ _ => ts.find? fun | .mk c .. => c == n

/-- A block's statements (`block`, `stmt`); in `.tail`/`.value` mode its last statement is its value. -/
partial def bStmts (b : List Stmt) (m : BMode) (ind : Nat) : BM (List Ast.RStmt) := do
  let n := b.length
  -- join point variables initialised by the statement that assigns them (`block`)
  let arr := b.toArray
  let mut inits : Std.HashMap Nat (List String) := {}
  let mut skip : Std.HashSet Nat := {}
  for i in [0:arr.size] do
    let Stmt.declare nm _ := (arr[i]! : Stmt) | continue
    if skip.contains i then continue
    let mut j := i + 1
    while j < arr.size && !(assignTargets [arr[j]!]).contains nm do
      j := j + 1
    if j >= arr.size || inits.contains j then continue
    let some (some ts) := termB [arr[j]!] | continue
    if !ts.contains nm then continue
    -- every target declared here, before `j`, and not assigned after it
    let decls := (List.range j).filter fun k => match arr[k]! with
      | .declare mm _ => ts.contains mm
      | _ => false
    if decls.length != ts.length then continue
    if !(assignTargets (arr.toList.drop (j + 1))).toList.all (!ts.contains ·) then continue
    inits := inits.insert j ts
    for k in decls do skip := skip.insert k
  let mut out : Array Ast.RStmt := #[]
  for i in [0:n] do
    let st := arr[i]!
    let mi := if i + 1 == n then m else BMode.stmt
    match inits[i]? with
    | some ts =>
      let ids ← ts.mapM fun x => localId x
      let pat := match ids with | [x] => x | _ => s!"({", ".intercalate ids})"
      match st with
      | .if_ .. | .match_ .. =>
        let r ← withReader ({ · with ind }) (bStmt st (.value ts) ind)
        out := out.push (match r with
          | .if_ _ c t e => .if_ (some pat) c t e
          | .match_ _ sc ty arms d => .match_ (some pat) sc ty arms d
          | r => r)
      | .assign ats =>
        let env := (← read).env
        out := out.push (.assignJoin pat (← ats.mapM fun (nm, e) => do pure ⟨nm, ← localId nm, ← bArg e env[nm]?⟩))
      | _ => refuseB "a join point initialised by something else"
    | none =>
      match st with
      | .declare nm t =>
        let mutable := (loopAssigned (arr.toList.drop (i + 1))).contains nm
        let tt ← if skip.contains i then pure "" else ty t
        out := out.push (.declare nm (← localId nm) t mutable tt)
      | _ => out := out.push (← withReader ({ · with ind }) (bStmt st mi ind))
  return out.toList

partial def bStmt (s : Stmt) (m : BMode) (ind : Nat) : BM Ast.RStmt := do
  match s with
  | .let_ n t e =>
    let id ← localId n
    if (← read).localFns.contains n then
      match e with
      | .prim .«&lam» [_, .lambda ps r b] | .lambda ps r b =>
        let params ← ps.mapM fun (p, t) => do pure s!"{← paramName p b}: {← ty t}"
        return .let_ n id t false "" (.lam ps r (← bLamBody r b) (.bar params))
      | _ => pure ()
    -- a function value is cast to `Arc<dyn Fn>`
    match e with
    | .prim .«&lam» [.lit (.str pre), .lambda ps r b] => return .let_ n id t false "" (← bArcLambda ps r b pre true)
    | .lambda ps r b => return .let_ n id t false "" (← bArcLambda ps r b "" true)
    | _ => pure ()
    let annot ← if needsAnnot e then (do pure s!": {← ty t}") else pure ""
    return .let_ n id t false annot (← bArg e (some t))
  | .var_ n t e =>
    let id ← localId n
    let annot ← if needsAnnot e then (do pure s!": {← ty t}") else pure ""
    return .let_ n id t true annot (← bArg e (some t))
  | .declare .. => refuseB "a join point"
  | .match_ d mty@(.named n _) arms dflt =>
    -- `matchExpr`'s plain form for a user type; what it rewrites (`matches!`, an unboxed field) is refused
    let decl := (← read).types[n]?
    let tn ← useSymbol n
    let ctors : List (String × List Field) := match decl with
      | some (.enum _ cs _) => cs.map (·, [])
      | some (.union _ _ cs) => cs.map fun c => (c.name, c.fields)
      | _ => []
    if ctors.isEmpty then refuseB "a match on a type with no constructors"
    let covered := ctors.all fun (c, _) => arms.any fun | .mk a _ _ => a == c
    if covered && dflt.isSome then refuseB "a default arm after every constructor"
    if !covered && dflt.isNone then refuseB "a partial match"
    let anyBind := arms.any fun | .mk _ bs b => !(usedBinds bs b).isEmpty
    let scrut ← if anyBind then bUse d .val none else bUse d .place none
    let mut rarms : Array Ast.RArm := #[]
    for .mk c bs b in arms do
      -- a `Box`ed field is unboxed where it is bound
      let mut pre : List String := []
      for (f, l) in usedBinds bs b do
        if ← isBoxed n c f then
          let lid ← localId l
          pre := pre ++ [s!"let {lid} = {← useRt "Rec"}::unwrap_or_clone({lid});"]
      let fs := ((ctors.find? (·.1 == c)).map (·.2)).getD []
      let used := usedBinds bs b
      let pat ← if fs.isEmpty then pure s!"{tn}::{ctorName c}"
        else if used.isEmpty then pure s!"{tn}::{ctorName c} \{ .. }"
        else do
          let parts ← used.mapM fun (f, l) => do
            let lid ← localId l
            pure (if lid == member f then lid else s!"{member f}: {lid}")
          let rest := if used.length < fs.length then [".."] else []
          pure s!"{tn}::{ctorName c} \{ {", ".intercalate (parts ++ rest)} }"
      rarms := rarms.push (.mk c bs pat pre (← bStmts b m (ind + 2)))
    let dflt' ← match dflt with
      | some b => do pure (some (← bStmts b m (ind + 2)))
      | none => pure none
    return .match_ none scrut mty rarms.toList dflt'
  | .match_ d mty@(.option _et) arms dflt =>
    -- `matchExpr`'s plain form for an option: `match o { None => …, Some(x) => … }`
    let armOf' (c : String) : List (String × String) × List Stmt :=
      match arms.find? (fun | .mk n _ _ => n == c) with
      | some (.mk _ bs b) => (bs, b)
      | none => ([], dflt.getD [.unreachable_])
    let (_, noneB) := armOf' "none"
    let (sbs, someB) := armOf' "some"
    match usedBinds sbs someB with
    | [] =>
      if arms.length != 2 || dflt.isSome then refuseB "a match on an option with a default arm"
      let scrut ← bUse d .place none
      let noneA ← bStmts noneB m (ind + 1)
      let someA ← bStmts someB m (ind + 1)
      return .match_ none scrut mty (inIrOrder arms [Ast.RArm.mk "none" [] "" [] noneA, .mk "some" sbs "" [] someA]) none
    | (_, l) :: _ =>
      if arms.length != 2 || dflt.isSome then refuseB "a match on an option with a default arm"
      let lid ← localId l
      let scrut ← bUse d .val none
      let nonePat := "None"
      let somePat := s!"Some({lid})"
      let rarms ← arms.mapM fun (a : Arm) => match a with
        | .mk c bs b => do pure (Ast.RArm.mk c bs (if c == "none" then nonePat else somePat) [] (← bStmts b m (ind + 2)))
      -- the arms in the order `None`, `Some`
      let _ := noneB
      return .match_ none scrut mty rarms none
  | .match_ d mty@(.except ..) arms dflt =>
    -- `matchExpr`'s plain form for an except: `match r { Ok(a) => …, Err(e) => … }`
    let armOf' (c : String) : List (String × String) × List Stmt :=
      match arms.find? (fun | .mk n _ _ => n == c) with
      | some (.mk _ bs b) => (bs, b)
      | none => ([], dflt.getD [.unreachable_])
    let (obs, okB) := armOf' "ok"
    let (ebs, errB) := armOf' "error"
    if arms.length != 2 || dflt.isSome then refuseB "a match on an except with a default arm"
    let okU := usedBinds obs okB
    let errU := usedBinds ebs errB
    let pat (c : String) (u : List (String × String)) : BM String := do
      match u with
      | (_, l) :: _ => return s!"{c}({← localId l})"
      | [] => return s!"{c}(_)"
    let scrut ← if okU.isEmpty && errU.isEmpty then bUse d .place none else bUse d .val none
    let okA ← bStmts okB m (ind + 2)
    let errA ← bStmts errB m (ind + 2)
    let okP ← pat "Ok" okU
    let errP ← pat "Err" errU
    return .match_ none scrut mty (inIrOrder arms [Ast.RArm.mk "ok" obs okP [] okA, .mk "error" ebs errP [] errA]) none
  | .match_ d (.list et) arms dflt =>
    -- `matchExpr`'s list form: `if xs.is_empty() { nil } else { let head = xs[0].clone(); … }`
    let armOf' (c : String) : List (String × String) × List Stmt :=
      match arms.find? (fun | .mk n _ _ => n == c) with
      | some (.mk _ bs b) => (bs, b)
      | none => ([], dflt.getD [.unreachable_])
    let (_, nilB) := armOf' "nil"
    let (cbs, consB) := armOf' "cons"
    let used := usedBinds cbs consB
    let some dx := (match unkeep d with | .var x => some x | _ => none) | refuseB "a match on a list that is not a variable"
    if arms.length != 2 || dflt.isSome then refuseB "a match on a list with a default arm"
    let headOnly := match used, consB, m with
      | [("head", h)], [.return_ e], .tail | [("head", h)], [.assign [(_, e)]], .value [_] =>
        (match unkeep e with | .var x => x == h | _ => false)
      | _, _, _ => false
    let mut pre : List String := []
    if headOnly then
      let copy ← isCopy et
      pre := [s!"\x01{← localId dx}[0]{if copy then "" else ".clone()"}"]
    for (f, l) in (if headOnly then [] else used) do
      let lid ← localId l
      if f == "head" then
        let copy ← isCopy et
        pre := pre ++ [s!"let {lid} = {← localId dx}[0]{if copy then "" else ".clone()"};"]
      else
        pre := pre ++ [s!"let {lid} = {← v d none 19}.skip(1);"]
    let scrut ← bUse d .place none
    let nilA ← bStmts nilB m (ind + 1)
    let consA ← bStmts consB m (ind + 1)
    return .match_ none scrut (.list et) (inIrOrder arms [.mk "nil" [] "nil" [] nilA, .mk "cons" cbs "cons" pre consA]) none
  | .match_ _ t _ _ => refuseB s!"a match on {match t with | .option _ => "an option" | .list _ => "a list" | .except .. => "an except" | .named .. => "a user type" | _ => "something else"}"
  | .assign ts =>
    let env := (← read).env
    if let .value tgs := m then
      if ts.map (·.1) == tgs then
        return .assignVal (← ts.mapM fun (n, e) => do pure ⟨n, ← localId n, ← bArg e env[n]?⟩)
    match ts with
    | [(n, .prim .index_add [i, k])] =>
      if (match unkeep i with | .var x => x == n | _ => false) then
        return .addAssign n (← localId n) (← bUse k .val (some .index))
      return .assign [⟨n, ← localId n, ← bUse (.prim .index_add [i, k]) .val (some .index)⟩]
    | [(n, e)] => return .assign [⟨n, ← localId n, ← bArg e env[n]?⟩]
    | _ => return .assign (← ts.mapM fun (n, e) => do pure ⟨n, ← localId n, ← bArg e env[n]?⟩)
  | .continue_ => return .continue_
  | .return_ e => return .ret (m == .tail) (← bArg e (← read).retTy)
  | .unreachable_ => return .unreachable (m != .stmt)
  | .loop b => return .loop (← bStmts b .stmt (ind + 1))
  | .if_ c t e =>
    if t.isEmpty then refuseB "an empty then-branch"
    return .if_ none (← bUse c .val (some .bool)) (← bStmts t m (ind + 1)) (← bStmts e m (ind + 1))
end

mutual
/-- `stack_take s` (the fused `stack_top` and `stack_pop` of `takeTops`) as the two statements again:
the tree is built from, and checked against, the IR before the fusion, and its printer writes the
two as `s.take_last()`. -/
partial def untakeE : Expr → Expr
  | .prim op as => .prim op (as.map untakeE)
  | .call f as => .call f (as.map untakeE)
  | .apply f as => .apply (untakeE f) (as.map untakeE)
  | .field e f => .field (untakeE e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, untakeE e))
  | .lambda ps r b => .lambda ps r (untakeB b)
  | e => e

partial def untakeB : List Stmt → List Stmt
  | [] => []
  | .let_ v t (.prim .stack_take [a]) :: rest =>
    match unkeep a with
    | .var s => .let_ v t (.prim .stack_top [a]) :: .assign [(s, .prim .stack_pop [.var s])] :: untakeB rest
    | _ => .let_ v t (.prim .stack_take [a]) :: untakeB rest
  | .var_ v t (.prim .stack_take [a]) :: rest =>
    match unkeep a with
    | .var s => .var_ v t (.prim .stack_top [a]) :: .assign [(s, .prim .stack_pop [.var s])] :: untakeB rest
    | _ => .var_ v t (.prim .stack_take [a]) :: untakeB rest
  | st :: rest => untakeS st :: untakeB rest

partial def untakeS : Stmt → Stmt
  | .let_ n t e => .let_ n t (untakeE e)
  | .var_ n t e => .var_ n t (untakeE e)
  | .assign ts => .assign (ts.map fun (n, e) => (n, untakeE e))
  | .match_ sc t arms d =>
    .match_ (untakeE sc) t (arms.map fun (a : Arm) => match a with | .mk c bs b => .mk c bs (untakeB b)) (d.map untakeB)
  | .if_ c t e => .if_ (untakeE c) (untakeB t) (untakeB e)
  | .loop b => .loop (untakeB b)
  | .return_ e => .return_ (untakeE e)
  | st => st
end

/-- The text of a function body printed from its tree when there is a tree,
`chkFn` accepts it against the function's IR, and it is the very text
`block` printed (`legacy`); else `legacy`. Builds in a state of its own, so a
refused build leaves no import behind. -/
def astBody (orig f : FnDecl) (rname : String) (body : List Stmt) (legacy : String) : PM String := do
  let st0 ← get
  let body := untakeB body
  let r ← (bStmts body .tail 1).run
  set st0
  let name := f.name.toString
  match r with
  | .error why =>
    modify fun st => { st with astLog := st.astLog.push s!"{name}\trefused\t{why}" }
    return legacy
  | .ok rs =>
    let rf : Ast.RFn := ⟨f.name, f.params, f.ret, rs⟩
    if !Ast.chkFn rf { f with body } then
      modify fun st => { st with astLog := st.astLog.push s!"{name}\trejected\tchkFn" }
      return legacy
    if Ast.pBlock rs 1 != legacy then
      let a := (Ast.pBlock rs 1).splitOn "\n"
      let b := legacy.splitOn "\n"
      let d := (a.zip b).find? (fun (x, y) => x != y)
      let note := match d with
        | some (x, y) => s!"tree: {x.trimAscii} | block: {y.trimAscii}"
        | none => s!"{a.length} lines against {b.length}"
      modify fun st => { st with astLog := st.astLog.push s!"{name}\ttext\t{note}" }
      return legacy
    let same := (Ast.eraseB body).map (fun st => (Stmt.toJson st).compress) ==
      orig.body.map (fun st => (Stmt.toJson st).compress)
    modify fun st => { st with astLog := st.astLog.push s!"{name}\taccepted\t{if same then "original" else "prepared"}\t{rname}\t{Ast.canonB rs}" }
    modify fun st => { st with astTrees := st.astTrees.push rf }
    return Ast.pBlock rs 1

def fnDecl (f : FnDecl) : PM String := do
  let orig := f
  -- `N` and `n` are both `n` in Rust
  let f := markRecursionOnly (f.uniqueLocals (localIdent (← read).fnIdents))
  let body0 := normB (inlineProjections (rebuildNullary (← read).types f.body))
  let body0 := nameTemps (← read).fnIdents f.params body0
  let env0 : Std.HashMap String Ty := f.params.foldl (fun m (n, t) => m.insert n t) {}
  let fnIdents := (← read).fnIdents
  let names := (bindsB (refsB {} body0) body0).fold (init := ({} : VSet)) fun s n =>
    s.insert (localIdent fnIdents n)
  let names := f.params.foldl (fun s (n, _) => s.insert (localIdent fnIdents n)) names
  let body0 ← withReader ({ · with env := ← collectEnv body0 env0 }) do
    pure (← (hoistB body0).run' { used := names })
  let cl := localClosures body0
  let borrowed := (← read).borrowed
  let bs := borrowed.getD f.name []
  let refParams : VSet := f.params.zipIdx.foldl (init := {}) fun s ((n, t), i) =>
    if bs.contains i && t == .string then s.insert n else s
  -- borrowed parameters of other types: `&T`, read in place, never moved
  let refLocals : VSet := f.params.zipIdx.foldl (init := {}) fun s ((n, t), i) =>
    if bs.contains i && t != .string then s.insert n else s
  -- a borrowed parameter (a `&T` or `&str` reference for the whole call) can
  -- never be moved out of: both kinds are `pinned`, so `movable` never emits
  -- a move for one. (`refLocals` is in the analysis already; `refParams`
  -- (String `&str`) is added so that a borrow never outlives a move of the
  -- same value (Rust `E0505`): defensively, even a parameter the analysis
  -- classifies read-only is never mutated or moved. audit/rs, the
  -- borrow-vs-move class. -/
  let pinned := refLocals.fold (init := refParams) (fun s p => s.insert p)
  let (_, body) := liveBlock { cl, borrowed, pinned } body0 {} {}
  let env0 := f.params.foldl (fun m (n, t) => m.insert n t) {}
  let env ← collectEnv body env0
  let localFns := cl.fold (fun s n _ => s.insert n) {}
  withReader ({ · with env, localFns, retTy := f.ret, refParams, refLocals }) do
    let name ← useSymbol f.name
    let used := countBlock none {} body
    let assigned := assignTargets body
    let ps ← f.params.mapM fun (n, t) => do
      let id ← localId n
      let id := if used.contains n then id else "_" ++ id
      if refParams.contains n then return s!"{id}: &str"
      if refLocals.contains n then return s!"{id}: &{← ty t}"
      let id := if assigned.contains n then "mut " ++ id else id
      pure s!"{id}: {← ty t}"
    let static := (← read).staticFns.contains f.name || hasLambda f.body ||
      f.params.any (fun (_, t) => hasFnTy t) || hasFnTy f.ret
    let gen := typeParams (← read).typeIdents f.typeParams (if static then ": Clone + Send + Sync + 'static" else ": Clone")
    let ret ← if f.ret == .unit then pure "" else do pure s!" -> {← ty f.ret}"
    let src := match f.source with
      | some l => s!" ({l.file}:{l.line})"
      | none => ""
    let vis := if (← read).mod.isHidden f.name then "pub(crate)" else "pub"
    -- the Lean docstring first (audit/rs R15)
    let doc := match f.doc with
      | some d =>
        let ls := (d.trimAscii.toString.splitOn "\n").map fun (l : String) =>
          if l.trimAscii.isEmpty then "///" else s!"/// {l.trimAsciiEnd.toString}"
        "\n".intercalate ls ++ "\n///\n"
      | none => ""
    -- what the proofs said (erased here): a caller must keep it (audit/rs R13)
    let req := if f.requires.isEmpty then "" else
      "/// Requires (proved in Lean, erased here and not checked: a call outside it may panic or give a wrong result):\n" ++
      String.join (f.requires.map fun r => s!"/// - `{r}`\n") ++ "///\n"
    -- the contract block (`gen --proofs`)
    let contract := String.join ((Common.docLines f).map fun l => s!"/// {l}\n")
    return s!"{doc}{req}/// Lean: `{f.name}`{src}\n{contract}{vis} fn {name}{gen}({", ".intercalate ps}){ret} \{\n{← astBody orig f name body (← block body 1 .tail)}}\n"

/-- The first line after a generated file's `//!` header: rustfmt leaves
the file as leanto wrote it (`cargo fmt`, or an editor formatting on save,
would otherwise rewrite generated code, which `leanto gen` would then
change back). Stable Rust: `rustfmt` is a `cfg` only rustfmt sets. -/
def rustfmtSkip : String := "#![cfg_attr(rustfmt, rustfmt::skip)]\n"

/-! ## Workflow trace recorders (docs/workflows.md, proposals/recorders.md) -/

/-- The symbol of the trace recorder of workflow `n` (`workflow_recorder`). -/
def recorderSym (n : Name) : Name := .str n "«leanto recorder»"

/-- The trace recorder of workflow `f` (`Common.workflows`' types `args`):
`workflow_recorder()`, a `WorkflowRecorder` over the workflow's `start` and
`resume` (`workflow()`'s), with the codecs of its input, step and response. -/
def recorderDecl (f : FnDecl) (args : List Ty) : PM String := do
  let [i, s, r, p, a] := args | return ""
  let some name := (← read).symbols[recorderSym f.name]?.map (·.ident) | return ""
  let recorderT ← useRt "WorkflowRecorder"
  let step : Ty := .named `Leanto.Step [s, r, a]
  let wf ← useSymbol f.name
  let tys := ", ".intercalate [← ty i, ← ty s, ← ty p, ← ty step]
  return s!"/// A trace recorder of the workflow `{f.name}` (docs/workflows.md): its `start` and\n" ++
    s!"/// `resume`, recording the trace `leanto replay` reads.\n" ++
    s!"pub fn {name}() -> {recorderT}<{tys}> \{\n" ++
    s!"    let w = {wf}();\n" ++
    s!"    {recorderT}::new({strLit f.name.toString}, w.start, w.resume, {← codecOf [] true i}, {← codecOf [] true step}, {← codecOf [] true p})\n" ++
    "}\n"

/-- The text of a module, and the tree builder's log (`St.astLog`). -/
def printModuleLog (m : Module) (ctx : Ctx) : String × Array String × Array Ast.RFn :=
  let body : PM String := do
    let ts ← m.types.mapM typeDecl
    let cs ← (m.types.filter ((← read).codable.contains ·.name)).mapM codecDecl
    -- the API JSON codecs (`--json api`) after the canonical ones
    let apis ← if (← read).apiCodecs then
        (m.types.filter ((← read).codable.contains ·.name)).mapM fun d =>
          withReader (fun c => { c with api := true }) (codecDecl d)
      else pure []
    let fs ← m.fns.mapM fnDecl
    let rs ← (Common.workflows m (← read).codable.contains).mapM fun (f, args) => recorderDecl f args
    return "\n".intercalate (ts ++ cs ++ apis ++ fs ++ rs)
  let (body, st) := (body.run ctx).run {}
  let rtNames := sortStrs (st.rtNames.toList.filter (· != "self"))
  let rtItems := (if st.rtNames.contains "self" then ["self"] else []) ++ rtNames
  let rtUse := match rtItems with
    | [] => []
    | [x] => [s!"use crate::rt::{x};"]
    | xs => [s!"use crate::rt::\{{", ".intercalate xs}};"]
  let arcUse := if st.usesArc then ["use std::sync::Arc;"] else []
  let imports := (st.imports.toList.toArray.qsort (fun a b => a.1.lt b.1)).toList.map fun (mod, ids) =>
    let ids := sortStrs ids.toList
    match ids with
    | [x] => s!"use {modRust mod}::{x};"
    | _ => s!"use {modRust mod}::\{{", ".intercalate ids}};"
  let uses := arcUse ++ rtUse ++ imports
  let header := s!"//! @generated by leanto from `{m.name}`. Do not edit.\n{rustfmtSkip}"
  (header ++ (if uses.isEmpty then "" else "\n" ++ "\n".intercalate uses ++ "\n") ++ "\n" ++ body, st.astLog, st.astTrees)

def printModule (m : Module) (ctx : Ctx) : String := (printModuleLog m ctx).1

/-- `pub mod` declarations for a set of module paths, nested. A module that
has a file and submodules (`Foo` and `Foo.Bar`) is `pub mod foo;` here, and
its file `foo.rs` declares the submodules (`subModTree`), which then live in
`foo/bar.rs`: the module is `crate::foo` and `crate::foo::bar`, as `modRust`
names them. -/
partial def modTree (paths : List (List String)) (ind : Nat) : String :=
  let heads := sortStrs (paths.filterMap (·.head?)).eraseDups
  String.join (heads.map fun h =>
    let subs := paths.filterMap fun p => match p with
      | x :: rest => if x == h && !rest.isEmpty then some rest else none
      | [] => none
    let pad := padOf ind
    if paths.any (· == [h]) then s!"{pad}pub mod {h};\n"
    else s!"{pad}pub mod {h} \{\n{modTree subs (ind + 1)}{pad}}\n")

/-- The submodule declarations in the file of module `m` (see `modTree`). -/
def subModTree (m : Name) (mods : Array Module) : String :=
  let p := modPath m
  let subs := mods.toList.filterMap fun o =>
    let q := modPath o.name
    if q.length > p.length && q.take p.length == p then some (q.drop p.length) else none
  if subs.isEmpty then "" else "\n" ++ modTree subs 0

/-- Does generated module source `src` use anything of the runtime behind
its `bigint` feature: the `Nat` and `Int` types, or a function or method that
takes or returns one? Conservative: a false positive only adds the
num-* crates, a false negative would not compile. -/
def usesBigint (src : String) : Bool :=
  -- the identifiers `Nat` and `Int` (not `UInt64`, `Interval`, …)
  let ident (c : Char) := c.isAlphanum || c == '_'
  let (found, word) := src.toList.foldl (init := (false, ""))
    fun (found, w) c => if ident c then (found, w.push c) else (found || w == "Nat" || w == "Int", "")
  found || word == "Nat" || word == "Int" ||
    -- a `Nat`/`Int` that never appears by name: a gated function's result
    -- (a gated method's `Nat` argument always comes from one of these, or
    -- from a literal, parameter or field that names the type)
    -- (the string position functions all take or give a `Nat` offset,
    -- which code on positions alone never names)
    ["str_length(", "str_utf8_size(", "str_get(", "str_is_valid(", "str_prev(", "str_extract(",
     "str_find(", "str_rev_find(", "str_find_str(", "char_of_nat(", "n53_of_nat(", "i53_of_int(", "nat_codec(", "int_codec(", "fin_codec(", ".length()", ".size()", ".map_idx(",
     ".zip_idx(", "_range(", "::range(", ".sum()"].any fun s => (src.splitOn s).length > 1

/-- All generated files: (path relative to the crate root, contents).

`borrow` makes the emitter opt in to read-only-parameter borrowing: read-only
parameters are emitted by reference (`&T`; `&str` for `String`) instead of by
value. Off by default, because the borrow decision is an ABI change a host
did not opt into does not expect: leanto's own calling convention is by value
(`borrowed := {}` restores exactly that). When on, the decision lives here —
global to a generation, computed by `borrowedParams` and carried in `Ctx.borrowed`
(`refParams`/`refLocals` in `fnDecl`) — and is thereby IR-visible at the printer:
no parameter is `&`-borrowed unless `borrow` is set. -/
def generateLog (root : Name) (mods : Array Module) (codecs : Bool := true) (borrow : Bool := false)
    (api : Bool := false) : Array (String × String) × Array String × Array Ast.RFn := Id.run do
  let mut symbols : Std.HashMap Name Symbol := {}
  let mut types : Std.HashMap Name TypeDecl := {}
  let mut sigs : Std.HashMap Name FnDecl := {}
  let mut fnIdents : Std.HashSet String := {}
  for m in mods do
    -- `Point_2d` and `Point2d` are both `Point2d`: number the later one
    let mut typeIdents : Std.HashSet String := {}
    for t in m.types do
      let base := camel (Common.declIdent m.name t.name)
      let mut id := base
      let mut k := 2
      while typeIdents.contains id do
        id := s!"{base}{k}"
        k := k + 1
      typeIdents := typeIdents.insert id
      symbols := symbols.insert t.name { module := m.name, ident := id, isType := true }
      types := types.insert t.name t
    -- `CountLessThan` and `countLessThan` are both `count_less_than`: number
    -- one of them, exported (`@[leanto]`) functions keeping their names first
    let order := m.fns.filter (·.exported) ++ m.fns.filter (!·.exported)
    let ids := IR.declIdents (Common.declIdent m.name) snakeId (order.map (·.name))
    for f in m.fns do
      let id := snakeId (ids.getD f.name (Common.declIdent m.name f.name))
      symbols := symbols.insert f.name { module := m.name, ident := id, isType := false }
      sigs := sigs.insert f.name f
      fnIdents := fnIdents.insert id
  let all := mods.toList.flatMap (·.types)
  let typeIdents : Std.HashSet String := symbols.fold (init := {}) fun acc _ sym =>
    if sym.isType then acc.insert sym.ident else acc
  let traits : Std.HashMap (Name × String) (Option Name) := mods.foldl (init := {}) fun acc m =>
    m.traitImpls.foldl (init := acc) fun a (t, c, f) => a.insert (t, c) f
  -- a copy of a generic type at an `Option` (`Holder._boxed.OptionT`,
  -- audit/rs R14) has the traits of the type it copies: none that a
  -- hand-written instance would define (a generic type's instance needs its
  -- parameters' instances)
  let traits := all.foldl (init := traits) fun acc d =>
    match copiedType? d.name with
    | some orig => traitOfClass.foldl (init := acc) fun a (cls, _) =>
      match traits[(orig, cls)]? with
      | some f => a.insert (d.name, cls) f
      | none => a
    | none => acc
  let lacks := lackedTraits all traits
  let boxed : Std.HashSet String := Std.HashSet.ofList (all.flatMap (boxedFields types))
  -- JSON codecs for every type with no function inside (as in TypeScript)
  let mut codable : Std.HashSet Name := if codecs then Std.HashSet.ofList (IR.codecCandidates mods) else {}
  -- `--json api` (docs/proposals/api-json.md): the API codecs beside the canonical ones
  let apiOn := api && codecs
  let mut changed := true
  while changed do
    changed := false
    for d in all do
      let tys : List Ty := match d with
        | .struct _ _ fs => fs.map (·.ty)
        | .union _ _ cs => cs.flatMap (·.fields.map (·.ty))
        | .enum .. => []
      if codable.contains d.name && !tys.all (codableTy codable.contains) then
        codable := codable.erase d.name
        changed := true
  -- the trace recorder of each workflow (Common.workflows): `workflow_recorder`, a `_` added while the module has the name
  let cdb := codable
  for m in mods do
    for (f, _) in Common.workflows m cdb.contains do
      let mut id := ((symbols[f.name]?.map (·.ident)).getD "workflow") ++ "_recorder"
      while symbols.fold (init := false) (fun b _ sym => b || (sym.module == m.name && sym.ident == id)) do
        id := id ++ "_"
      symbols := symbols.insert (recorderSym f.name) { module := m.name, ident := id, isType := false }
  let statics := staticFns (mods.toList.flatMap (·.fns))
  -- the parameters and bodies as `fnDecl` prints them
  -- public (`@[leanto]`) functions too: a host passes `&str` (or `&String`)
  -- where the function only reads the string (audit/rs R16)
  -- and a parameter of any other type that is not `Copy` (and not a
  -- function or a type parameter) that the function only reads (`&State`)
  let rec copyTy : Ty → Bool
    | .bool | .uint _ | .sint _ | .bounded _ | .index | .unit | .char => true
    | .option t => copyTy t
    | .prod a b | .except a b => copyTy a && copyTy b
    | .named n _ => match types[n]? with
      | some (.enum ..) => true
      | _ => false
    | _ => false
  let lendable (t : Ty) : Bool := !copyTy t && match t with
    | .fn .. | .var _ | .strBuf => false
    | _ => true
  -- read-only-parameter borrowing is opt-in (`--borrow-params`): by default
  -- no parameter is emitted `&T`/`&str`, so the ABI is exactly by value
  let borrowed := if borrow then borrowedParams (lendable := lendable) (mods.toList.flatMap fun m => m.fns.map fun f =>
    let f := markRecursionOnly (f.uniqueLocals (localIdent fnIdents))
    (f.name, f.params, normB (inlineProjections f.body))) else {}
  -- the codec function names (see `Ctx.codecNames`): per module, the
  -- canonical names of its codable types in declaration order, then the
  -- API ones; a name already taken (by a function, or an earlier codec)
  -- gains `_json` until it is free
  let mut codecNames : Std.HashMap Name String := {}
  let mut apiCodecNames : Std.HashMap Name String := {}
  for m in mods do
    let mut used := fnIdents
    for t in m.types do
      if codable.contains t.name then
        if let some sym := symbols[t.name]? then
          let mut canon := codecIdent fnIdents sym.ident false
          while used.contains canon do canon := canon ++ "_json"
          used := used.insert canon
          codecNames := codecNames.insert t.name canon
    if apiOn then
      for t in m.types do
        if codable.contains t.name then
          if let some sym := symbols[t.name]? then
            let mut api := codecIdent fnIdents sym.ident true
            while used.contains api do api := api ++ "_json"
            used := used.insert api
            apiCodecNames := apiCodecNames.insert t.name api
  let mut files := #[]
  let mut log : Array String := #[]
  let mut trees : Array Ast.RFn := #[]
  for m in mods do
    let own : Std.HashSet String := (m.types.map (·.name) ++ m.fns.map (·.name)).foldl (init := {})
      fun s n => match symbols[n]? with | some sym => s.insert sym.ident | none => s
    let ctx : Ctx := { module := m.name, symbols, types, sigs, own, fnIdents, boxed, codable, mod := m,
                       staticFns := statics, traits, lacks, borrowed, typeIdents, apiCodecs := apiOn,
                       codecNames, apiCodecNames }
    let (txt, lg, ts) := printModuleLog m ctx
    trees := trees ++ ts
    log := log ++ lg.map (s!"{m.name}\t{modFile m.name}\t" ++ ·)
    files := files.push (modFile m.name, txt ++ subModTree m.name mods)
  let crate := String.intercalate "_" (modPath root)
  -- Clippy style lints that fire on faithful translations, allowed: signatures
  -- spell out every type (no aliases), and the rest mirror the shape of the user's Lean source (identical
  -- branches, `let x := e; x`, a hand-written `Option.map`, nested `if`s, `if c
  -- then true else false`, `'a' ≤ c ∧ c ≤ 'z'` in Lean's own `Char.isLower`, a
  -- `(f ·)` lambda), found by the corpus and the examples. Correctness lints stay on.
  -- And four of clippy::pedantic's (for a host that turns it on): `#[must_use]`
  -- on every value-returning function, and `# Errors`/`# Panics` sections
  -- the Lean docstrings do not have (samples/Rust friction 12).
  let lib := s!"//! @generated by leanto from `{root}`. Do not edit.\n{rustfmtSkip}\n" ++
    "#![allow(\n    clippy::type_complexity,\n    clippy::if_same_then_else,\n    clippy::let_and_return,\n    clippy::manual_map,\n    clippy::collapsible_if,\n    clippy::collapsible_else_if,\n    clippy::collapsible_match,\n    clippy::needless_bool,\n    clippy::needless_late_init,\n    clippy::manual_range_contains,\n    clippy::redundant_closure,\n    clippy::must_use_candidate,\n    clippy::return_self_not_must_use,\n    clippy::missing_errors_doc,\n    clippy::missing_panics_doc\n)]\n\npub mod rt;\n\n" ++
    modTree (mods.toList.map (modPath ·.name)) 0 ++
    -- the root module's items at the crate root too: `logic::State`, not
    -- only `logic::logic::State` (samples/Rust friction 14)
    (if mods.any (·.name == root) then s!"\npub use {modRust root}::*;\n" else "")
  -- rust-version: rt.rs uses let-chains (`if let … && let …`), stable since
  -- Rust 1.88; license: the runtime's, which every crate carries (LICENSE)
  let head := s!"# @generated by leanto from `{root}`. Do not edit.\n[package]\nname = \"{crate}\"\nversion = \"0.1.0\"\nedition = \"2024\"\nrust-version = \"{rustVersion}\"\nlicense = \"MIT\"\npublish = false\n\n"
  -- the runtime's `Nat`/`Int` need num-*. A crate whose code uses them
  -- always builds them: plain dependencies and no feature, so
  -- `--no-default-features` (a dependent's `default-features = false`)
  -- cannot remove what the code needs (audit/rs R17). A crate without them
  -- has num-* behind the optional `bigint` feature, off by default: turning
  -- it on only adds `Nat`/`Int` to its `rt`.
  let uses := files.any (usesBigint ·.2)
  let num := [("num-bigint", "0.5"), ("num-integer", "0.1"), ("num-traits", "0.2")]
  let cargo := head ++ "[dependencies]\n" ++
    (if uses then String.join (num.map fun (c, v) => s!"{c} = \"{v}\"\n") ++
      -- kept, empty, for dependents that ask for it (`features = ["bigint"]`):
      -- `Nat`/`Int` are always on here
      "\n[features]\nbigint = []\n"
    else String.join (num.map fun (c, v) => s!"{c} = \{ version = \"{v}\", optional = true }\n") ++
      "\n[features]\n# no `Nat` or `Int` in this crate's code\ndefault = []\n" ++
      "bigint = [\"dep:num-bigint\", \"dep:num-integer\", \"dep:num-traits\"]\n")
  -- rt.rs gates `Nat`/`Int` on the feature: a crate that has no feature
  -- builds them unconditionally
  -- the API helpers are written only with `--json api` (`runtimeCanonical` is the rest)
  let runtimeText := if apiOn then runtimeSource else runtimeCanonical
  let rt := if uses then
      "\n".intercalate ((runtimeText.splitOn "\n").filter (·.replace " " "" != "#[cfg(feature=\"bigint\")]"))
    else runtimeText
  -- after the runtime's `//!` doc lines
  let rtLines := rt.splitOn "\n"
  let docs := rtLines.takeWhile (·.startsWith "//!")
  let rt := "\n".intercalate (docs ++ [rustfmtSkip.trimAsciiEnd.toString] ++ rtLines.drop docs.length)
  return (files ++ #[("src/lib.rs", lib), ("src/rt.rs", rt), ("Cargo.toml", cargo)], log, trees)

def generate (root : Name) (mods : Array Module) (codecs : Bool := true) (borrow : Bool := false)
    (api : Bool := false) : Array (String × String) :=
  (generateLog root mods codecs borrow api).1

end Leanto.Backend.Rust
