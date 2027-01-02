import Leanto.Backend.Check.Quote
import Leanto.Backend.Rust.RustArray
import Leanto.Backend.Rust.RustRtTree
import Leanto.Backend.Rust.RustModel
import Leanto.Backend.Rust.RustNumber
/-!
# What rt.rs and num.rs do

`rt` is the functions of the runtime that gen writes beside generated code, as `ofItems` makes them of its trees (RustRtTree.lean) when this file
is built: without types, and with the names of paths as one. The theorems are about `rt`. `ev` and `call` say what they do. Trusted: that Rust does
this. What has no meaning here (`none`) is a panic, or code that the runtime doesn't have.

* A reference and what an `Arc` or a `Box` holds are the value itself: the files have no `unsafe`, so nobody changes what somebody else
  can see. `&mut` is the way to a variable, or to a part of it (`V.mut`), of the function that runs.
* `Arc::get_mut`, `Arc::try_unwrap` find that nothing else holds the value, or not: any answer (`Mod.alone`), each time.
* A type is written only where it decides what is called (`parse`, `collect`, `into`): the one that is given there, or that the function
  returns. `==` of a type that derives it is of all its parts, and `clone` gives the same value.
* What num-bigint, `Vec`, `Option`, iterators and the integers do is said by `method`, `binop` and `static`. An iterator is what it has
  still to give; one of the file's own (`Iter`) is run until it gives `None`.
* `Debug`, `Hash` and `Drop` are left out: nothing is said of what they do. That freeing a value changes no answer is taken for
  granted, of the `impl Drop` that gen writes for a generated type too (RustFree.lean) and of what only it calls here (`List::alone`,
  `List::pop_alone`, `Array::vec_alone`, `Map::alone`, `Map::into_node`): these are there with the rest, but no theorem is about them.
-/
namespace Leanto.Backend.Rust.Rt
open Lean

/-! ## The code -/

inductive P where
  | wild
  | bind (x : String)
  /-- `None` -/
  | path (p : String)
  /-- `Some(x)`, `N::Small(n)` -/
  | con (p : String) (ps : List P)
  | tup (ps : List P)
  deriving Repr, Inhabited, BEq
inductive E where
  | path (p : String)
  | int (n : Nat) (ty : String)
  | chr (n : Nat)
  | str (s : String)
  /-- `!` `*` `&` `&mut` -/
  | un (o : String) (e : E)
  | bin (o : String) (a b : E)
  | cast (ty : String) (e : E)
  | call (f : E) (es : List E)
  /-- `e.m::<ty>(…)` -/
  | method (e : E) (m ty : String) (es : List E)
  | field (e : E) (f : String)
  | index (e i : E)
  /-- `a..b` -/
  | range (a b : Option E)
  | tup (es : List E)
  | vec (es : List E)
  | obj (t : String) (fs : List (String × E))
  | fn (xs : List String) (e : E)
  /-- `let p = e`, where a condition is due -/
  | isP (p : P) (e : E)
  | ifE (q a : E) (b : Option E)
  | cases (e : E) (arms : List (P × Option E × E))
  | whileE (q b : E)
  | ret (e : E)
  /-- `e?` -/
  | ask (e : E)
  | letE (p : P) (e : E)
  | set (l e : E)
  /-- `{ a; b; last }` -/
  | block (es : List E) (last : Option E)
  deriving Repr, Inhabited, BEq
structure Func where
  /-- `List::cons`; of a trait: `Add<&Nat> for Nat::add` -/
  name : String
  /-- the type whose method it is, and the method's name -/
  own : String × String
  params : List String
  /-- it takes `&mut self` -/
  muts : Bool
  ret : String
  body : E
  deriving Repr, Inhabited

/-! ## From the trees -/

mutual
/-- `parse`, `into` and `collect` without a type are to the one that the function returns; but what `collect` makes for a call is a `Vec`. -/
partial def typed (t : String) (last : Bool) : E → E
  | .method e m "" es =>
    .method (typed t (last && m == "expect") e) m (if m == "parse" then t else if m == "into" && last then t else if m == "collect" then (if last then t else "Vec") else "") (es.map (typed t false))
  | .method e m ty es => .method (typed t false e) m ty (es.map (typed t false))
  | .un o e => .un o (typed t false e) | .bin o a b => .bin o (typed t false a) (typed t false b) | .cast y e => .cast y (typed t false e)
  | .call f es => .call (typed t false f) (es.map (typed t false)) | .field e f => .field (typed t false e) f | .index e i => .index (typed t false e) (typed t false i)
  | .range a b => .range (a.map (typed t false)) (b.map (typed t false)) | .tup es => .tup (es.map (typed t false)) | .vec es => .vec (es.map (typed t false))
  | .obj c fs => .obj c (fs.map fun (f, e) => (f, typed t false e)) | .fn xs e => .fn xs (typed t false e) | .isP p e => .isP p (typed t false e)
  | .ifE q a b => .ifE (typed t false q) (typed t last a) (b.map (typed t last)) | .cases e as => .cases (typed t false e) (as.map fun (p, g, e) => (p, g.map (typed t false), typed t last e))
  | .whileE q b => .whileE (typed t false q) (typed t false b) | .ret e => .ret (typed t true e) | .ask e => .ask (typed t false e) | .letE p e => .letE p (typed t false e)
  | .set l e => .set (typed t false l) (typed t false e) | .block es e => .block (es.map (typed t false)) (e.map (typed t last))
  | e => e
end
/-- The names that code gives, and those of variables that `&mut` goes to. -/
partial def gives : P → List String | .bind x => [x] | .con _ ps | .tup ps => ps.flatMap gives | _ => []
partial def namesIn : E → List String × List String := fun e =>
  let all (es : List E) : List String × List String := (es.flatMap (namesIn · |>.1), es.flatMap (namesIn · |>.2))
  let on (p : P) (r : List String × List String) := (gives p ++ r.1, r.2)
  let rec base : E → List String | .path x => [x] | .field e _ | .un _ e | .index e _ => base e | _ => []
  match e with
  | .un o e => let r := namesIn e; (r.1, (if o == "&mut" then base e else []) ++ r.2)
  | .method e m _ es => let r := all (e :: es); (r.1, (if m == "as_mut" then base e else []) ++ r.2)
  | .bin _ a b | .index a b | .set a b | .whileE a b => all [a, b]
  | .cast _ e | .field e _ | .ret e | .ask e => namesIn e
  | .call f es => all (f :: es) | .tup es | .vec es => all es | .range a b => all (a.toList ++ b.toList) | .obj _ fs => all (fs.map (·.2))
  | .fn xs e => let r := namesIn e; (xs ++ r.1, r.2) | .isP p e | .letE p e => on p (namesIn e)
  | .ifE q a b => all ([q, a] ++ b.toList) | .block es e => all (es ++ e.toList)
  | .cases e as => as.foldl (fun r (p, g, b) => let s := all (g.toList ++ [b]); (gives p ++ s.1 ++ r.1, s.2 ++ r.2)) (namesIn e)
  | _ => ([], [])
/-- The traits that nothing is said of. -/
def notRead : List String := ["Debug", "fmt::Debug", "Drop", "Eq", "Hash"]

/-- A type's text, as `Func` has it: the last name of a path, without the names of its own arguments, which are any type. -/
partial def tyText : Ast.Ty → String
  | .app p as =>
    let as := (as.filter fun | .life _ => false | _ => true).map tyText |>.filter fun a => !["T", "K", "V", "Self", "A", "B", "&T"].contains a
    let x := p.getLastD ""
    if as.isEmpty then x else s!"{x}<{",".intercalate as}>"
  | .ref _ m t => (if m then "&mut " else "&") ++ tyText t
  | .slice t => s!"[{tyText t}]"
  | .tup ts => s!"({",".intercalate (ts.map tyText)})"
  | .life _ => ""
  | .bind _ t => tyText t
  | .dynFn .. => "dyn"
partial def ofPat : Ast.P → Option P
  | .wild => some .wild | .bind _ x => some (.bind x) | .path p => some (.path (Ast.join p))
  | .con p ps => return .con (Ast.join p) (← ps.mapM ofPat) | .tup ps => return .tup (← ps.mapM ofPat)
  | .struct .. => none
/-- `none`: what the model has no word for. -/
partial def ofE : Ast.E → Option E
  | .path p => some (.path (Ast.join p)) | .of t f => some (.path s!"{tyText t}::{f}")
  | .int n s => some (.int n s) | .chr n => some (.chr n) | .str s => some (.str s)
  | .un o e => return .un o (← ofE e) | .bin o a b => return .bin o (← ofE a) (← ofE b) | .cast e t => return .cast (tyText t) (← ofE e)
  | .call f es => return .call (← ofE f) (← es.mapM ofE)
  | .method e m ts es => return .method (← ofE e) m (← match ts with | [] => some "" | [t] => some (tyText t) | _ => none) (← es.mapM ofE)
  | .field e f => return .field (← ofE e) f | .index e i => return .index (← ofE e) (← ofE i)
  | .range a b => return .range (← a.mapM ofE) (← b.mapM ofE)
  | .tup es => return .tup (← es.mapM ofE) | .vec es | .arr es => return .vec (← es.mapM ofE)
  | .struct p fs none => return .obj (Ast.join p) (← fs.mapM fun (f, e) => return (f, ← ofE e))
  | .fn ps e => return .fn (← ps.mapM fun | .bind _ x => some x | _ => none) (← ofE e)
  | .ifE qs a b => return .ifE (← cond qs) (← ofB a) (← b.mapM fun | .mk [] (some (.ifE qs a b)) => ofE (.ifE qs a b) | b => ofB b)
  | .matchE e as => return .cases (← ofE e) (← as.mapM fun | ([p], g, e) => return (← ofPat p, ← g.mapM ofE, ← ofE e) | _ => none)
  | .block b => ofB b | .ret (some e) => return .ret (← ofE e) | .ask e => return .ask (← ofE e)
  | .struct .. | .isMatch .. | .unreachable | .ret none | .cont => none
where
  cond (qs : List Ast.Q) : Option E := do
    let q : Ast.Q → Option E := fun | .is e => ofE e | .isP p e => return .isP (← ofPat p) (← ofE e)
    match ← qs.mapM q with | [] => none | q :: qs => some (qs.foldl (.bin "&&") q)
  ofS : Ast.S → Option E
    | .letS p _ (some e) => return .letE (← ofPat p) (← ofE e)
    | .set l e => return .set (← ofE l) (← ofE e) | .setOp o l e => do let l ← ofE l; return .set l (.bin o l (← ofE e))
    | .run e => ofE e | .whileS qs b => return .whileE (← cond qs) (← ofB b) | .loop b => return .whileE (.path "true") (← ofB b)
    | .letS _ _ none | .letElse .. => none
  ofB : Ast.B → Option E
    | .mk ss e => do
      let es ← ss.mapM ofS
      -- (a loop that ends a block is the block's value)
      if e.isNone && (ss.getLast? matches some (.whileS ..) | some (.loop _)) then return .block es.dropLast es.getLast?
      return .block es (← e.mapM ofE)
/-- `own`: what the function is in: `List`, `Add<&Nat> for Nat`. -/
def ofFn (own : String) (f : Ast.Fn) : Option Func := do
  let b ← ofE (.block f.body)
  let ps ← f.params.mapM fun | (.bind _ x, _) => some x | _ => none
  let ps := if f.self == .no then ps else "self" :: ps
  let t := (own.splitOn " for ").getLast!
  let ret := f.ret.elim "()" tyText
  let (given, ways) := namesIn b
  -- (a way to a variable goes by its name)
  if ways.any ((ps ++ given).count · > 1) then none
  return ⟨if own == "" then f.name else s!"{own}::{f.name}", (t, f.name), ps, f.self == .refMut, ret, typed (if ret == "Self" then t else ret) true b⟩
/-- Functions, constants, and the names of those that the model has no word for. -/
def ofItems (items : List Ast.Item) : List Func × List (String × E) × List String :=
  items.foldr (fun i (fs, cs, no) =>
    let all (own : String) (gs : List Ast.Fn) := gs.foldr (fun g (fs, no) => match ofFn own g with | some f => (f :: fs, no) | none => (fs, s!"{own} {g.name}" :: no)) (fs, no)
    match i with
    | .fn f => let (fs, no) := all "" [f]; (fs, cs, no)
    | .impl _ _ _ trait t _ ks gs =>
      let trait := trait.map tyText
      if trait.any notRead.contains then (fs, cs, no) else
      let own := trait.elim (tyText t) fun x => s!"{x} for {tyText t}"
      let (fs, no) := all own gs
      let ks := ks.map fun (x, t, e) => (x, t, ofE e)
      (fs, ks.filterMap (fun (x, t, e) => e.map fun e => (s!"{own}::{x}", match e with | .int n "" => .int n (tyText t) | e => e)) ++ cs,
        (ks.filter (·.2.2.isNone)).map (fun (x, _) => s!"{own} {x}") ++ no)
    | _ => (fs, cs, no)) ([], [], [])

/-! ## Values -/

inductive V where
  /-- a number of the type `t` -/
  | i (t : String) (n : Int)
  /-- one whose type rustc finds -/
  | lit (n : Int)
  | b (b : Bool)
  | c (c : Char)
  /-- a `str`, or its bytes -/
  | s (cs : List Char)
  /-- a `BigUint`, a `BigInt` -/
  | big (t : String) (z : Int)
  | unit
  | none | some (v : V)
  | ok (v : V) | err
  /-- the `Err` of `Arc::try_unwrap`: the value, which something else holds too -/
  | held (v : V)
  /-- an `Ordering`: -1, 0 or 1 -/
  | ord (o : Int)
  | tup (vs : List V)
  /-- a `Vec`, or a part of one -/
  | vec (vs : List V)
  /-- an iterator: what it has still to give -/
  | it (vs : List V)
  /-- a structure, or what an enum's constructor made; `0` is the first field without a name -/
  | o (t : String) (fs : List (String × V))
  /-- `&mut`: a variable, and the way from there; `?` goes into a `Some` -/
  | mut (x : String) (p : List String)
  | fn (p : String)
  | clo (xs : List String) (e : E) (ρ : List (String × V))
  /-- a value of a type that the function knows nothing of -/
  | any (v : Model.Val)
  deriving Repr, Inhabited, BEq
abbrev Env := List (String × V)
/-- How code ends, and what the variables are then. -/
inductive Ctl where
  | v (v : V) (ρ : Env)
  | ret (v : V) (ρ : Env)
  deriving Repr, Inhabited

/-- What a number of the type `t` can be: from, and up to. (`usize` is of 64 bits.) -/
def low (t : String) : Int :=
  if t = "i64" then -9223372036854775808 else if t = "i32" then -2147483648 else if t = "i16" then -32768 else if t = "i8" then -128 else 0
def size (t : String) : Int :=
  if t = "u8" ∨ t = "i8" then 256 else if t = "u16" ∨ t = "i16" then 65536 else if t = "u32" ∨ t = "i32" then 4294967296 else 18446744073709551616
def fits (t : String) (n : Int) : Bool := decide (low t ≤ n ∧ n < low t + size t)
/-- `n as t` -/
def wrap (t : String) (n : Int) : Int := (n - low t) % size t + low t
/-- `n`, if it is one of the type `t`; else it panics, or that depends on how it is compiled. -/
def num (t : String) (n : Int) : Option V := if fits t n then .some (.i t n) else Option.none
/-- `v`, if its type isn't found yet, as that of `w`. -/
def like (w v : V) : Option V := match v, w with
  | .lit n, .i t _ => num t n
  | .lit n, .big t _ => if t = "BigUint" ∧ n < 0 then Option.none else .some (.big t n)
  | v, _ => .some v
/-- `==` that is derived: of all the parts. -/
def same : V → V → Option Bool
  | .i _ a, .i _ b | .lit a, .lit b | .big _ a, .big _ b => .some (decide (a = b))
  | .b a, .b b => .some (a == b) | .c a, .c b => .some (decide (a = b)) | .s a, .s b => .some (decide (a = b))
  | .o s [(_, x)], .o t [(_, y)] => if s = t then same x y else .some false
  | _, _ => Option.none
def compare (o : String) (a b : Int) : Option V :=
  if o = "<" then .some (.b (decide (a < b))) else if o = "<=" then .some (.b (decide (a ≤ b))) else if o = ">" then .some (.b (decide (b < a))) else if o = ">=" then .some (.b (decide (b ≤ a))) else Option.none
/-- Operators of Rust's own types and of num-bigint's. -/
def binop (o : String) (a b : V) : Option V :=
  (like b a).bind fun a => (like a b).bind fun b =>
  if o = "==" then (same a b).map .b else if o = "!=" then (same a b).map (.b !·) else match a, b with
  | .i t a, .i u b => if t ≠ u then Option.none
    else if o = "+" then num t (a + b) else if o = "-" then num t (a - b) else if o = "*" then num t (a * b)
    else if o = "/" then (if b = 0 then Option.none else num t (a.tdiv b)) else if o = "%" then (if b = 0 then Option.none else num t (a.tmod b)) else compare o a b
  | .lit a, .lit b => if o = "+" then .some (.lit (a + b)) else compare o a b
  | .big t a, .big u b => if t ≠ u then Option.none
    else if o = "+" then .some (.big t (a + b)) else if o = "-" then (if t = "BigUint" ∧ a < b then Option.none else .some (.big t (a - b))) else if o = "*" then .some (.big t (a * b))
    else if o = "/" then (if b = 0 then Option.none else .some (.big t (a.tdiv b))) else if o = "%" then (if b = 0 then Option.none else .some (.big t (a.tmod b))) else Option.none
  -- `<` of strings: that of their bytes, which is that of their characters
  | .s a, .s b => if o = "<" then .some (.b (decide (String.ofList a < String.ofList b))) else Option.none
  | _, _ => Option.none
def order (a b : Int) : V := .ord (if a < b then -1 else if a = b then 0 else 1)
/-- What `a o b` is, of `a.partial_cmp(&b)`. -/
def ordered (o : String) : V → Option V
  | .some (.ord k) => compare o k 0
  | _ => Option.none

/-- What is there. -/
def get : V → List String → Option V
  | v, [] => .some v
  | .some v, f :: p => if f = "?" then get v p else Option.none
  | .o _ fs, f :: p => (fs.lookup f).bind (get · p)
  | .tup vs, f :: p => (if f = "0" then vs[0]? else if f = "1" then vs[1]? else Option.none).bind (get · p)
  | _, _ :: _ => Option.none
termination_by _ p => p.length
/-- `v` with `w` there. -/
def put (w : V) : V → List String → Option V
  | _, [] => .some w
  | .some v, f :: p => if f = "?" then (put w v p).map .some else Option.none
  | .o t fs, f :: p => (fs.lookup f).bind fun v => (put w v p).map fun v => .o t (fs.map fun (g, u) => (g, if g = f then v else u))
  | _, _ :: _ => Option.none
termination_by _ p => p.length
def assign (ρ : Env) (x : String) (v : V) : Env := match ρ with
  | [] => []
  | (y, w) :: ρ => if y = x then (y, v) :: ρ else (y, w) :: assign ρ x v
def store (ρ : Env) (x : String) (p : List String) (w : V) : Option Env := (ρ.lookup x).bind fun v => (put w v p).map (assign ρ x)
def load (ρ : Env) : V → Option V
  | .mut x p => (ρ.lookup x).bind (get · p)
  | v => .some v
/-- Where the variable `x` is, or what it goes to. -/
def spot (x : String) : Option V → Option (String × List String) | .some (.mut y p) => .some (y, p) | .some _ => .some (x, []) | Option.none => Option.none
/-- The variable that `e` is a part of, and the way there. -/
def place (ρ : Env) : E → Option (String × List String)
  | .path x => spot x (ρ.lookup x)
  | .field e f => (place ρ e).map fun (x, p) => (x, p ++ [f])
  | .un _ e => place ρ e
  | _ => Option.none
def pop (ρ ρ' : Env) : Env := ρ'.drop (ρ'.length - ρ.length)
def next (r : Option Ctl) (k : V → Env → Option Ctl) : Option Ctl := match r with
  | .some (.v v ρ) => k v ρ | r => r
def Ctl.leave (ρ : Env) : Ctl → Ctl
  | .v w ρ' => .v w (pop ρ ρ')
  | r => r

mutual
/-- Whether `v` is as `p` says, and the names that this gives. -/
def P.run : P → V → Option (Option Env)
  | .wild, _ => .some (.some [])
  | .bind x, v => .some (.some [(x, v)])
  | .path p, v => if p ≠ "None" then Option.none else match v with | .none => .some (.some []) | .some _ => .some Option.none | _ => Option.none
  | .tup ps, v => match v with | .tup vs => runs ps vs | _ => Option.none
  | .con p ps, v => match v with
    | .some w => if p = "Some" then runs ps [w] else Option.none
    | .none => if p = "Some" then .some Option.none else Option.none
    | .ok w => if p = "Ok" then runs ps [w] else if p = "Err" then .some Option.none else Option.none
    | .err => if p = "Err" then .some (.some []) else if p = "Ok" then .some Option.none else Option.none
    | .o t fs => if p = t then runs ps (fs.map (·.2)) else .some Option.none
    | _ => Option.none
def runs : List P → List V → Option (Option Env)
  | [], [] => .some (.some [])
  | p :: ps, v :: vs => match P.run p v with
    | .some (.some ρ) => (runs ps vs).map (·.map (· ++ ρ))
    | r => r
  | _, _ => Option.none
end

/-! ## Rust's own functions, and num-bigint's -/

def usize (n : Nat) : V := .i "usize" n
def nat? : V → Option Nat | .i _ n | .lit n => if 0 ≤ n then .some n.toNat else Option.none | _ => Option.none
def char? : V → Option Char | .c c => .some c | _ => Option.none
/-- The words of 64 bits of a number, the lowest first. -/
def words (n : Nat) : List V := if n = 0 then [] else .i "u64" (n % 18446744073709551616 : Nat) :: words (n / 18446744073709551616)
termination_by n
decreasing_by omega
/-- `s.parse::<t>()`, of digits, with a `-` for a signed type. (Of anything else nothing is said.) -/
def parse (t : String) (cs : List Char) : Option V :=
  if t = "u64" then (Leanto.Verification.decimal cs).map fun n => if (n : Int) < 18446744073709551616 then .ok (.i "u64" n) else .err
  else if t = "i64" then (Leanto.Verification.signed cs).map fun n => if fits "i64" n then .ok (.i "i64" n) else .err
  else if t = "BigUint" then (Leanto.Verification.decimal cs).map fun n => .ok (.big t n)
  else if t = "BigInt" then (Leanto.Verification.signed cs).map fun n => .ok (.big t n) else Option.none
def collect (t : String) (vs : List V) : Option V := if t = "Vec" then .some (.vec vs) else if t = "String" then (vs.mapM char?).map .s else Option.none
/-- `v.m::<ty>(…)`, for what takes no function. -/
def method (v : V) (m ty : String) (vs : List V) : Option V :=
  let same := m = "clone" ∨ m = "as_ref" ∨ m = "to_vec" ∨ m = "cloned"
  match v, vs with
  | .some v, [] => if same then .some (.some v) else if m = "is_none" then .some (.b false) else Option.none
  | .none, [] => if same then .some .none else if m = "is_none" then .some (.b true) else Option.none
  | .some v, [w] => if m = "expect" ∨ m = "unwrap_or" then .some v else let _ := w; Option.none
  | .none, [w] => if m = "unwrap_or" then .some w else Option.none
  | .ok v, [] => if m = "ok" then .some (.some v) else Option.none
  | .err, [] => if m = "ok" then .some .none else Option.none
  | .ok v, [w] => if m = "expect" ∨ m = "unwrap_or" then .some v else let _ := w; Option.none
  | .err, [w] => if m = "unwrap_or" then .some w else Option.none
  | .i t n, [] =>
    if same then .some v else if m = "unsigned_abs" ∧ t = "i64" then .some (.i "u64" n.natAbs) else Option.none
  | .i t a, [w] => (like v w).bind fun
    | .i u b =>
      let may (n : Int) : Option V := .some (if fits t n then .some (.i t n) else .none)
      if t ≠ u then Option.none
      else if m = "checked_add" then may (a + b) else if m = "checked_sub" then may (a - b) else if m = "checked_mul" then may (a * b)
      else if m = "checked_div_euclid" then (if b = 0 then .some .none else may (a / b))
      -- (the least number has no quotient by -1, and so no remainder either)
      else if m = "checked_rem_euclid" then (if b = 0 ∨ !fits t (a / b) then .some .none else may (a % b))
      else if m = "cmp" then .some (order a b) else if m = "min" then .some (.i t (min a b)) else Option.none
    | _ => Option.none
  | .big t z, [] =>
    if same then .some v
    else if m = "to_u64" then .some (if fits "u64" z then .some (.i "u64" z) else .none) else if m = "to_i64" then .some (if fits "i64" z then .some (.i "i64" z) else .none)
    else if m = "iter_u64_digits" then .some (.it (words z.natAbs)) else if t ≠ "BigInt" then Option.none
    else if m = "to_biguint" then .some (if 0 ≤ z then .some (.big "BigUint" z) else .none) else if m = "magnitude" then .some (.big "BigUint" z.natAbs)
    else if m = "is_negative" then .some (.b (decide (z < 0))) else if m = "is_positive" then .some (.b (decide (0 < z))) else if m = "abs" then .some (.big t z.natAbs) else Option.none
  | .big t a, [.big u b] => if t ≠ u then Option.none
    else if m = "cmp" then .some (order a b) else if m = "div_rem" then (if b = 0 then Option.none else .some (.tup [.big t (a.tdiv b), .big t (a.tmod b)])) else Option.none
  | .s cs, [] =>
    if same ∨ m = "to_string" ∨ m = "to_owned" then .some v else if m = "chars" then .some (.it (cs.map .c)) else if m = "parse" then parse ty cs else Option.none
  | .vec xs, [] => if same then .some v else if m = "len" then .some (usize xs.length) else if m = "iter" then .some (.it xs) else Option.none
  | .it xs, [] => if m = "rev" then .some (.it xs.reverse) else if m = "cloned" then .some v else if m = "collect" then collect ty xs else if m = "next" then .some (match xs with | [] => .none | x :: _ => .some x) else Option.none
  | .it xs, [k] => if m = "nth" then (nat? k).map fun k => match xs[k]? with | .some x => .some x | Option.none => .none else Option.none
  | .any _, [] | .c _, [] | .o _ _, [] => if same then .some v else Option.none
  | _, _ => Option.none
/-- Those that change what they are a method of: what they give, and what it is then. -/
def changes : List String := ["as_mut", "truncate", "push", "reverse", "extend_from_slice", "next"]
def change (v : V) (m : String) (vs : List V) : Option (V × V) := match v, vs with
  | .vec xs, [] => if m = "reverse" then .some (.unit, .vec xs.reverse) else Option.none
  | .vec xs, [w] =>
    if m = "push" then .some (.unit, .vec (xs ++ [w])) else if m = "truncate" then (nat? w).map fun n => (.unit, .vec (xs.take n))
    else if m = "extend_from_slice" then (match w with | .vec ys => .some (.unit, .vec (xs ++ ys)) | .o "Array" [(_, .vec ys)] => .some (.unit, .vec (xs ++ ys)) | _ => Option.none) else Option.none
  | .it xs, [] => if m = "next" then (match xs with | [] => .some (.none, .it []) | x :: xs => .some (.some x, .it xs)) else Option.none
  | _, _ => Option.none
def tuple (t : String) (vs : List V) : V := .o t (["0", "1"].zip vs)
/-- `f(…)`, of what isn't in the files: Rust's own, and constructors. -/
def static (alone : V → Bool) (f : String) (vs : List V) : Option V := match vs with
  | [v] =>
    if f = "Some" then .some (.some v) else if f = "Ok" then .some (.ok v) else if f = "Arc::new" then .some v
    else if f = "N::Small" then (like (.i "u64" 0) v).map fun v => tuple f [v] else if f = "I::Small" then (like (.i "i64" 0) v).map fun v => tuple f [v]
    else if f = "N::Big" ∨ f = "I::Big" ∨ f = "Nat" ∨ f = "Int" ∨ f = "Array" ∨ f = "Map" then .some (tuple f [v])
    else if f = "Arc::make_mut" then .some v
    else if f = "Arc::try_unwrap" then .some (if alone v then .ok v else .held v)
    else match v with
      | .i _ n =>
        if f = "BigUint::from" then (if 0 ≤ n then .some (.big "BigUint" n) else Option.none) else if f = "BigInt::from" then .some (.big "BigInt" n)
        else if f = "u64::try_from" then .some (if fits "u64" n then .ok (.i "u64" n) else .err) else if f = "i64::try_from" then .some (if fits "i64" n then .ok (.i "i64" n) else .err)
        else if f = "usize::try_from" then .some (if fits "usize" n then .ok (.i "usize" n) else .err) else if f = "u32::try_from" then .some (if fits "u32" n then .ok (.i "u32" n) else .err)
        else if f = "char::from_u32" then .some (if n.toNat.isValidChar ∧ 0 ≤ n then .some (.c (Char.ofNat n.toNat)) else .none) else Option.none
      | .big _ z => if f = "BigInt::from" then .some (.big "BigInt" z) else Option.none
      | _ => Option.none
  | [v, w] =>
    if f = "List" then (like (.i "usize" 0) w).map fun w => tuple f [v, w]
    else if f = "fmt::Display::fmt" then (match v with | .i _ n | .big _ n => .some (.s (toString n).toList) | _ => Option.none) else Option.none
  | [] => if f = "Vec::new" then .some (.vec []) else Option.none
  | _ => Option.none
def constant (x : String) : Option V :=
  if x = "true" then .some (.b true) else if x = "false" then .some (.b false) else if x = "None" then .some .none else if x = "usize::MAX" then .some (.i "usize" 18446744073709551615)
  else if x = "Ordering::Less" then .some (.ord (-1)) else if x = "Ordering::Greater" then .some (.ord 1) else Option.none

/-! ## Running -/

structure Mod where
  fns : List Func
  consts : List (String × E)
  /-- Whether nothing else holds what an `Arc` holds: each time that it is asked. -/
  alone : Nat → V → Bool
/-- The function that `T::from` is, by what it is given. -/
def fromOf (f : String) (vs : List V) : String :=
  if f = "Nat::from" then (match vs with | [.i "u64" _] | [.lit _] => "From<u64> for Nat::from" | _ => f)
  else if f = "Int::from" then (match vs with | [.i "i64" _] | [.lit _] => "From<i64> for Int::from" | [.o "Nat" _] => "From<Nat> for Int::from" | _ => f)
  else f
/-- The files' method `m` of the type `t`. -/
def methodOf (M : Mod) (t m : String) : Option Func := if t = "" then Option.none else M.fns.find? fun f => f.own.1 == t && f.own.2 == m
def typeOf : V → String | .o t _ => t | _ => ""
/-- The function that says how two values compare, if that is one of the files'. -/
def comparing (o : String) (a b : V) : Option String :=
  let t (v w : V) : String := match v with | .o t _ => t | _ => if typeOf w = "Nat" then "u64" else "i64"
  let eq := o = "==" ∨ o = "!="
  if typeOf a = "Nat" ∨ typeOf a = "Int" then
    if typeOf b = typeOf a then (if eq then Option.none else .some s!"PartialOrd for {typeOf a}::partial_cmp")
    else .some (if eq then s!"PartialEq<{t b a}> for {typeOf a}::eq" else s!"PartialOrd<{t b a}> for {typeOf a}::partial_cmp")
  else if typeOf b = "Nat" ∨ typeOf b = "Int" then .some (if eq then s!"PartialEq<{typeOf b}> for {t a b}::eq" else s!"PartialOrd<{typeOf b}> for {t a b}::partial_cmp")
  else Option.none

/-- A method of Rust's own, which may take a function: how one is called, for one value, and for one after another. -/
def higher (app : V → List V → Option V) (fold : V → V → List V → Option V) (v : V) (m ty : String) (vs : List V) : Option V :=
  if m = "map" then (match v, vs with
    | .some v, [f] => (app f [v]).map .some | .none, [_] => .some .none | .ok v, [f] => (app f [v]).map .ok | .err, [_] => .some .err | _, _ => Option.none)
  else if m = "and_then" then (match v, vs with | .some v, [f] => app f [v] | .none, [_] => .some .none | _, _ => Option.none)
  -- (what it is called with is what the `Arc` held)
  else if m = "unwrap_or_else" then (match v, vs with | .ok v, [_] => .some v | .held v, [f] => app f [v] | _, _ => Option.none)
  else if m = "map_or" then (match v, vs with | .some v, [_, f] => app f [v] | .none, [w, _] => .some w | _, _ => Option.none)
  else if m = "fold" then (match v, vs with | .it xs, [w, f] => fold f w xs | _, _ => Option.none)
  else method v m ty vs

mutual
def ev : Nat → Mod → Env → E → Option Ctl
  | 0, _, _, _ => Option.none
  | n + 1, M, ρ, e =>
    let out (v : Option V) (ρ : Env) : Option Ctl := v.map (Ctl.v · ρ)
    match e with
    | .path x => match ρ.lookup x with
      | .some v => .some (.v v ρ)
      | Option.none => match constant x with
        | .some v => .some (.v v ρ)
        | Option.none => match M.consts.lookup x with
          | .some e => next (ev n M [] e) fun v _ => .some (.v v ρ)
          | Option.none => .some (.v (.fn x) ρ)
    | .int k t => out (if t = "" then .some (.lit k) else num t k) ρ
    | .chr k => .some (.v (.c (Char.ofNat k)) ρ)
    | .str s => .some (.v (.s s.toList) ρ)
    | .un o e =>
      if o = "&mut" then out ((place ρ e).map fun (x, p) => .mut x p) ρ
      else next (ev n M ρ e) fun v ρ =>
        if o = "&" ∨ o = "*" then .some (.v v ρ)
        else out (match v with | .b b => if o = "!" then .some (.b !b) else Option.none | _ => Option.none) ρ
    | .bin o a b => next (ev n M ρ a) fun v ρ =>
      if o = "&&" then (match v with | .b true => ev n M ρ b | .b false => .some (.v v ρ) | _ => Option.none)
      else next (ev n M ρ b) fun w ρ => out (op n M o v w) ρ
    | .cast t e => next (ev n M ρ e) fun v ρ => out (match v with | .i _ k => .some (.i t (wrap t k)) | _ => Option.none) ρ
    | .call f es => next (ev n M ρ f) fun f ρ => (evs n M ρ es).bind fun (vs, ρ) => out (app n M f vs) ρ
    | .method e m ty es =>
      -- a method that changes what is at `x`, `p`
      let at_ (x : String) (p : List String) (ρ : Env) : Option Ctl :=
        if m = "as_mut" then out ((load ρ (.mut x p)).bind fun | .some _ => .some (.some (.mut x (p ++ ["?"]))) | .none => .some .none | _ => Option.none) ρ
        else (evs n M ρ es).bind fun (vs, ρ) => (load ρ (.mut x p)).bind fun v => (change v m vs).bind fun (r, v) => (store ρ x p v).map (.v r)
      match if changes.contains m then place ρ e else Option.none with
      | .some (x, p) => at_ x p ρ
      | Option.none => next (ev n M ρ e) fun v ρ => match v with
        | .mut x p => if changes.contains m then at_ x p ρ else (evs n M ρ es).bind fun (vs, ρ) => (load ρ v).bind fun v => out (meth n M v m ty vs) ρ
        | v => (evs n M ρ es).bind fun (vs, ρ) => out (meth n M v m ty vs) ρ
    | .field e f => next (ev n M ρ e) fun v ρ => out ((load ρ v).bind (get · [f])) ρ
    | .index e i => next (ev n M ρ e) fun v ρ => (load ρ v).bind fun v =>
      -- an array is what it derefs to
      (if typeOf v = "Array" then call n M "Deref for Array::deref" [v] else .some v).bind fun v => match v with
      | .vec xs => match i with
        | .range a b =>
          next (match a with | .some a => ev n M ρ a | Option.none => .some (.v (.lit 0) ρ)) fun i ρ =>
          next (match b with | .some b => ev n M ρ b | Option.none => .some (.v (usize xs.length) ρ)) fun j ρ =>
          out ((nat? i).bind fun i => (nat? j).bind fun j => if i ≤ j ∧ j ≤ xs.length then .some (.vec ((xs.drop i).take (j - i))) else Option.none) ρ
        | i => next (ev n M ρ i) fun i ρ => out ((nat? i).bind (xs[·]?)) ρ
      | _ => Option.none
    | .range _ _ => Option.none
    | .tup es => (evs n M ρ es).map fun (vs, ρ) => .v (.tup vs) ρ
    | .vec es => (evs n M ρ es).map fun (vs, ρ) => .v (.vec vs) ρ
    | .obj t fs => (evs n M ρ (fs.map (·.2))).map fun (vs, ρ) => .v (.o t ((fs.map (·.1)).zip vs)) ρ
    | .fn xs e => .some (.v (.clo xs e ρ) ρ)
    | .isP p e => next (ev n M ρ e) fun v ρ => (P.run p v).map fun | .some new => .v (.b true) (new ++ ρ) | Option.none => .v (.b false) ρ
    | .ifE q a b => next (ev n M ρ q) fun v ρ' => match v with
      | .b true => (ev n M ρ' a).map (·.leave ρ)
      | .b false => match b with | .some b => ev n M (pop ρ ρ') b | Option.none => .some (.v .unit (pop ρ ρ'))
      | _ => Option.none
    | .cases e as => next (ev n M ρ e) fun v ρ' => (choose n M ρ' v as).map (·.leave ρ)
    | .whileE q b => loop n M ρ q b
    | .ret e => next (ev n M ρ e) fun v ρ => .some (.ret v ρ)
    | .ask e => next (ev n M ρ e) fun v ρ => match v with | .some v => .some (.v v ρ) | .none => .some (.ret .none ρ) | _ => Option.none
    | .letE p e => next (ev n M ρ e) fun v ρ => match P.run p v with | .some (.some new) => .some (.v .unit (new ++ ρ)) | _ => Option.none
    | .set l e => next (ev n M ρ e) fun w ρ => match l with
      | .index a i =>
        next (match place ρ a with | .some (x, p) => .some (.v (.mut x p) ρ) | Option.none => ev n M ρ a) fun a ρ => next (ev n M ρ i) fun i ρ => match a with
        | .mut x p => (load ρ a).bind fun
          | .vec xs => (nat? i).bind fun i => if i < xs.length then (store ρ x p (.vec (xs.set i w))).map (.v .unit) else Option.none
          | _ => Option.none
        | _ => Option.none
      | l => (place ρ l).bind fun (x, p) => (store ρ x p w).map (.v .unit)
    | .block es e => (seq n M ρ es e).map (·.leave ρ)
/-- Arguments, in order. -/
def evs : Nat → Mod → Env → List E → Option (List V × Env)
  | 0, _, _, _ => Option.none
  | n + 1, M, ρ, es => match es with
    | [] => .some ([], ρ)
    | e :: es => match ev n M ρ e with
      | .some (.v v ρ) => (evs n M ρ es).map fun (vs, ρ) => (v :: vs, ρ)
      | _ => Option.none
def seq : Nat → Mod → Env → List E → Option E → Option Ctl
  | 0, _, _, _, _ => Option.none
  | n + 1, M, ρ, es, e => match es with
    | [] => match e with | .some e => ev n M ρ e | Option.none => .some (.v .unit ρ)
    | x :: es => next (ev n M ρ x) fun _ ρ => seq n M ρ es e
def choose : Nat → Mod → Env → V → List (P × Option E × E) → Option Ctl
  | 0, _, _, _, _ => Option.none
  | n + 1, M, ρ, v, as => match as with
    | [] => Option.none
    | (p, g, e) :: as => (P.run p v).bind fun
      | Option.none => choose n M ρ v as
      | .some new => match g with
        | Option.none => ev n M (new ++ ρ) e
        | .some g => next (ev n M (new ++ ρ) g) fun
          | .b true, ρ => ev n M ρ e
          | .b false, _ => choose n M ρ v as
          | _, _ => Option.none
def loop : Nat → Mod → Env → E → E → Option Ctl
  | 0, _, _, _, _ => Option.none
  | n + 1, M, ρ, q, b => next (ev n M ρ q) fun
    | .b true, ρ => next (ev n M ρ b) fun _ ρ => loop n M ρ q b
    | .b false, ρ => .some (.v .unit ρ)
    | _, _ => Option.none
/-- `a o b` -/
def op : Nat → Mod → String → V → V → Option V
  | 0, _, _, _, _ => Option.none
  | n + 1, M, o, a, b => match comparing o a b with
    | Option.none => binop o a b
    | .some f => (call n M f [a, b]).bind fun r => if o = "==" then .some r else if o = "!=" then (match r with | .b b => .some (.b !b) | _ => Option.none) else ordered o r
/-- `v.m::<ty>(…)` -/
def meth : Nat → Mod → V → String → String → List V → Option V
  | 0, _, _, _, _, _ => Option.none
  | n + 1, M, v, m, ty, vs =>
    if m = "into" then call n M s!"From<Vec> for {ty}::from" [v] else
    if m = "parse" ∧ (ty = "Nat" ∨ ty = "Int") then call n M s!"FromStr for {ty}::from_str" [v] else
    match methodOf M (typeOf v) m with
    | .some f => call n M f.name (v :: vs)
    | Option.none =>
      if typeOf v = "Array" then (call n M "Deref for Array::deref" [v]).bind fun v => meth n M v m ty vs
      else if typeOf v = "Iter" then (drain n M v).bind fun xs => meth n M (.it xs) m ty vs
      else higher (app n M) (fold n M) v m ty vs
/-- All that an iterator of the files' own gives. -/
def drain : Nat → Mod → V → Option (List V)
  | 0, _, _ => Option.none
  | n + 1, M, v => match run n M "Iterator for Iter::next" [v] with
    | .some (.none, _) => .some []
    | .some (.some x, ρ) => (ρ.lookup "self").bind fun v => (drain n M v).map (x :: ·)
    | _ => Option.none
def fold : Nat → Mod → V → V → List V → Option V
  | 0, _, _, _, _ => Option.none
  | n + 1, M, f, w, xs => match xs with | [] => .some w | x :: xs => (app n M f [w, x]).bind fun w => fold n M f w xs
/-- A call of a value. -/
def app : Nat → Mod → V → List V → Option V
  | 0, _, _, _ => Option.none
  | n + 1, M, f, vs => match f with
    | .clo xs e ρ => match ev n M (xs.zip vs ++ ρ) e with | .some (.v v _) => .some v | _ => Option.none
    | .fn f =>
      if f = "Arc::get_mut" then .some (if M.alone n (vs.headD .unit) then .some (vs.headD .unit) else .none)
      else if (M.fns.find? (·.name == fromOf f vs)).isSome then call n M (fromOf f vs) vs else static (M.alone n) f vs
    | _ => Option.none
def call : Nat → Mod → String → List V → Option V
  | 0, _, _, _ => Option.none
  | n + 1, M, f, vs => (run n M f vs).map (·.1)
/-- What a function returns, and what its variables are then. -/
def run : Nat → Mod → String → List V → Option (V × Env)
  | 0, _, _, _ => Option.none
  | n + 1, M, f, vs => match M.fns.find? (·.name == f) with
    | Option.none => Option.none
    | .some g => if g.params.length ≠ vs.length then Option.none else match ev n M (g.params.zip vs).reverse g.body with
      | .some (.v v ρ) | .some (.ret v ρ) => .some (v, ρ)
      | Option.none => Option.none
end

deriving instance ToExpr for P
deriving instance ToExpr for E
deriving instance ToExpr for Func
def ofRt : List Func × List (String × E) × List String := ofItems (numItems ++ rtItems)
elab "rust_rt_functions" : term => return toExpr ofRt.1
elab "rust_rt_constants" : term => return toExpr ofRt.2.1
/-- `rust_rt_function "f"`: the function `f` of the files, written out. -/
elab "rust_rt_function " n:str : term => do
  let some f := ofRt.1.find? (·.name == n.getString) | throwError "rt.rs and num.rs have no function {n.getString} that the model has words for: {ofRt.2.2}"
  return toExpr f
def rt : List Func := rust_rt_functions
def rtConsts : List (String × E) := rust_rt_constants
/-- The runtime, with what is any answer. -/
def rtMod (alone : Nat → V → Bool) : Mod := ⟨rt, rtConsts, alone⟩
end Leanto.Backend.Rust.Rt
