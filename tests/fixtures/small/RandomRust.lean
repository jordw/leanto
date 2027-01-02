import Leanto.Backend.Rust.RustModel
import Leanto.Backend.Rust.RustSyntax
import tests.fixtures.small.Cover
/-!
# The model of Rust, against rustc

Functions made at random, of what gen writes, that call rt.rs, each other and functions that the host passes in; and some that are
chosen, so that every branch of the model is taken (Cover.lean).
`lean --run RandomRust.lean [<n> [<seed>]]` writes them as a program that fails if a call of one gives anything but what the model says of
the function, a tree that is written as gen writes one (RustSyntax.lean).
-/
open Leanto.Backend.Rust Leanto.Backend.Rust.Model
open Read (RE St B Pat arcNew)

cover_model "../../../Leanto/Backend/Rust/RustModel.lean" as Covered broken dots Ctl.leave 1

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

/-- `list` and `arr`: of `Nat`s, and `opt` too; the last three are declared in `start`. -/
inductive T where | nat | int | u (w : Nat) | bool | chr | str | list | arr | opt | record | plain | shape deriving BEq, Inhabited
def name (n : String) : Ast.Ty := .app (n.splitOn "::") []
def of (n : String) (ts : List Ast.Ty) : Ast.Ty := .app (n.splitOn "::") ts
def T.rust : T → Ast.Ty
  | .nat => name "Nat" | .int => name "Int" | .u w => name s!"u{w}" | .bool => name "bool" | .chr => name "char" | .str => name "String"
  | .list => of "rt::List" [name "Nat"] | .arr => of "rt::Array" [name "Nat"] | .opt => of "Option" [name "Nat"]
  | .record => name "Rec" | .plain => name "Plain" | .shape => name "Shape"
def types : List T := [.nat, .nat, .nat, .int, .int, .u 8, .u 32, .u 64, .bool, .chr, .str, .list, .list, .arr, .arr, .opt, .record, .plain, .shape]
def nats : List Nat := [0, 1, 2, 3, 7, 10, 97, 255, 256, 0xd800, 0x1f600, 2 ^ 32 - 1, 2 ^ 53, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 70]
def small : List Nat := [0, 1, 1, 2, 3]
def chrs : List Char := ['a', 'b', 'z', '0', '\'', '\\', '\n', 'é', '\ufffd', '😀']
def strs : List String := ["", "a", "b", "ab", "\"", "\\n", "é", "a😀", "\ufffd", "\ue000"]
def plains : List String := ["Red", "Green", "Blue"]

/-- A value, and Rust that gives it. -/
partial def value : T → G (Val × String)
  | .nat => do let n ← pick (← pick [small, nats]); return (.nat n, s!"Nat::lit(\"{n}\")")
  | .int => do let n ← pick (small ++ nats); let i : Int := if (← upto 2) == 0 then n else -n; return (.int i, s!"Int::lit(\"{i}\")")
  | .u w => do let n := (← pick (small ++ nats)) % 2 ^ w; return (.u w n, s!"{n}u{w}")
  | .bool => do let b := (← upto 2) == 0; return (.bool b, s!"{b}")
  | .chr => do let c ← pick chrs; return (.chr c.toNat, s!"char::from_u32({c.toNat}).unwrap()")
  | .str => do let s ← pick strs; return (.str s, s!"{quote s}.to_owned()")
  | .list => do let vs ← few 5 (value .nat); return (.list (vs.map (·.1)), s!"rt::List::from(vec![{", ".intercalate (vs.map (·.2))}])")
  | .arr => do let vs ← few 5 (value .nat); return (.arr (vs.map (·.1)), s!"rt::Array::from(vec![{", ".intercalate (vs.map (·.2))}])")
  | .opt => do if (← upto 3) == 0 then return (.none, "None") else let (v, t) ← value .nat; return (.some v, s!"Some({t})")
  | .record => do let (a, x) ← value .nat; let (s, y) ← value .str; return (.data ["Rec"] [("a", a), ("s", s)], s!"Rec \{ a: {x}, s: {y} }")
  | .plain => do let k ← pick plains; return (.data ["Plain", k] [], s!"Plain::{k}")
  | .shape => do
    let (a, x) ← value .nat; let (b, y) ← value .nat
    match ← upto 3 with
    | 0 => return (.data ["Shape", "Dot"] [], "Shape::Dot")
    | 1 => return (.data ["Shape", "Circle"] [("r", a)], s!"Shape::Circle \{ r: {x} }")
    | _ => return (.data ["Shape", "Box"] [("w", a), ("h", b)], s!"Shape::Box \{ w: {x}, h: {y} }")
where quote (s : String) := "\"" ++ String.join (s.toList.map fun c => if c == '"' || c == '\\' then s!"\\{c}" else if c == '\n' then "\\n" else c.toString) ++ "\""

/-! ## Trees, shortly -/

def v (x : String) : RE := .path [x]
def pa (p : String) : RE := .path (p.splitOn "::")
def call_ (f : String) (es : List RE) : RE := .call (pa f) es
/-- `e.m(es)` -/
def _root_.Leanto.Backend.Rust.Read.RE.dot (e : RE) (m : String) (es : List RE := []) : RE := .method e m es
def own (e : RE) : RE := e.dot "clone"
def ref (e : RE) : RE := .un "&" e
def int (n : Nat) (w : Option Nat := none) : RE := .int n w
def natLit (n : Nat) : RE := call_ "Nat::lit" [.str s!"{n}"]
def gives (e : RE) : B := .mk [] (some e)
def _root_.Leanto.Backend.Rust.Read.B.after (b : B) (ss : List St) : B := match b with | .mk ts e => .mk (ss ++ ts) e
def ifE (q a b : RE) : RE := .ifE q (gives a) (some (gives b))
def letS (x : String) (t : Ast.Ty) (e : RE) : St := .letS x (some t) (some e)

structure Ctx where
  vars : List (String × T)
  /-- the loops that can be called: the type of what each gathers and gives -/
  loops : List (String × T) := []
def Ctx.add (c : Ctx) (x : String) (t : T) : Ctx := { c with vars := (x, t) :: c.vars.filter (·.1 != x) }

/-- An expression of type `t`, that owns its value. -/
partial def expr (c : Ctx) (d : Nat) (t : T) : G RE := do
  let e (t : T) := expr c (d - 1) t
  let here := (c.vars.filter (·.2 == t)).map (·.1)
  -- a reference: of a variable, or of what an expression gives
  let some_ (t : T) : G RE := do
    let xs := (c.vars.filter (·.2 == t)).map (·.1)
    if (← upto 3) != 0 && !xs.isEmpty then return ref (v (← pick xs)) else return ref (← e t)
  let var (t : T) : G RE := do return v (← pick ((c.vars.filter (·.2 == t)).map (·.1)))
  let lit : G RE := match t with
    | .nat => do if (← upto 4) == 0 then return pa "Nat::ZERO" else if (← upto 3) == 0 then return natLit (← pick nats) else return call_ "Nat::from" [int (← pick small)]
    | .int => do if (← upto 4) == 0 then return pa "Int::ZERO" else return call_ "Int::from" [← pick [.un "-" (int 3), .un "-" (int 1), int 0, int 2, int 7]]
    | .u w => return int ((← pick (small ++ nats)) % 2 ^ w) (some w)
    | .bool => return v (← pick ["true", "false"])
    | .chr => return .chr (← pick ['a', 'b', '\'', '\\', '\n', 'é', '\uffff', '😀']).toNat
    | .str => return (RE.str (← pick strs)).dot "to_owned"
    | .list => pure (call_ "rt::List::new" []) | .arr => pure (call_ "rt::Array::new" [])
    | .opt => return call_ "Some" [← expr c 0 .nat]
    | .record => return .struct ["Rec"] [("a", ← expr c 0 .nat), ("s", ← expr c 0 .str)] none
    | .plain => return .path ["Plain", ← pick plains]
    | .shape => return pa "Shape::Dot"
  if d == 0 || (← upto 6) == 0 then
    if (← upto 4) != 0 && !here.isEmpty then return own (v (← pick here)) else return ← lit
  if (← upto 8) == 0 then return ifE (← e .bool) (← e t) (← e t)
  if (← upto 10) == 0 then if let some (f, _) := c.loops.find? (·.2 == t) then
    return call_ f [← e .list, ← e t, v "f", v "g"]
  let arith (t : T) : G RE := do
    let l ← if (← upto 3) == 0 && !here.isEmpty then pure (ref (v (← pick here))) else e t
    let r ← match ← upto 4 with
      | 0 => pure (int (← pick small)) | 1 => some_ t | _ => e t
    return .bin (← pick ["+", "+", "-", "*", "/", "%"]) l r
  match t with
  | .nat => match ← upto 13 with
    | 0 => return call_ "Nat::from" [← e (.u 64)]
    | 1 => return (← e .int).dot "to_nat"
    | 2 => return (← var .arr).dot "size"
    | 3 => return own (.index (← var .arr) (call_ "rt::index" [← some_ .nat]))
    | 4 => return own ((← var .list).dot "head")
    | 5 => return own ((← var .list).dot "nth" [int (← upto 4)])
    | 6 => return .field (← e .record) "a"
    | 7 => return call_ "f" [← e .nat]
    | 8 => return (own (← var .opt)).dot "unwrap"
    | _ => arith t
  | .int => match ← upto 6 with
    | 0 => return call_ "Int::from" [← e .nat]
    | _ => arith t
  | .u w => match ← upto 8 with
    | 0 => return .cast (← e (.u (← pick [8, 32, 64]))) s!"u{w}"
    | 1 => return (← e .nat).dot s!"to_u{w}_wrapping"
    | 2 => return .bin ">>" (← e t) (int (← upto 8))
    | 3 => return .bin (← pick ["^", "&"]) (← e t) (← e t)
    | 4 => if w == 32 then return .cast (← e .chr) "u32" else lit
    | _ => return (← e t).dot s!"wrapping_{← pick ["add", "sub", "mul"]}" [← e t]
  | .bool => match ← upto 13 with
    | 0 => return .un "!" (← e t)
    | 1 | 2 | 3 => return .bin (← pick ["&&", "||"]) (← e t) (← e t)
    | 4 => return call_ "rt::str_lt" [← some_ .str, ← some_ .str]
    | 5 => return (← var (← pick [T.list, .str])).dot "is_empty"
    | 6 => return (← var .list).dot "ends_at" [int (← upto 4)]
    | 7 => return .isMatch (← var .shape) (← pick [[.path ["Shape", "Dot"]], [.struct ["Shape", "Circle"] [] true], [.path ["Shape", "Dot"], .struct ["Shape", "Box"] [] true]])
    | 8 =>
      let o ← var .opt
      pick [o.dot "is_none", o.dot "is_some", (o.dot "as_ref").dot "is_none"]
    | 9 => return call_ "g" [← e .nat, ← e .nat]
    | 10 => let s ← pick [T.str, .plain, .bool]; return .bin (← pick ["==", "!="]) (← e s) (← e s)
    | _ => do
      let s ← pick [T.nat, .nat, .int, .u 8, .u 64, .chr]
      let o ← pick ["<", "<=", ">", ">=", "==", "!="]
      if (← upto 3) == 0 && s != .chr then return .bin o (← var s) (int (← pick small))
      return .bin o (← e s) (← e s)
  | .chr => match ← upto 2 with
    | 0 => return call_ "rt::char_of_nat" [← some_ .nat]
    | _ => lit
  | .str => match ← upto 5 with
    | 0 => return (← e .nat).dot "to_string"
    | 1 => return call_ "rt::string" [ref (call_ "rt::chars" [← some_ .str])]
    | 2 => return call_ "rt::string" [ref (call_ "rt::cons" [← e .chr, call_ "rt::reverse" [call_ "rt::chars" [← some_ .str]]])]
    | 3 => return .field (← e .record) "s"
    | _ => return .bin "+" (← e t) (← some_ .str)
  | .list => match ← upto 7 with
    | 0 => return call_ "rt::reverse" [← e t]
    | 1 => return call_ "rt::reverse_onto" [← e t, ← e t]
    | 2 => return call_ "rt::list_of" [← some_ .arr]
    | 3 => return (own (← var t)).dot "tail"
    | _ => return call_ "rt::cons" [← e .nat, ← e t]
  | .arr => match ← upto 7 with
    | 0 => return call_ "rt::set" [← some_ .nat, ← e .nat, ← e t]
    | 1 => return call_ "rt::append" [← e t, ← some_ t]
    | 2 | 3 => return call_ "rt::slice" [← some_ t, ← some_ .nat, ← some_ .nat]
    | 4 => return call_ "rt::array" [← some_ .list]
    | _ => return call_ "rt::push" [← e .nat, ← e t]
  | .opt => return call_ "Some" [← e .nat]
  | .record => match ← upto 3 with
    | 0 => return .struct ["Rec"] [("a", ← e .nat)] (some (← e t))
    | 1 => return .struct ["Rec"] [("s", ← e .str)] (some (← e t))
    -- (the fields the other way round, too)
    | _ => return .struct ["Rec"] [("s", ← e .str), ("a", ← e .nat)] none
  | .plain => lit
  | .shape => match ← upto 2 with
    | 0 => return .struct ["Shape", "Circle"] [("r", ← e .nat)] none
    | _ => return .struct ["Shape", "Box"] [("w", ← e .nat), ("h", ← e .nat)] none

def params : List (String × T) := [("a", .nat), ("b", .nat), ("i", .int), ("u", .u 8), ("v", .u 32), ("w", .u 64), ("q", .bool), ("c", .chr), ("s", .str), ("l0", .list),
  ("xs", .arr), ("o", .opt), ("r", .record), ("p", .plain), ("h", .shape)]

/-- Code that always leaves with a `t`: the last is a value, or all return. -/
partial def body (c : Ctx) (d : Nat) (t : T) (tail : Bool) : G B := do
  let more (c : Ctx) (tail := tail) := body c (d - 1) t tail
  let out (e : RE) : B := if tail then gives e else .mk [.run (.ret e)] none
  if d == 0 then return out (← if t == .opt && (← upto 3) == 0 then pure (v "None") else expr c 2 t)
  let x := s!"x{← upto 8}"
  let here (x y : String) (e : RE := own (v y)) : St := letS x T.nat.rust e
  match ← upto 11 with
  | 0 | 1 | 2 => do
    let s ← pick types
    let e ← if s == .opt && (← upto 3) == 0 then pure (v "None") else expr c 2 s
    return (← more (c.add x s)).after [letS x s.rust e]
  | 3 | 4 => do
    -- (what a `let` gave a value isn't assigned again: gen writes no `let mut`)
    let (y, s) ← pick (c.vars.filter params.contains)
    return (← more c).after [.assign y (← expr c 2 s)]
  | 5 => return (← more (c.add x .nat)).after [.letElse (.tuple ["Some"] (some x)) (ref (← var c .opt)) (← more c false), here x x]
  | 6 =>
    -- (a borrowed variable isn't assigned: its value is another's by then)
    let y := s!"y{d}"
    return gives (.ifLet (.tuple ["Some"] (some y)) (ref (← var c .opt)) ((← more (c.add x .nat)).after [here x y]) (some (← more c)))
  | 7 => return gives (.ifE (← expr c 2 .bool) (← more c) (some (← more c)))
  | 8 => return (← more c).after [.run (.ifE (← expr c 2 .bool) (← more c false) none)]
  | 9 =>
    let y := s!"y{d}"; let z := s!"z{d}"
    return gives (.matchE (ref (← expr c 1 .shape)) [
      ([.path ["Shape", "Dot"]], .block (← more c)),
      ([.struct ["Shape", "Circle"] [("r", y)] false], .block ((← more (c.add x .nat)).after [here x y])),
      ([.struct ["Shape", "Box"] [("w", y), ("h", z)] false], .block ((← more (c.add x .nat)).after [here x y (.bin "-" (ref (.un "*" (v y))) (v z))]))])
  | _ =>
    let red : Pat := .path ["Plain", "Red"]
    return gives (.matchE (← expr c 1 .plain) [(← pick [[red], [red, .path ["Plain", "Blue"]]], .block (← more c)), ([.wild], .block (← more c))])
where var (c : Ctx) (t : T) : G RE := do return v (← pick ((c.vars.filter (·.2 == t)).map (·.1)))

/-- Functions of the host: of one number, and of two. -/
def host : Nat → List Val → Option Val
  | 0, [.nat n] => some (.nat (n * n + 1)) | 1, [.nat n] => some (.nat (n / 2))
  | 2, [.nat n, .nat m] => some (.bool (n < m)) | 3, [.nat n, .nat m] => some (.bool ((n + m) % 2 == 0)) | _, _ => none
def hostText : List String := ["&|n: Nat| &n * &n + 1", "&|n: Nat| n / 2", "&|n: Nat, m: Nat| n < m", "&|n: Nat, m: Nat| (n + m) % 2 == 0"]
/-- A function with the parameters `ps`, that can be assigned to, and two of the host's. -/
def function (name_ : String) (ps : List (String × T)) (t : T) (loop : Bool) (body : B) : RsFn :=
  { pub := false, ret := t.rust
    params := ps.map (fun (x, t) => (.bind true x, t.rust)) ++ [(.bind false "f", .dynFn [name "Nat"] (name "Nat")), (.bind false "g", .dynFn [name "Nat", name "Nat"] (name "bool"))]
    fn := { name := name_, params := ps.map (·.1) ++ ["f", "g"], loop, body } }

/-- A loop over a list, that gathers a `t`. -/
def loopFn (name : String) (t : T) : G RsFn := do
  -- (each variable that an expression may need, of some value)
  let c : Ctx := { vars := ("l", .list) :: ("acc", t) :: params }
  let lets ← params.mapM fun (x, t) => return letS x t.rust (← fixed t)
  let on : St := .assign "l" ((v "l").dot "tail")
  let step : St := .assign "acc" (← expr c 2 t)
  let skip ← if (← upto 2) == 0 then pure [St.run (.ifE (← expr c 2 .bool) (.mk [on, .run .cont] none) none)] else pure []
  let ends : St := .run (.ifE ((v "l").dot "is_empty") (.mk [.run (.ret (← expr { vars := [("acc", t)] } 0 t))] none) none)
  return function name [("l", .list), ("acc", t)] t true (.mk (ends :: lets ++ letS "a" T.nat.rust (own ((v "l").dot "head")) :: skip ++ [step, on]) none)
where fixed (t : T) : G RE := match t with
  | .opt => pure (call_ "Some" [call_ "Nat::from" [int 2]]) | .list => pure (own (v "l")) | .arr => pure (call_ "rt::array" [ref (v "l")])
  | t => expr { vars := [] } 0 t

/-- What a value is shown as, here and in `start`. -/
partial def shown : Val → Option String
  | .nat n | .u _ n | .chr n => some s!"{n}" | .int i => some s!"{i}" | .bool b => some s!"{b}"
  | .str s => some s!"{s.toList.map (·.toNat)}"
  | .list vs | .arr vs => return s!"[{", ".intercalate (← vs.mapM shown)}]"
  | .none => some "None" | .some v => return s!"Some({← shown v})"
  | .data ["Rec"] fs => return s!"Rec({← shown (← fs.lookup "a")}, {← shown (← fs.lookup "s")})"
  | .data [_, k] [] => some k
  | .data ["Shape", "Circle"] fs => return s!"Circle({← shown (← fs.lookup "r")})"
  | .data ["Shape", "Box"] fs => return s!"Box({← shown (← fs.lookup "w")}, {← shown (← fs.lookup "h")})"
  | _ => none

def start := r#"#![allow(warnings, arithmetic_overflow, unconditional_panic)]
mod num;
mod rt;
use rt::{Int, Nat};
#[derive(Clone)]
pub struct Rec { a: Nat, s: String }
#[derive(Clone, PartialEq)]
pub enum Plain { Red, Green, Blue }
#[derive(Clone)]
pub enum Shape { Dot, Circle { r: Nat }, Box { w: Nat, h: Nat } }
pub struct Mark;
trait Shown { fn shown(&self) -> String; }
fn all<'a, T: Shown + 'a>(xs: impl Iterator<Item = &'a T>) -> String { format!("[{}]", xs.map(|x| x.shown()).collect::<Vec<_>>().join(", ")) }
macro_rules! plainly { ($($t:ty)*) => { $(impl Shown for $t { fn shown(&self) -> String { self.to_string() } })* } }
plainly!(Nat Int u8 u32 u64 bool);
impl Shown for char { fn shown(&self) -> String { (*self as u32).to_string() } }
impl Shown for String { fn shown(&self) -> String { all(self.chars().collect::<Vec<_>>().iter()) } }
impl Shown for rt::List<Nat> { fn shown(&self) -> String { all(self.iter()) } }
impl Shown for rt::Array<Nat> { fn shown(&self) -> String { all(self.iter()) } }
impl Shown for Option<Nat> { fn shown(&self) -> String { match self { None => "None".to_owned(), Some(x) => format!("Some({})", x.shown()) } } }
impl Shown for Rec { fn shown(&self) -> String { format!("Rec({}, {})", self.a.shown(), self.s.shown()) } }
impl Shown for Plain { fn shown(&self) -> String { match self { Plain::Red => "Red", Plain::Green => "Green", Plain::Blue => "Blue" }.to_owned() } }
impl Shown for Shape {
    fn shown(&self) -> String {
        match self { Shape::Dot => "Dot".to_owned(), Shape::Circle { r } => format!("Circle({})", r.shown()), Shape::Box { w, h } => format!("Box({}, {})", w.shown(), h.shown()) }
    }
}
fn is<T: Shown>(wrong: &mut u32, name: &str, want: &str, f: impl FnOnce() -> T) {
    let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f().shown())).unwrap_or("a panic".to_owned());
    if got != want {
        *wrong += 1;
        if *wrong < 6 { eprintln!("{name}: {got}, and the model gives {want}"); }
    }
}
fn isnt(wrong: &mut u32, fault: &str, calls: &[(&str, &dyn Fn() -> String)]) {
    if calls.iter().all(|(want, f)| std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).is_ok_and(|got| got == *want)) {
        *wrong += 1;
        eprintln!("the model can have this wrong, and no program shows it: {fault}");
    }
}
"#

/-- Functions that take the branches of the model that the random ones don't: what each gives, and its body. -/
def chosen : List (T × B) :=
  let u16 := name "u16"; let nat := name "Nat"; let usize := name "usize"; let map (t : String) := of "rt::Map" [nat, name t]
  let none_ := call_ "rt::Map::new" []; let arr := call_ "rt::Array::new" []; let from_ (n : Nat) := call_ "Nat::from" [int n]
  let a := v "a"; let b := v "b"; let s := v "s"; let xs := v "xs"; let m := v "m"; let x := v "x"; let y := v "y"; let l0 := v "l0"; let o := v "o"
  let node (e : RE) := e.dot "node"
  let some_ : Pat := .tuple ["Some"] (some "x")
  let does (ss : List St) (e : RE) : B := .mk ss (some e)
  let leaves (e : RE) : B := .mk [.run (.ret e)] none
  [(.nat, does [letS "x" u16 (int 3), letS "y" u16 (.cast (v "v") "u16"), letS "z" u16 (a.dot "to_u16_wrapping")]
      (call_ "Nat::from" [.cast (.bin "^" (.bin "^" (x.dot "wrapping_mul" [y]) (v "z")) (int 65535 (some 16))) "u64"])),
  (.nat, does [letS "k" usize (int 1)] (own (.index xs (v "k")))),
  (.nat, gives (own (.index xs (int 0)))),
  (.str, gives (s.dot "to_string")),
  (.arr, gives (call_ "rt::Array::from" [xs.dot "to_vec"])),
  (.arr, gives (call_ "rt::Array::from" [call_ "rt::into_vec" [xs]])),
  (.nat, does [.letS "n" none (some (int 0))] (own (.index xs (v "n")))),
  (.nat, does [letS "m" (map "String") none_] (ifE (m.dot "is_empty") a b)),
  (.str, does [letS "m" (map "String") (call_ "rt::node" [from_ 1, a, s, none_, none_])]
    (ifE (.bin "||" (m.dot "is_empty") (.un "!" ((RE.field (node m) "left").dot "is_empty"))) ((RE.str "").dot "to_owned")
      (.bin "+" (.bin "+" (own (.field (node m) "val")) (ref ((RE.field (node m) "key").dot "to_string"))) (ref ((RE.field (node m) "size").dot "to_string"))))),
  (.nat, does [letS "l" (map "bool") (call_ "rt::node" [from_ 1, a, v "q", none_, none_]), letS "m" (map "bool") (call_ "rt::node" [from_ 2, b, v "true", v "l", none_])]
    (ifE (.field (node (.field (node m) "left")) "val") (own (.field (node (.field (node m) "left")) "key")) (own (.field (node m) "key")))),
  (.str, does [letS "t" (.tup [nat, name "String"]) (.tuple [a, s])] (.bin "+" ((RE.field (v "t") "0").dot "to_string") (ref (.field (v "t") "1")))),
  (.list, does [letS "ls" (of "rt::List" [T.list.rust]) (call_ "rt::cons" [own l0, call_ "rt::cons" [call_ "rt::reverse" [l0], call_ "rt::List::new" []]])]
    (ifE (v "q") (own ((v "ls").dot "head")) (own ((v "ls").dot "nth" [int 1])))),
  (.arr, does [letS "ys" (of "rt::Array" [T.arr.rust]) (call_ "rt::push" [own xs, call_ "rt::push" [call_ "rt::push" [a, xs], arr]])]
    (ifE (v "q") (own (.index (v "ys") (int 0))) (own (.index (v "ys") (int 1))))),
  (.int, gives (.bin "+" (call_ "Int::lit" [.str "-123456789012345678901234567890"]) (ref (v "i")))),
  (.nat, does [letS "m" (name "Mark") (v "Mark")] a),
  (.nat, gives (.matchE (ref o) [([.path ["None"]], a), ([some_], own x)])),
  (.nat, gives (.matchE (ref o) [([.tuple ["Some"] none], a), ([.path ["None"]], b)])),
  (.nat, does [.run (.ifLet some_ (ref o) (leaves (own x)) none)] a),
  -- a shared pointer is the value that it points to
  (.nat, does [letS "p" (.app ["std", "sync", "Arc"] [nat]) (.un arcNew a), letS "r" (.app ["std", "sync", "Arc"] [nat]) (own (v "p"))]
    (ifE (v "q") (.bin "+" ((v "p").dot "as_ref") (ref b)) (own ((v "r").dot "as_ref")))),
  (.nat, does [.letS "x" (some nat) none, .run (.ifE (v "q") (.mk [.assign "x" a] none) (some (.mk [.assign "x" b] none)))] x),
  -- (and some that would show what is wrong with a model: `blind`)
  (.nat, does [letS "x" nat a, letS "y" nat (.block (does [letS "x" nat (own b), letS "z" nat (.bin "+" (ref x) (ref x))] (v "z")))] (.bin "+" (ref x) (ref y))),
  (.arr, gives (call_ "rt::append" [call_ "rt::push" [a, arr], ref (call_ "rt::push" [b, arr])])),
  (.nat, does [letS "x" nat a, .run (.ifLet some_ (ref o) (leaves (own x)) none)] x),
  (.nat, does [letS "x" nat a, .letElse some_ (ref o) (leaves b)] (own x)),
  (.nat, does [letS "n" usize (int 2)] (ifE (.bin "<" (v "n") (int 3)) a b)),
  (.nat, does [letS "u" (name "u64") ((a.dot "to_u64_wrapping").dot "wrapping_sub" [(RE.bin "+" (ref a) (ref a)).dot "to_u64_wrapping"])]
    (ifE (.bin "<" (.cast (v "u") "i64") (.cast (b.dot "to_u64_wrapping") "i64")) a b)),
  (.nat, gives (ifE (.bin "<" (ref a) (ref a)) a b)),
  (.nat, gives (ifE (.bin "<" (v "w") (own (v "w"))) a b)),
  (.nat, gives (ifE (.bin "<" (v "c") (v "c")) a b)),
  (.nat, gives (call_ "Nat::from" [.cast (.cast (v "w") "u8") "u64"]))]
/-- The faults that no program can show, and why. -/
def blind : List (String × String) :=
  let held := "rustc refuses a literal that its type doesn't hold"
  [("like: 0 ≤ i ∧ i < 2 ^ 64, ∨", held), ("like: i < 2 ^ 64, ≤", held), ("like: 2, 3", held), ("like: 64, 65", held),
  ("like: -(2 ^ 63) ≤ i ∧ i < 2 ^ 63, ∨", held), ("like: -(2 ^ 63) ≤ i, <", "it says less, of a number that no program here has"), ("like: 2, 3 (2)", held), ("like: 63, 64", held),
  ("like: i < 2 ^ 63, ≤", held), ("like: 2, 3 (3)", held), ("like: 63, 64 (2)", held), ("like: 0 ≤ i ∧ i < 2 ^ (if w = 0…", held), ("like: i < 2 ^ (if w = 0…", held),
  ("like: 2, 3 (4)", held), ("like: 64, 65 (2)", held), ("eval: k < 2 ^ w, ≤", held), ("eval: 2, 3", held),
  ("static: 0, 1", "only what it is is asked, and not which"), ("typed: 0, 1", "only what it is is asked, and not which"),
  ("eval: 0, 1 (2)", "only what it is is asked, and not which"), ("eval: .u 0 0, arguments 1 and 2 changed for each other", "it is the same"),
  ("static: r = \"rt\" ∧ t = \"Array\" ∧ f = \"from\", ∨", "no other function of two names in a path takes an array"), ("static: t = \"Array\" ∧ f = \"from\", ∨", "no other function of two names in a path takes an array"),
  ("static: r = \"rt\" ∧ f = \"new\", ∨", "no other function of two names in a path takes nothing"), ("global: k = \"ZERO\" ∧ t = \"Int\", ∨", "rt.rs has no other constants"),
  ("typed: number ty = \"Nat\" ∨ number ty = \"Int\", ∧", "rustc refuses a literal for these"),
  ("binop: b < w, ≤", "rustc is told here to let it through, and wraps it")]
/-- The branches of the model that nothing can take, and why. -/
def never : List (String × String) := [("set: []", "`stmts` gives a value only to a variable that there is")]

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD Small.Cover.programs
  let mut g := mkStdGen ((args[1]?.bind String.toNat?).getD 1)
  let mut known := 0
  let mut asked : Array (Small.Cover.Call String) := #[]
  let mut taken : Std.HashSet Nat := {}
  let mut calls : Array String := #[]
  IO.println start
  for i in List.range (n + chosen.length) do
    let make : G (List RsFn × List (List (Val × String) × List Nat)) := do
      if let some (t, b) := chosen[i - n]? then if n ≤ i then
        return ([function s!"f{i}" params t false b], ← (List.range 12).mapM fun _ => return (← params.mapM (value ·.2), [0, 2]))
      let t ← pick types; let s ← pick types
      let loops ← [t, s].zipIdx.mapM fun (t, k) => return (s!"l{i}_{k}", ← loopFn s!"l{i}_{k}" t, t)
      let b ← body { vars := params, loops := loops.map fun (n, _, t) => (n, t) } 3 t true
      return (loops.map (·.2.1) ++ [function s!"f{i}" params t false b], ← (List.range 5).mapM fun _ => return (← params.mapM (value ·.2), [← upto 2, 2 + (← upto 2)]))
    let ((made, argss), g') := make.run g
    g := g'
    for f in made do
      let wrong := RsFile.odd { items := [.fn f] }
      unless wrong.isEmpty do IO.eprintln s!"not written, for {wrong}:\n{f.text}"; return 1
      IO.println f.text
    let fns := made.map (·.fn)
    for (vs, ks) in argss do
      let all := fns
      let text := s!"f{i}({", ".intercalate (vs.map (·.2) ++ ks.map (hostText[·]!))})"
      asked := asked.push ⟨s!"f{i}", text, (call (R := Leanto.Backend.Rust.Model.model) 400 ⟨fns, host⟩ s!"f{i}" (vs.map (·.1) ++ ks.map .fn)).bind shown,
        fun _ => (Covered.call (R := Leanto.Backend.Rust.Covered.model) 400 ⟨all, host⟩ s!"f{i}" (vs.map (·.1) ++ ks.map .fn)).bind shown⟩
      if let some v := call (R := Leanto.Backend.Rust.Model.model) 400 ⟨fns, host⟩ s!"f{i}" (vs.map (·.1) ++ ks.map .fn) then
        let some w := shown v | IO.eprintln s!"f{i} gives {repr v}"; return 1
        let (again, hits) ← Small.Cover.taking fun _ => Covered.call (R := Leanto.Backend.Rust.Covered.model) 400 ⟨fns, host⟩ s!"f{i}" (vs.map (·.1) ++ ks.map .fn)
        if again != some v then IO.eprintln s!"f{i}: the model with its branches noted gives something else"; return 1
        taken := taken.insertMany hits
        known := known + 1
        calls := calls.push s!"is(wrong, \"f{i}\", {value.quote w}, || f{i}({", ".intercalate (vs.map (·.2) ++ ks.map (hostText[·]!))}));"
  -- (fewer programs, or others, may miss a branch that is rare)
  let mut told := ""
  let mut asks : List (String × List (String × String)) := []
  let missed := (Covered.rules.filter (!taken.contains ·.at_)).length
  IO.eprintln s!"the programs take {Covered.rules.length - missed} of the {Covered.rules.length} branches of RustModel.lean"
  if args.isEmpty then
    let wrong := Small.Cover.wrong "Leanto/Backend/Rust/RustModel.lean" Covered.rules taken never
    for w in wrong do IO.eprintln w
    unless wrong.isEmpty do return 1
    let some (what, more) ← Small.Cover.judge [("Leanto/Backend/Rust/RustModel.lean", Covered.faults, blind)] asked [("call: g.loop, turned around", "what is no loop would be one")] | return 1
    told := s!"; {what}"
    asks := more
  -- a model that says nothing is not one that agrees
  if known < 2 * n then IO.eprintln s!"the model gives only {known} of {5 * n}"; return 1
  -- (in parts: rustc is slow with one long function)
  for k in List.range (calls.size / 50 + 1) do
    IO.println s!"fn part{k}(wrong: &mut u32) \{\n{"\n".intercalate ((calls.toList.drop (50 * k)).take 50)}\n}"
  IO.println "fn main() {\nstd::panic::set_hook(Box::new(|_| {}));\nlet mut wrong = 0;"
  for k in List.range (calls.size / 50 + 1) do IO.println s!"part{k}(&mut wrong);"
  for (fault, cs) in asks do IO.println s!"isnt(&mut wrong, {value.quote fault}, &[{", ".intercalate (cs.map fun (v, text) => s!"({value.quote v}, &|| {text}.shown())")}]);"
  IO.println s!"if wrong > 0 \{ eprintln!(\"\{wrong} wrong\"); std::process::exit(1); }\nprintln!(\"the model gives what rustc's program gives: {known} calls of {n + chosen.length} functions{told}\");\n}"
  return 0
