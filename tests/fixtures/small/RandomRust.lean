import Leanto.Backend.Rust.RustModel
import tests.fixtures.small.Cover
/-!
# The model of Rust, against rustc

Functions made at random, of what gen writes, that call rt.rs, each other and functions that the host passes in; and some that are
chosen, so that every branch of the model is taken (Cover.lean).
`lean --run RandomRust.lean [<n> [<seed>]]` writes them as a program that fails if a call of one gives anything but what the model says of
the function that `readFn` reads its text as.
-/
open Leanto.Backend.Rust Leanto.Backend.Rust.Model

cover_model "../../../Leanto/Backend/Rust/RustModel.lean" as Covered broken dots Ctl.leave 1

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def few {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

/-- `list` and `arr`: of `Nat`s, and `opt` too; the last three are declared in `start`. -/
inductive T where | nat | int | u (w : Nat) | bool | chr | str | list | arr | opt | record | plain | shape deriving BEq, Inhabited
def T.rust : T → String
  | .nat => "Nat" | .int => "Int" | .u w => s!"u{w}" | .bool => "bool" | .chr => "char" | .str => "String" | .list => "rt::List<Nat>" | .arr => "rt::Array<Nat>"
  | .opt => "Option<Nat>" | .record => "Rec" | .plain => "Plain" | .shape => "Shape"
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

structure Ctx where
  vars : List (String × T)
  /-- the loops that can be called: the type of what each gathers and gives -/
  loops : List (String × T) := []
def Ctx.add (c : Ctx) (x : String) (t : T) : Ctx := { c with vars := (x, t) :: c.vars.filter (·.1 != x) }

/-- An expression of type `t`, that owns its value. `bare`: with nothing around it that keeps an operator out. -/
partial def expr (c : Ctx) (d : Nat) (t : T) (bare : Bool := false) : G String := do
  let e (t : T) := expr c (d - 1) t
  let here := (c.vars.filter (·.2 == t)).map (·.1)
  let par (s : String) := if bare then s else s!"({s})"
  -- a reference: of a variable, or of what an expression gives
  let ref (t : T) : G String := do
    let xs := (c.vars.filter (·.2 == t)).map (·.1)
    if (← upto 3) != 0 && !xs.isEmpty then return s!"&{← pick xs}" else return s!"&{← e t}"
  let var (t : T) : G String := do pick ((c.vars.filter (·.2 == t)).map (·.1))
  let lit : G String := match t with
    | .nat => do if (← upto 4) == 0 then return "Nat::ZERO" else if (← upto 3) == 0 then return s!"Nat::lit(\"{← pick nats}\")" else return s!"Nat::from({← pick small})"
    | .int => do if (← upto 4) == 0 then return "Int::ZERO" else return s!"Int::from({← pick ["-3", "-1", "0", "2", "7"]})"
    | .u w => do return s!"{(← pick (small ++ nats)) % 2 ^ w}u{w}"
    | .bool => pick ["true", "false"]
    | .chr => pick ["'a'", "'b'", "'\\''", "'\\\\'", "'\\n'", "'é'", "'\\u{ffff}'", "'😀'"]
    | .str => return s!"{value.quote (← pick strs)}.to_owned()"
    | .list => pure "rt::List::new()" | .arr => pure "rt::Array::new()"
    | .opt => return s!"Some({← expr c 0 .nat true})"
    | .record => return s!"Rec \{ a: {← expr c 0 .nat true}, s: {← expr c 0 .str true} }"
    | .plain => return s!"Plain::{← pick plains}"
    | .shape => return "Shape::Dot"
  -- (a structure's braces would be a block's, where one follows)
  let boxed (t : T) (s : String) := if t == .record || t == .shape then s!"({s})" else s
  if d == 0 || (← upto 6) == 0 then
    if (← upto 4) != 0 && !here.isEmpty then return s!"{← pick here}.clone()" else return boxed t (← lit)
  if (← upto 8) == 0 then return s!"(if {← expr c (d - 1) .bool true} \{ {← expr c (d - 1) t true} } else \{ {← expr c (d - 1) t true} })"
  if (← upto 10) == 0 then if let some (f, _) := c.loops.find? (·.2 == t) then
    return s!"{f}({← expr c (d - 1) .list true}, {← expr c (d - 1) t true}, f, g)"
  -- operators group as they do where nothing says otherwise
  let arith (t : T) : G String := do
    let l ← if (← upto 3) == 0 && !here.isEmpty then pure s!"&{← pick here}" else expr c (d - 1) t (← upto 2 <&> (· == 0))
    let r ← match ← upto 4 with
      | 0 => pure s!"{← pick small}" | 1 => ref t | _ => e t
    return par s!"{l} {← pick ["+", "+", "-", "*", "/", "%"]} {r}"
  match t with
  | .nat => match ← upto 13 with
    | 0 => return s!"Nat::from({← e (.u 64)})"
    | 1 => return s!"{← e .int}.to_nat()"
    | 2 => return s!"{← var .arr}.size()"
    | 3 => return s!"{← var .arr}[rt::index({← ref .nat})].clone()"
    | 4 => return s!"{← var .list}.head().clone()"
    | 5 => return s!"{← var .list}.nth({← upto 4}).clone()"
    | 6 => return s!"{← e .record}.a"
    | 7 => return s!"f({← expr c (d - 1) .nat true})"
    | 8 => return s!"{← var .opt}.clone().unwrap()"
    | _ => arith t
  | .int => match ← upto 6 with
    | 0 => return s!"Int::from({← e .nat})"
    | _ => arith t
  | .u w => match ← upto 8 with
    | 0 => return s!"({← e (.u (← pick [8, 32, 64]))} as u{w})"
    | 1 => return s!"{← e .nat}.to_u{w}_wrapping()"
    | 2 => return s!"({← e t} >> {← upto 8})"
    | 3 => return par s!"{← e t} {← pick ["^", "&"]} {← expr c (d - 1) t (← upto 2 <&> (· == 0))}"
    | 4 => if w == 32 then return s!"({← e .chr} as u32)" else lit
    | _ => return s!"{← e t}.wrapping_{← pick ["add", "sub", "mul"]}({← expr c (d - 1) t true})"
  | .bool => match ← upto 13 with
    | 0 => return s!"!{← e t}"
    | 1 | 2 | 3 => return par s!"{← expr c (d - 1) t (← upto 2 <&> (· == 0))} {← pick ["&&", "||"]} {← e t}"
    | 4 => return s!"rt::str_lt({← ref .str}, {← ref .str})"
    | 5 => return s!"{← var (← pick [T.list, .str])}.is_empty()"
    | 6 => return s!"{← var .list}.ends_at({← upto 4})"
    | 7 => return s!"matches!({← var .shape}, {← pick ["Shape::Dot", "Shape::Circle { .. }", "Shape::Dot | Shape::Box { .. }"]})"
    | 8 => return s!"{← var .opt}.{← pick ["is_none", "is_some", "as_ref().is_none"]}()"
    | 9 => return s!"g({← expr c (d - 1) .nat true}, {← expr c (d - 1) .nat true})"
    | 10 => let s ← pick [T.str, .plain, .bool]; return s!"({← e s} {← pick ["==", "!="]} {← e s})"
    | _ => do
      let s ← pick [T.nat, .nat, .int, .u 8, .u 64, .chr]
      let o ← pick ["<", "<=", ">", ">=", "==", "!="]
      if (← upto 3) == 0 && s != .chr then return s!"({← var s} {o} {← pick small})"
      return s!"({← e s} {o} {← e s})"
  | .chr => match ← upto 2 with
    | 0 => return s!"rt::char_of_nat({← ref .nat})"
    | _ => lit
  | .str => match ← upto 5 with
    | 0 => return s!"{← e .nat}.to_string()"
    | 1 => return s!"rt::string(&rt::chars({← ref .str}))"
    | 2 => return s!"rt::string(&rt::cons({← expr c (d - 1) .chr true}, rt::reverse(rt::chars({← ref .str}))))"
    | 3 => return s!"{← e .record}.s"
    | _ => return par s!"{← e t} + {← ref .str}"
  | .list => match ← upto 7 with
    | 0 => return s!"rt::reverse({← expr c (d - 1) t true})"
    | 1 => return s!"rt::reverse_onto({← expr c (d - 1) t true}, {← expr c (d - 1) t true})"
    | 2 => return s!"rt::list_of({← ref .arr})"
    | 3 => return s!"{← var t}.clone().tail()"
    | _ => return s!"rt::cons({← expr c (d - 1) .nat true}, {← expr c (d - 1) t true})"
  | .arr => match ← upto 7 with
    | 0 => return s!"rt::set({← ref .nat}, {← expr c (d - 1) .nat true}, {← expr c (d - 1) t true})"
    | 1 => return s!"rt::append({← expr c (d - 1) t true}, {← ref t})"
    | 2 | 3 => return s!"rt::slice({← ref t}, {← ref .nat}, {← ref .nat})"
    | 4 => return s!"rt::array({← ref .list})"
    | _ => return s!"rt::push({← expr c (d - 1) .nat true}, {← expr c (d - 1) t true})"
  | .opt => return s!"Some({← expr c (d - 1) .nat true})"
  | .record => match ← upto 3 with
    | 0 => return s!"(Rec \{ a: {← expr c (d - 1) .nat true}, ..{← e t} })"
    | 1 => return s!"(Rec \{ s: {← expr c (d - 1) .str true}, ..{← e t} })"
    -- (the fields the other way round, too)
    | _ => return s!"(Rec \{ s: {← expr c (d - 1) .str true}, a: {← expr c (d - 1) .nat true} })"
  | .plain => lit
  | .shape => match ← upto 2 with
    | 0 => return s!"(Shape::Circle \{ r: {← expr c (d - 1) .nat true} })"
    | _ => return s!"(Shape::Box \{ w: {← expr c (d - 1) .nat true}, h: {← expr c (d - 1) .nat true} })"

def inner (ls : List String) : List String := ls.map ("    " ++ ·)
/-- Lines that always leave with a `t`: the last is a value, or all return. -/
partial def body (c : Ctx) (d : Nat) (t : T) (tail : Bool) : G (List String) := do
  let more (c : Ctx) (tail := tail) := body c (d - 1) t tail
  let out (e : String) := if tail then [e] else [s!"return {e};"]
  if d == 0 then return out (← if t == .opt && (← upto 3) == 0 then pure "None" else expr c 2 t true)
  let x := s!"x{← upto 8}"
  match ← upto 11 with
  | 0 | 1 | 2 => do
    let s ← pick types
    let e ← if s == .opt && (← upto 3) == 0 then pure "None" else expr c 2 s true
    return s!"let mut {x}: {s.rust} = {e};" :: (← more (c.add x s))
  | 3 | 4 => do
    let (y, s) ← pick c.vars
    if y == "l" then return ← more c
    return s!"{y} = {← expr c 2 s true};" :: (← more c)
  | 5 => return s!"let Some({x}) = &{← var c .opt} else \{" :: inner (← more c false) ++ ["};"] ++ s!"let mut {x}: Nat = {x}.clone();" :: (← more (c.add x .nat))
  | 6 =>
    -- (a borrowed variable isn't assigned: its value is another's by then)
    let y := s!"y{d}"
    return s!"if let Some({y}) = &{← var c .opt} \{" :: inner (s!"let mut {x}: Nat = {y}.clone();" :: (← more (c.add x .nat))) ++ "} else {" :: inner (← more c) ++ ["}"]
  | 7 => return s!"if {← expr c 2 .bool true} \{" :: inner (← more c) ++ "} else {" :: inner (← more c) ++ ["}"]
  | 8 => return s!"if {← expr c 2 .bool true} \{" :: inner (← more c false) ++ "}" :: (← more c)
  | 9 =>
    let y := s!"y{d}"; let z := s!"z{d}"
    return s!"match &{← expr c 1 .shape} \{" :: inner ("Shape::Dot => {" :: inner (← more c) ++
      s!"} Shape::Circle \{ r: {y} } => \{" :: inner (s!"let mut {x}: Nat = {y}.clone();" :: (← more (c.add x .nat))) ++
      s!"} Shape::Box \{ w: {y}, h: {z} } => \{" :: inner (s!"let mut {x}: Nat = &*{y} - {z};" :: (← more (c.add x .nat))) ++ ["}"]) ++ ["}"]
  | _ =>
    return s!"match {← expr c 1 .plain} \{" :: inner (s!"Plain::Red{← pick ["", " | Plain::Blue"]} => \{" :: inner (← more c) ++ "} _ => {" :: inner (← more c) ++ ["}"]) ++ ["}"]
where var (c : Ctx) (t : T) : G String := do pick ((c.vars.filter (·.2 == t)).map (·.1))

def params : List (String × T) := [("a", .nat), ("b", .nat), ("i", .int), ("u", .u 8), ("v", .u 32), ("w", .u 64), ("q", .bool), ("c", .chr), ("s", .str), ("l0", .list),
  ("xs", .arr), ("o", .opt), ("r", .record), ("p", .plain), ("h", .shape)]
/-- Functions of the host: of one number, and of two. -/
def host : Nat → List Val → Option Val
  | 0, [.nat n] => some (.nat (n * n + 1)) | 1, [.nat n] => some (.nat (n / 2))
  | 2, [.nat n, .nat m] => some (.bool (n < m)) | 3, [.nat n, .nat m] => some (.bool ((n + m) % 2 == 0)) | _, _ => none
def hostText : List String := ["&|n: Nat| &n * &n + 1", "&|n: Nat| n / 2", "&|n: Nat, m: Nat| n < m", "&|n: Nat, m: Nat| (n + m) % 2 == 0"]
def callbacks : String := "f: &dyn Fn(Nat) -> Nat, g: &dyn Fn(Nat, Nat) -> bool"

/-- A loop over a list, that gathers a `t`. -/
def loopFn (name : String) (t : T) : G String := do
  -- (each variable that an expression may need, of some value)
  let c : Ctx := { vars := ("l", .list) :: ("acc", t) :: params }
  let lets ← params.mapM fun (x, t) => return s!"let mut {x}: {t.rust} = {← fixed t};"
  let step := s!"acc = {← expr c 2 t true};"
  let skip ← if (← upto 2) == 0 then pure [s!"if {← expr c 2 .bool true} \{", "    l = l.tail();", "    continue;", "}"] else pure []
  let b := "if l.is_empty() {" :: s!"    return {← expr { vars := [("acc", t)] } 0 t true};" :: "}" :: (← lets.filterMapM fun s => pure (some s)) ++ "a = l.head().clone();" :: skip ++ [step, "l = l.tail();"]
  return "\n".intercalate (s!"fn {name}(mut l: rt::List<Nat>, mut acc: {t.rust}, {callbacks}) -> {t.rust} \{" :: inner ("loop {" :: inner b ++ ["}"]) ++ ["}"])
where fixed (t : T) : G String := match t with
  | .opt => pure "Some(Nat::from(2))" | .list => pure "l.clone()" | .arr => pure "rt::array(&l)"
  | t => expr { vars := [] } 0 t true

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
def chosen : List (T × List String) := [
  (.nat, ["let x: u16 = 3;", "let y: u16 = v as u16;", "let z: u16 = a.to_u16_wrapping();", "Nat::from((x.wrapping_mul(y) ^ z ^ 65535u16) as u64)"]),
  (.nat, ["let k: usize = 1;", "xs[k].clone()"]),
  (.nat, ["xs[0].clone()"]),
  (.str, ["s.to_string()"]),
  (.arr, ["rt::Array::from(xs.to_vec())"]),
  (.arr, ["rt::Array::from(rt::into_vec(xs))"]),
  (.nat, ["let n = 0;", "xs[n].clone()"]),
  (.nat, ["let m: rt::Map<Nat, String> = rt::Map::new();", "if m.is_empty() { a } else { b }"]),
  (.str, ["let m: rt::Map<Nat, String> = rt::node(Nat::from(1), a, s, rt::Map::new(), rt::Map::new());",
    "if m.is_empty() || !m.node().left.is_empty() { \"\".to_owned() } else { m.node().val.clone() + &m.node().key.to_string() + &m.node().size.to_string() }"]),
  (.nat, ["let l: rt::Map<Nat, bool> = rt::node(Nat::from(1), a, q, rt::Map::new(), rt::Map::new());",
    "let m: rt::Map<Nat, bool> = rt::node(Nat::from(2), b, true, l, rt::Map::new());", "if m.node().left.node().val { m.node().left.node().key.clone() } else { m.node().key.clone() }"]),
  (.str, ["let t: (Nat, String) = (a, s);", "t.0.to_string() + &t.1"]),
  (.list, ["let ls: rt::List<rt::List<Nat>> = rt::cons(l0.clone(), rt::cons(rt::reverse(l0), rt::List::new()));", "if q { ls.head().clone() } else { ls.nth(1).clone() }"]),
  (.arr, ["let ys: rt::Array<rt::Array<Nat>> = rt::push(xs.clone(), rt::push(rt::push(a, xs), rt::Array::new()));", "if q { ys[0].clone() } else { ys[1].clone() }"]),
  (.int, ["Int::lit(\"-123456789012345678901234567890\") + &i"]),
  (.nat, ["let m: Mark = Mark;", "a"]),
  (.nat, ["match &o {", "    None => a,", "    Some(x) => x.clone(),", "}"]),
  (.nat, ["match &o {", "    Some(_) => a,", "    None => b,", "}"]),
  (.nat, ["if let Some(x) = &o {", "    return x.clone();", "}", "a"]),
  -- a shared pointer is the value that it points to
  (.nat, ["let p: std::sync::Arc<Nat> = std::sync::Arc::new(a);", "let r: std::sync::Arc<Nat> = p.clone();", "if q { p.as_ref() + &b } else { r.as_ref().clone() }"]),
  (.nat, ["let x: Nat;", "if q {", "    x = a;", "} else {", "    x = b;", "}", "x"]),
  -- (and some that would show what is wrong with a model: `blind`)
  (.nat, ["let x: Nat = a;", "let y: Nat = {", "    let x: Nat = b.clone();", "    let z: Nat = &x + &x;", "    z", "};", "&x + &y"]),
  (.arr, ["rt::append(rt::push(a, rt::Array::new()), &rt::push(b, rt::Array::new()))"]),
  (.nat, ["let x: Nat = a;", "if let Some(x) = &o {", "    return x.clone();", "}", "x"]),
  (.nat, ["let x: Nat = a;", "let Some(x) = &o else {", "    return b;", "};", "x.clone()"]),
  (.nat, ["let n: usize = 2;", "if n < 3 { a } else { b }"]),
  (.nat, ["let u: u64 = a.to_u64_wrapping().wrapping_sub((&a + &a).to_u64_wrapping());", "if (u as i64) < (b.to_u64_wrapping() as i64) { a } else { b }"])]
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
  let head (i : Nat) (t : T) := s!"fn f{i}({", ".intercalate (params.map fun (x, t) => s!"mut {x}: {t.rust}")}, {callbacks}) -> {t.rust} \{"
  for i in List.range (n + chosen.length) do
    let make : G (List String × T × List (List (Val × String) × List Nat)) := do
      if let some (t, b) := chosen[i - n]? then if n ≤ i then
        return (["\n".intercalate (head i t :: inner b ++ ["}"])], t, ← (List.range 12).mapM fun _ => return (← params.mapM (value ·.2), [0, 2]))
      let t ← pick types; let s ← pick types
      let loops ← [t, s].zipIdx.mapM fun (t, k) => return (s!"l{i}_{k}", ← loopFn s!"l{i}_{k}" t, t)
      let b ← body { vars := params, loops := loops.map fun (n, _, t) => (n, t) } 3 t true
      return (loops.map (·.2.1) ++ ["\n".intercalate (head i t :: inner b ++ ["}"])], t, ← (List.range 5).mapM fun _ => return (← params.mapM (value ·.2), [← upto 2, 2 + (← upto 2)]))
    let ((texts, _, argss), g') := make.run g
    g := g'
    let mut fns := []
    for t in texts do
      match Read.readFn t with
      | .ok f => fns := fns ++ [f]
      | .error e => IO.eprintln s!"not read: {e}\n{t}"; return 1
      IO.println t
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
