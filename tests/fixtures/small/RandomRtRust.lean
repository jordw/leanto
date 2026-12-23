import Leanto.Backend.Rust.RustReal
/-!
# The model of rt.rs and num.rs, against rustc

Programs made at random call the functions that leanto reads from rt.rs and num.rs, each on what earlier calls returned, some of which
nothing else holds any more, so that `Arc::get_mut` gives now one answer and now the other. At the end the program that this writes
compares every value that it still has with what the model says of it, the old ones too: it fails if Rust gives anything else, or if a
call changed a list that something else holds.
-/
open Leanto.Backend.Rust Leanto.Backend.Rust.Rt
open Model (Val)

abbrev Rand := StateM StdGen
def upto (n : Nat) : Rand Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : Rand α := return xs[← upto xs.length]!

/-- The types of a program's variables. `str` is what a list holds too. -/
inductive Ty where | nat | int | u64 | i64 | small (w : Nat) | bool | chr | str | list | chars | arr | vec | map | node deriving BEq, Inhabited
def Ty.rust : Ty → String
  | .nat => "Nat" | .int => "Int" | .u64 => "u64" | .i64 => "i64" | .small 0 => "usize" | .small w => s!"u{w}" | .bool => "bool" | .chr => "char" | .str => "String" | .list => "rt::List<String>"
  | .chars => "rt::List<char>" | .arr => "rt::Array<String>" | .vec => "Vec<String>" | .map => "rt::Map<String, String>" | .node => "rt::Node<String, String>"
def quote (s : String) : String := "\"" ++ String.join (s.toList.map fun c =>
  if c == '"' || c == '\\' then s!"\\{c}" else if 32 ≤ c.toNat && c.toNat < 127 then toString c else s!"\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}") ++ "\""

/-- What `Arc::get_mut` and `Arc::try_unwrap` say. -/
def mod (k : Nat) : Mod := rtMod fun n _ => (n * 7 + k) % 3 != 0
def F := 100000
/-- What `Shown` of the Rust program writes of `v`. -/
partial def shown : Ty → V → Option String
  | .nat, v => match call F (mod 0) "Display for Nat::fmt" [v, .unit] with | some (.s cs) => some (String.ofList cs) | _ => none
  | .int, v => match call F (mod 0) "Display for Int::fmt" [v, .unit] with | some (.s cs) => some (String.ofList cs) | _ => none
  | .str, .any (.str s) => some s!"'{s}'"
  | .str, .s cs => some s!"'{String.ofList cs}'"
  | .chr, .c c => some s!"'{c}'"
  | .bool, .b b => some s!"{b}"
  | .list, v => items .str v
  | .chars, v => items .chr v
  | .arr, .o "Array" [(_, .vec xs)] | .vec, .vec xs => all .str xs
  | .map, .o "Map" [(_, .none)] => some "."
  | .map, .o "Map" [(_, .some n)] => shown .node n
  | .node, .o "Node" [(_, s), (_, k), (_, v), (_, l), (_, r)] => return s!"({← shown .nat s} {← shown .str k} {← shown .str v} {← shown .map l} {← shown .map r})"
  | _, .i _ n => some s!"{n}"
  | _, _ => none
where
  all (t : Ty) (xs : List V) : Option String := return s!"[{" ".intercalate (← xs.mapM (shown t))}]"
  items (t : Ty) (v : V) : Option String := do
    let it ← call F (mod 0) "List::iter" [v]
    all t (← drain F (mod 0) it)

/-- How a function takes a value: whole, or a reference. `text`: a `&str`. -/
inductive Way where | own (t : Ty) | ref (t : Ty) | text | nth deriving Inhabited
def Way.ty : Way → Ty | .own t | .ref t => t | .text => .str | .nth => .small 0
/-- One of the runtime's functions: what runs it in the model, what it takes and returns, and its call in Rust. -/
structure Call where
  run : Run
  takes : List Way
  gives : Ty
  code : List String → String
instance : Inhabited Call := ⟨⟨fun _ _ _ => none, [], .nat, fun _ => ""⟩⟩
def f1 (f : String) (xs : List String) : String := s!"{f}({", ".intercalate xs})"
def m1 (m : String) (xs : List String) : String := s!"({xs.headD ""}).{m}({", ".intercalate (xs.drop 1)})"
def of (f : String) (ts : List Way) (t : Ty) : Call := ⟨named f, ts, t, f1 s!"rt::{f}"⟩
def meth_ (m : String) (ts : List Way) (t : Ty) (after := "") : Call := ⟨meths m, ts, t, fun xs => m1 m xs ++ after⟩
def infix_ (o : String) (tr : String) (a b : Way) (t : Ty) : Call :=
  let ty : Way → String | .ref t => "&" ++ t.rust | w => w.ty.rust
  ⟨named s!"{tr}<{ty b}> for {ty a}::{tr.toLower}", [a, b], t, fun xs => s!"{xs.headD ""} {o} {(xs.drop 1).headD ""}"⟩
def compare_ (o : String) (a b : Ty) : Call := ⟨oper o, [.ref a, .ref b], .bool, fun xs => s!"*({xs.headD ""}) {o} *({(xs.drop 1).headD ""})"⟩
def signs : List (String × String) := [("+", "Add"), ("-", "Sub"), ("*", "Mul"), ("/", "Div"), ("%", "Rem")]
def lists : List Call := [
  of "cons" [.own .str, .own .list] .list, of "cons" [.own .chr, .own .chars] .chars, meth_ "tail" [.own .list] .list, of "reverse" [.own .list] .list, of "reverse_onto" [.own .list, .own .list] .list,
  of "reverse" [.own .chars] .chars, of "push" [.own .str, .own .arr] .arr, of "append" [.own .arr, .ref .arr] .arr]
def numbers : List Call :=
  [(Ty.nat, Ty.u64), (Ty.int, Ty.i64)].flatMap fun (n, k) =>
    (signs.flatMap fun (o, tr) => [Way.own n, .ref n].flatMap fun a => [infix_ o tr a (.own n) n, infix_ o tr a (.ref n) n, infix_ o tr a (.own k) n, infix_ o tr (.own k) a n]) ++
    ["==", "!=", "<", "<=", ">", ">="].flatMap fun o => [compare_ o n n, compare_ o n k, compare_ o k n]
def others : List Call := [
  meth_ "is_empty" [.ref .list] .bool, meth_ "head" [.ref .list] .str ".clone()", meth_ "nth" [.ref .list, .nth] .str ".clone()", meth_ "ends_at" [.ref .list, .nth] .bool,
  of "array" [.ref .list] .arr, of "list_of" [.ref .arr] .list, of "into_vec" [.own .arr] .vec, ⟨named "From<Vec> for Array::from", [.own .vec], .arr, f1 "rt::Array::from"⟩,
  ⟨named "From<Vec> for List::from", [.own .vec], .list, f1 "rt::List::from"⟩, ⟨named "List::new", [], .list, f1 "rt::List::new"⟩, ⟨named "Array::new", [], .arr, f1 "rt::Array::new"⟩,
  ⟨named "Map::new", [], .map, f1 "rt::Map::new"⟩, meth_ "size" [.ref .arr] .nat, meth_ "to_vec" [.ref .arr] .vec, of "set" [.ref .nat, .own .str, .own .arr] .arr,
  of "slice" [.ref .arr, .ref .nat, .ref .nat] .arr, of "str_lt" [.text, .text] .bool, of "chars" [.text] .chars, of "string" [.ref .chars] .str,
  of "node" [.own .nat, .own .str, .own .str, .own .map, .own .map] .map, meth_ "is_empty" [.ref .map] .bool, ⟨meths "node", [.ref .map], .nat, fun xs => m1 "node" xs ++ ".size.clone()"⟩,
  of "index" [.ref .nat] (.small 0), of "char_of_nat" [.ref .nat] .chr, ⟨named "From<u64> for Nat::from", [.own .u64], .nat, f1 "Nat::from"⟩, ⟨named "From<i64> for Int::from", [.own .i64], .int, f1 "Int::from"⟩,
  ⟨named "From<Nat> for Int::from", [.own .nat], .int, f1 "Int::from"⟩, meth_ "to_nat" [.ref .int] .nat, meth_ "nat_abs" [.ref .int] .nat, ⟨written "Nat", [.ref .nat], .str, m1 "to_string"⟩,
  ⟨written "Int", [.ref .int], .str, m1 "to_string"⟩, meth_ "to_u64_wrapping" [.ref .nat] .u64, meth_ "to_u32_wrapping" [.ref .nat] (.small 32), meth_ "to_u16_wrapping" [.ref .nat] (.small 16),
  meth_ "to_u8_wrapping" [.ref .nat] (.small 8), ⟨const "Nat::ZERO", [], .nat, fun _ => "Nat::ZERO"⟩, ⟨const "Int::ZERO", [], .int, fun _ => "Int::ZERO"⟩,
  ⟨named "Nat::lit", [.text], .nat, f1 "Nat::lit"⟩, ⟨named "Int::lit", [.text], .int, f1 "Int::lit"⟩]
/-- Those that make lists more often. -/
def toCall : List Call := others ++ numbers ++ (List.replicate 12 lists).flatten

structure Var where
  ty : Ty
  val : V
  /-- as Rust writes it -/
  code : String
  /-- it was given away -/
  gone : Bool := false
instance : Inhabited Var := ⟨⟨.nat, .unit, "", false⟩⟩
def nats : List Nat := [0, 1, 2, 3, 7, 97, 0xd7ff, 0xd800, 0x10ffff, 0x110000, 2 ^ 32 + 1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 10 ^ 40 + 7]
def texts : List String := ["", "a", "b", "é", "a😀b", "xyz", "0", "18446744073709551616", "-9223372036854775809", "-7", "\"\\\n"]
def anyStr (s : String) : V := .any (.str s)
/-- What a program starts with. -/
def first : Rand (List Var) := do
  let mut vars : List Var := []
  for _ in List.range 3 do
    let n ← pick nats; let i ← pick nats; let sg ← upto 2; let u ← pick nats; let j ← pick nats
    let z : Int := if sg == 0 then i else -i
    let w : Int := ((j : Int) + 2 ^ 63) % 2 ^ 64 - 2 ^ 63
    let s ← pick texts; let t ← pick texts
    let xs ← (List.range (← upto 5)).mapM fun _ => pick texts
    -- (what the runtime makes of the digits)
    let some a := call F (mod 0) "Nat::lit" [.s (toString n).toList] | continue
    let some b := call F (mod 0) "Int::lit" [.s (toString z).toList] | continue
    vars := [⟨.nat, a, s!"Nat::lit(\"{n}\")", false⟩, ⟨.int, b, s!"Int::lit(\"{z}\")", false⟩, ⟨.u64, .i "u64" (u % 2 ^ 64 : Nat), s!"{u % 2 ^ 64}", false⟩, ⟨.i64, .i "i64" w, s!"{w}", false⟩,
      ⟨.chr, .c 'x', "'x'", false⟩, ⟨.chr, .c '😀', "'😀'", false⟩, ⟨.str, anyStr s, s!"{quote s}.to_owned()", false⟩, ⟨.str, anyStr t, s!"{quote t}.to_owned()", false⟩,
      ⟨.vec, .vec (xs.map anyStr), s!"vec![{", ".intercalate (xs.map fun s => quote s ++ ".to_owned()")}]", false⟩] ++ vars
  let some l := call F (mod 0) "List::new" [] | return vars
  let some m := call F (mod 0) "Map::new" [] | return vars
  let some a := call F (mod 0) "Array::new" [] | return vars
  return vars ++ [⟨.list, l, "rt::List::new()", false⟩, ⟨.chars, l, "rt::List::new()", false⟩, ⟨.map, m, "rt::Map::new()", false⟩, ⟨.arr, a, "rt::Array::new()", false⟩]

/-- A string is an element to a list, and its characters to a function of strings. -/
def text : V → V | .any (.str s) => .s s.toList | v => v
def elem : V → V | .s cs => anyStr (String.ofList cs) | v => v
def program (n : Nat) : Rand (Array Var × List Nat) := do
  let mut vars := (← first).toArray
  let mut called : List Nat := []
  for _ in List.range n do
    let k ← upto toCall.length
    let c := toCall[k]!
    let mut args : List V := []
    let mut code : List String := []
    let mut gone : List Nat := []
    let mut ok := true
    for w in c.takes do
      if let .nth := w then
        let j ← upto 5
        args := args ++ [.i "usize" j]; code := code ++ [toString j]
      else
        let is := (List.range vars.size).filter fun i => vars[i]!.ty == w.ty && !vars[i]!.gone && !gone.contains i
        let late := is.drop (is.length - 3)
        if is.isEmpty then ok := false
        let i ← pick (if (← upto 2) == 0 then late else is)
        let v := vars[i]!.val
        -- (one that is given away: not the last of its type, nor one that this call has a reference to)
        let give := (w matches .own _) && is.length > 2 && (← upto 2) == 0 && !code.any (·.endsWith s!"v{i}") && !code.any (·.startsWith s!"v{i}.")
        if give then gone := i :: gone
        args := args ++ [if w matches .text then text v else v]
        code := code ++ [match w with | .own _ => if give then s!"v{i}" else s!"v{i}.clone()" | _ => s!"&v{i}"]
    if ok then
      if let some r := c.run F (mod (← upto 3)) args then
        -- (a node, of its map: its size)
        let r := match r with | .o "Node" ((_, s) :: _) => s | r => r
        for i in gone do vars := vars.modify i fun v => { v with gone := true }
        vars := vars.push ⟨c.gives, elem r, c.code code, false⟩; called := k :: called
  return (vars, called)

def start := r#"#![allow(warnings)]
mod num;
mod rt;
use rt::{Int, Nat};
trait Shown { fn shown(&self) -> String; }
fn all<'a, T: Shown + 'a>(xs: impl Iterator<Item = &'a T>) -> String { format!("[{}]", xs.map(|x| x.shown()).collect::<Vec<_>>().join(" ")) }
macro_rules! plainly { ($($t:ty)*) => { $(impl Shown for $t { fn shown(&self) -> String { self.to_string() } })* } }
plainly!(Nat Int u8 u16 u32 u64 usize i64 bool);
impl Shown for char { fn shown(&self) -> String { format!("'{self}'") } }
impl Shown for String { fn shown(&self) -> String { format!("'{self}'") } }
impl<T: Shown> Shown for rt::List<T> { fn shown(&self) -> String { all(self.iter()) } }
impl Shown for rt::Array<String> { fn shown(&self) -> String { all(self.iter()) } }
impl Shown for Vec<String> { fn shown(&self) -> String { all(self.iter()) } }
impl Shown for rt::Map<String, String> {
    fn shown(&self) -> String {
        if self.is_empty() { return ".".to_owned(); }
        let n = self.node();
        format!("({} {} {} {} {})", n.size.shown(), n.key.shown(), n.val.shown(), n.left.shown(), n.right.shown())
    }
}
fn is<T: Shown>(wrong: &mut u32, program: u32, i: u32, v: &T, want: &str) {
    let got = v.shown();
    if got != want {
        *wrong += 1;
        if *wrong < 20 { eprintln!("program {program}, v{i}: {got}, not {want}"); }
    }
}
"#
def main (as : List String) : IO UInt32 := do
  let programs := (as[0]?.bind String.toNat?).getD 60
  let steps := (as[1]?.bind String.toNat?).getD 100
  let mut g := mkStdGen 1
  let mut out := start
  let mut all : List Nat := []
  for p in List.range programs do
    let ((vars, called), g') := (program steps).run g
    g := g'
    all := called ++ all
    out := out ++ s!"fn p{p}(wrong: &mut u32) \{\n"
    for (v, i) in vars.toList.zipIdx do out := out ++ s!"    let v{i}: {v.ty.rust} = {v.code};\n"
    for (v, i) in vars.toList.zipIdx do
      unless v.gone do
        let some s := shown v.ty v.val | IO.eprintln s!"program {p}: v{i} isn't of its type, {v.code}"; return 1
        out := out ++ s!"    is(wrong, {p}, {i}, &v{i}, {quote s});\n"
    out := out ++ "}\n"
  -- (each function, wherever it is in the list)
  for (c, k) in (others ++ numbers ++ lists).zipIdx do
    if as.isEmpty && !all.any (fun j => (if j < others.length + numbers.length then j else others.length + numbers.length + (j - others.length - numbers.length) % lists.length) == k) then
      IO.eprintln s!"never called: {c.code (c.takes.map fun _ => "_")}"; return 1
  let calls := String.join ((List.range programs).map fun p => s!"    p{p}(&mut wrong);\n")
  IO.println (out ++ s!"fn main() \{\n    let mut wrong = 0;\n{calls}    if wrong > 0 \{\n        eprintln!(\"\{wrong} wrong\");\n        std::process::exit(1);\n    }\n    println!(\"rt.rs and num.rs give what the model says of their text: {all.length} calls of {others.length + numbers.length + lists.length} functions\");\n}")
  return 0
