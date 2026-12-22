import Leanto.Backend.TypeScript.Runtime
/-!
# The model of TypeScript, against TypeScript

Functions made at random, that call rt.ts, with what the model says that a call of each gives. `lean --run ModelTS.lean <n>`
writes them as a module that fails, when it is run beside rt.ts, if one gives anything else.
-/
open Leanto.Backend.TypeScript

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!

inductive T where | big | num | bool deriving BEq, Inhabited
def bigs : List Nat := [0, 1, 2, 3, 7, 10, 2 ^ 53, 2 ^ 64 - 1, 2 ^ 70]
def nums : List Nat := [0, 1, 2, 3, 7, 10, 2 ^ 31, 2 ^ 53 - 1]
def value : T → G Val
  | .big => return .big (← pick (bigs.map Int.ofNat ++ bigs.map (- Int.ofNat ·)))
  | .num => return .num (← pick (nums.map Int.ofNat ++ nums.map (- Int.ofNat ·)))
  | .bool => return .bool ((← upto 2) == 0)

partial def expr (vars : List (String × T)) (d : Nat) (t : T) : G X := do
  let e := expr vars (d - 1)
  let here := (vars.filter (·.2 == t)).map (X.id ·.1)
  -- a name that may be of another type, or of nothing here
  if (← upto 200) == 0 then return .id s!"x{← upto 10}"
  if d == 0 || (← upto 6) == 0 then
    if (← upto 3) != 0 && !here.isEmpty then return ← pick here
    match t with
    | .big => return .big (← pick bigs)
    | .num => return .num (← pick nums) false
    | .bool => return .bool ((← upto 2) == 0)
  if (← upto 6) == 0 then return .cond (← e .bool) (← e t) (← e t)
  match t with
  | .big => match ← upto 9 with
    | 0 => return .neg (← e t)
    | 1 => return .bin (← pick ["/", "%"]) (← e t) (← e t)
    | 2 | 3 | 4 => return .call (.mem (.id "rt") (← pick ["natSub", "natDiv", "natMod", "intDiv", "intMod"])) [← e t, ← e t]
    | 5 => return .call (.mem (.id "rt") "intToNat") [← e t]
    | _ => return .bin (← pick ["+", "-", "*"]) (← e t) (← e t)
  | .num => return .bin (← pick ["+", "-", "*"]) (← e t) (← e t)
  | .bool => match ← upto 5 with
    | 0 => return .not (← e t)
    | 1 | 2 => return .bin (← pick ["&&", "||", "===", "!=="]) (← e t) (← e t)
    | _ => do let s ← pick [T.big, .num]; return .bin (← pick ["<", "<=", ">", ">=", "===", "!=="]) (← e s) (← e s)

/-- Statements that may return a `t`. Names are declared again, and constants assigned. -/
partial def stmts (vars : List (String × T)) (d : Nat) (t : T) : G (List S) := do
  let more vars := stmts vars (d - 1) t
  if d == 0 then
    if (← upto 3) == 0 then return []
    return [.ret (← expr vars 3 t)]
  match ← upto 6 with
  | 0 | 1 => do let s ← pick [T.big, .num, .bool]; let x := s!"x{← upto 10}"; return .const x (← expr vars 3 s) :: (← more ((x, s) :: vars.filter (·.1 != x)))
  | 2 => do
    let vs := if (← upto 10) == 0 then vars else vars.filter (!·.1.startsWith "x")
    let (x, s) ← pick vs
    return .set x (← expr vars 3 s) :: (← more vars)
  | _ =>
    let other ← if (← upto 2) == 0 then pure none else some <$> more vars
    return .ifS (← expr vars 3 .bool) (← more vars) other :: (← more vars)

def params : List (String × T) := [("a", .big), ("b", .big), ("c", .num), ("d", .bool)]
def js : Val → String
  | .big i => s!"{i}n" | .num i => s!"{i}" | .bool b => s!"{b}" | .null => "null" | .undef => "undefined"

/-- `made`: a function of its text. One that TypeScript refuses throws when it is called, as one that fails does. -/
def start := r#"import * as rt from "./rt.ts";
let wrong = 0;
const made = (text) => { try { return new Function("rt", `"use strict"; return ${text}`)(rt); } catch (e) { return () => { throw e; }; } };
const is = (f, args, w) => {
  let v; try { v = f(...args); } catch (e) { v = e; }
  if (v !== w) { wrong++; console.error(`${f}\nof ${args}: ${v}, and the model gives ${w}`); }
};"#

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 1000
  let mut g := mkStdGen 1
  let mut known := 0
  IO.println start
  for i in List.range n do
    let make : G (Func × List (List Val)) := do
      let t ← pick [T.big, .num, .bool]
      let b ← stmts params 4 t
      return (⟨s!"f{i}", params.map (·.1), S.clearL b⟩, ← (List.range 4).mapM fun _ => params.mapM (value ·.2))
    let ((f, argss), g') := make.run g
    g := g'
    let text := s!"function {f.name}({", ".intercalate f.params}) \{\n{"\n".intercalate (f.body.flatMap S.lines)}\n}"
    IO.println s!"const {f.name} = made({(Lean.Json.str text).compress});"
    for vs in argss do
      if let some w := call 200 ⟨[f], rt⟩ f.name vs then
        known := known + 1
        IO.println s!"is({f.name}, [{", ".intercalate (vs.map js)}], {js w});"
  -- a model that says nothing is not one that agrees
  if known < n then IO.eprintln s!"the model gives only {known} of {4 * n}"; return 1
  IO.println s!"if (wrong) process.exit(1);\nconsole.log(\"the model gives what TypeScript gives: {known} calls of {n} functions\");"
  return 0
