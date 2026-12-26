import Leanto.Backend.Flow.Body
import Leanto.Backend.Branch
/-!
# Statements, in any language

What is written for the statements of the proved tree. A language says how its code is put together (`Code`) and how it writes a test
(`Splits`).
-/
namespace Leanto.Backend.Body
open Flow.Body (Code)
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend.Tree
open Leanto.Backend.TypeScript (leaves)
set_option linter.unusedVariables false

/-- What comes after some statements: something else, the next round of the loop, the function's end (the last value is
the result), or the end of what gives a variable its value. -/
inductive Tail where | more | round | result | gives (x : String) (t : Ty) deriving DecidableEq
def Tail.gave (x : String) : Tail → Option Ty | .gives z t => if z = x then some t else none | _ => none
def Tail.no (t : Tail) (b : Bool) : Tail := if b then .more else t
/-- Where the round of a loop ends, but a `continue` is written all the same. -/
def Tail.wait (t : Tail) (b : Bool) : Tail := if b = true ∧ t = .round then .more else t
/-- What comes after the last statement inside of one, which `rest` comes after. -/
def _root_.Leanto.Backend.Flow.Body.Code.within (C : Code) (last : Tail) (rest : List JS) : Tail := (last.no !rest.isEmpty).wait !C.inner

abbrev Cx (β : Type) := Tree.Cx β
abbrev RecOf (β : Type) (C : Code) := Cx β → Ty → JE → Option C.X
abbrev RestOf (β : Type) (C : Code) := Cx β → Option C.B
abbrev GoOf (β : Type) (C : Code) := Cx β → Tail → List JS → RestOf β C → Option C.B
variable {β : Type} {C : Code}
def done : RestOf β C := fun _ => some C.empty
/-- `c` where more names are in use. -/
@[reducible] def uses (ns : List String) (c : Cx β) : Cx β := { c with taken := ns ++ c.taken }
section
variable (T : Ty) (r : RecOf β C) (go : GoOf β C)
def stLater (c : Cx β) (last : Tail) (x : String) (t : Ty) (rest : List JS) (k : RestOf β C) : Option C.B :=
  let (c, y) := c.declare x t
  do some (C.letN t y (← go { c with unset := x :: c.unset } last rest k))
def stConst (c : Cx β) (last : Tail) (x : String) (t : Ty) (e : JE) (rest : List JS) (k : RestOf β C) : Option C.B := do
  let s ← r c t e
  let (c, y) := (uses (C.names s) c).declare x t
  some (C.letE t y s (← go c last rest k))
def stSet (c : Cx β) (last : Tail) (x : String) (e : JE) (rest : List JS) (k : RestOf β C) : Option C.B :=
  match if rest.isEmpty then last.gave x else none, c.vars.lookup x with
  | some t, none => if C.tail then do some (C.value (← r c t e)) else none
  | none, some (y, t) => do
    let s ← r c t e
    some (C.assign y s (← go ((uses (C.names s) c).forget x) last rest k))
  | _, _ => none
end
/-- `let x = …;`, of a statement that gives `x` its value. -/
def stGives (go : GoOf β C) (c : Cx β) (last : Tail) (x : String) (t : Ty) (s : JS) (rest : List JS) (k : RestOf β C) : Option C.B :=
  let (c', y) := c.declare x t
  do
    let b ← go { c' with vars := c.vars, unset := x :: c'.unset } (.gives x t) [s] done
    some (C.letB y b (← go ((c.past s).declare x t).1 last rest k))
/-- The statement `s`, after which `x` has its value if it can be told; `x` isn't declared in the language yet. What a block declares
before that stays for the rest. `top`: no such block is around `s`. -/
def binding (r : RecOf β C) (go : GoOf β C) : Nat → Bool → Cx β → Tail → String → Ty → JS → List JS → RestOf β C → Option C.B
  | 0, _, _, _, _, _, _, _, _ => none
  | n + 1, top, c, last, x, t, s, rest, k =>
    if (last.gave x).isSome || (c.vars.lookup x).isSome then none else
    let other (_ : Unit) := if top then stLater go c last x t (s :: rest) k else none
    match s with
    | .block b => match b.getLast? with
      | some s' => if giving x b then go c .more b.dropLast fun c => binding r go n false c last x t s' rest k else other ()
      | none => other ()
    | .set y e => if x = y then stConst r go c last x t e rest k else other ()
    | s => if giving1 x s then stGives go c last x t s rest k else other ()
/-- `let x;`, in one with what gives it its value where the language can. -/
def stDecl (r : RecOf β C) (go : GoOf β C) (n : Nat) (c : Cx β) (last : Tail) (x : String) (t : Ty) (rest : List JS) (k : RestOf β C) : Option C.B :=
  match rest with
  | s :: rest => if C.tail then binding r go n true { c.forget x with unset := x :: (c.forget x).unset } last x t s rest k else stLater go c last x t (s :: rest) k
  | [] => stLater go c last x t [] k

/-- `more`: how the other statements are written. -/
def sts (T : Ty) (ex : Nat → RecOf β C) (more : Nat → GoOf β C → GoOf β C) : Nat → GoOf β C
  | 0, _, _, _, _ => none
  | n + 1, c, last, ss, k => match ss with
    | [] => k c
    | .const x t e :: rest => if c.has x then none else stConst (ex n) (sts T ex more n) c last x t e rest k
    | .decl x t :: rest => if c.has x then none else stDecl (ex n) (sts T ex more n) n c last x t rest k
    | .set x e :: rest => stSet (ex n) (sts T ex more n) c last x e rest k
    | .ret e :: _ => do
      let s ← ex n c T e
      some (if C.tail ∧ last = .result then C.value s else C.ret s)
    | .cont :: _ => some (if last = .round then C.empty else C.cont)
    | .block b :: rest => do
      some (C.seq (← sts T ex more n c (C.within last rest) b done) (← sts T ex more n (c.past (.block b)) last rest k))
    | ss => more n (sts T ex more n) c last ss k

/-! ## `if` and `switch` -/

/-- How a language writes a test and what is done where it came out so, each with more known than before. -/
structure Splits (β : Type) (C : Code) where
  /-- `if q yes else no`, and then the rest, which is told what names the test needed -/
  branch : RecOf β C → Cx β → JE → RestOf β C → RestOf β C → (List String → Option C.B) → Option C.B
  /-- `if q yes`, which leaves, and otherwise `no` -/
  guard : RecOf β C → Cx β → JE → RestOf β C → RestOf β C → Option C.B
  /-- `switch` on a string, one body for each and one for the others, and then the rest; the ends of the bodies are followed by what `Tail` says.
  The first: whether nothing is after it (`last`); whether the body for this string leaves (`lv`), and the one for the others (`ld`) -/
  cases : Bool → (String → Bool) → Bool → RecOf β C → Cx β → Tail → JE → List (String × RestOf β C) → RestOf β C → (List String → Option C.B) → Option C.B

def stIf (w : Splits β C) (r : RecOf β C) (go : GoOf β C) (c : Cx β) (last : Tail) (q : JE) (a b rest : List JS) (k : RestOf β C) : Option C.B :=
  let la := C.within last rest
  if leaves a && b.isEmpty then w.guard r c q (fun c => go c .more a done) (fun c => go c last rest k)
  else
    -- (a language of statements writes the `continue` that ends an `if` without an `else`)
    w.branch r c q (fun c => go c (la.wait (!C.tail && b.isEmpty)) a done) (fun c => go c la b done) fun ns => go (uses ns (c.past (.ifS q a b))) last rest k

def stSwitch (w : Splits β C) (r : RecOf β C) (go : GoOf β C) (c : Cx β) (last : Tail) (key : JE) (cs : List (String × List JS)) (d rest : List JS) (k : RestOf β C) : Option C.B :=
  let la := C.within last rest
  if (cs.map (·.1)).Nodup then
    -- (whether they leave matters where the text would go on)
    let leave (b : List JS) := !C.inner && !C.tail && leaves b
    let lv (n : String) := leave ((cs.lookup n).getD d)
    w.cases (!C.tail && rest.isEmpty) lv (leave d) r c la key (cs.map fun p => (p.1, fun c => go c (la.no (lv p.1)) p.2 done)) (fun c => go c (la.no (leave d)) d done)
      fun ns => go (uses ns (c.past (.switch key cs d))) last rest k
  else none

/-- Of a language whose tests need no names, which gets the rest as it is written. -/
@[reducible] def Splits.told (branch : RecOf β C → Cx β → JE → RestOf β C → RestOf β C → C.B → Option C.B) (guard : RecOf β C → Cx β → JE → RestOf β C → RestOf β C → Option C.B)
    (cases : RecOf β C → Cx β → Tail → JE → List (String × RestOf β C) → RestOf β C → C.B → Option C.B) : Splits β C where
  branch r c q yes no rest := do branch r c q yes no (← rest [])
  guard := guard
  cases _ _ _ r c la key cs no rest := do cases r c la key cs no (← rest [])

/-- `if` and `switch`, and the statements that `more` writes. -/
def branches (w : Nat → Splits β C) (ex : Nat → RecOf β C) (more : Nat → GoOf β C → GoOf β C) (n : Nat) (go : GoOf β C) : GoOf β C
  | c, last, .ifS q a b :: rest, k => stIf (w n) (ex n) go c last q a b rest k
  | c, last, .switch key cs d :: rest, k => stSwitch (w n) (ex n) go c last key cs d rest k
  | c, last, ss, k => more n go c last ss k
/-- Where a language writes no other statements. -/
def nothing (_ : Nat) (_ : GoOf β C) : GoOf β C := fun _ _ _ _ => none

/-- `more`, after `before` has been done to the proved tree, where it has something to do. -/
def parting (before : Cx β → List JS → Option (List JS)) (more : Nat → GoOf β C → GoOf β C) (n : Nat) (go : GoOf β C) : GoOf β C := fun c last ss k =>
  match before c ss with | some ss => go c last ss k | none => more n go c last ss k

/-! ## Functions -/

/-- The names of the parameters, and what is known where the body begins. -/
def params (c : Cx β) : List (String × Ty) → Cx β × List String
  | [] => (c, [])
  | (x, t) :: ps => let (c, y) := c.declare x t; let (c, ys) := params c ps; (c, y :: ys)
/-- The parameters and the body of a function; the body of a loop is that of each round. -/
def fnBody (write : GoOf β C) (c : Cx β) (f : JFn) (ts : List Ty) : Option (List String × C.B) :=
  let (c, ps) := params c (f.params.zip ts)
  do some (ps, ← write c (if f.loop then .round else .result) f.body done)
end Leanto.Backend.Body
