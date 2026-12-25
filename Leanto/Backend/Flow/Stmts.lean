import Leanto.Backend.Check.Same
import Leanto.Backend.Branch
/-!
# Statements of the proved tree, written in a language

`sts`, for every language whose tree is an `S` (Check/Read.lean): what each does in its own way is a `How`. An expression can need
statements before it (`Write`); and what is written of a statement can use names that the proved tree doesn't have, which `taken` keeps
apart.
-/
namespace Leanto.Backend.Flow
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read Leanto.Backend.Tree

abbrev Cx := Backend.Tree.Cx String
/-- The variables of a function: in the proved tree, in the language, and their types. -/
abbrev Names := List (String × String × Ty)
/-- An expression of a type, before which statements may go or not: the names that are in use then, those statements, and it. -/
abbrev Write := Cx → Bool → Ty → JE → Option (List String × List S × X)
/-- Statements; whether they end a loop's body. -/
abbrev Go := Cx → Bool → List JS → Option (List S)

/-- How a language writes statements. -/
structure How where
  /-- what is done to the proved tree first -/
  before : Cx → List JS → Option (List JS) := fun _ _ => none
  /-- whether a `continue` can be left out inside of the last statement of a loop's body -/
  inner : Bool := true
  /-- a value of this type, where a variable or the caller gets it -/
  given : Ty → X → X := fun _ x => x
  /-- a new variable with its value, and what comes after it -/
  first : String → Ty → X → List S → Option (List S)
  /-- a variable that has no value yet: it, its name and type, and what comes after it -/
  decl : Go → Cx → Bool → String → String → Ty → List JS → Option (List S)
  set : String → X → List S
  /-- statements whose variables are their own, and others -/
  seq : Cx → List S → List S → Option (List S)
  /-- statements where these tests came out so -/
  within : Write → Go → Cx → Bool → List (Bool × JE) → List JS → Option (List S)
  /-- `if`, the second statements written: the names in use then, and it -/
  test : Write → Go → Cx → Bool → JE → List JS → List S → Option (List String × List S)
  /-- `switch`, and what comes after it -/
  switch : Write → Go → Cx → Bool → JE → List (String × List JS) → List JS → List JS → Option (List S)

/-- `N`: the names of all the variables of the function, which returns a `t` (the types there are those of its parameters: two that go by one
name in two places can be of two types); `c` has those that are declared. -/
def sts (ex : Nat → Write) (h : How) : Nat → Names → Ty → Go
  | 0, _, _, _, _, _ => none
  | n + 1, N, t, c, last, ss => match (h.before c ss).getD ss with
    | [] => some []
    | .const x u e :: b => if c.has x then none else do
      let (l, p, s) ← ex n c true u e
      let y ← N.lookup x
      let more ← sts ex h n N t { c.forget x with vars := (x, y.1, u) :: c.vars, taken := l } last b
      some (p ++ (← h.first y.1 u (h.given u s) more))
    | .decl x u :: b => if c.has x then none else do let y ← N.lookup x; h.decl (sts ex h n N t) c last x y.1 u b
    | .set x e :: b => do
      let y ← c.vars.lookup x
      let (l, p, s) ← ex n c true y.2 e
      let more ← sts ex h n N t { c.forget x with taken := l } last b
      some (p ++ (h.set y.1 (h.given y.2 s) ++ more))
    | .ret e :: _ => do let (_, p, s) ← ex n c true t e; some (p ++ [.ret (h.given t s)])
    | .cont :: _ => some (if last then [] else [.cont])
    | .block a :: b => do h.seq c (← sts ex h n N t c (h.inner && last && b.isEmpty) a) (← sts ex h n N t (c.past (.block a)) last b)
    | .ifS q a a' :: b => do
      -- (an `if` without an `else` is never the end of a loop's body, for a printer)
      let la := h.inner && last && b.isEmpty && !a'.isEmpty
      let a2 ← (if a'.isEmpty then some [] else h.within (ex n) (sts ex h n N t) c la [(false, q)] a' : Option (List S))
      let (l, s) ← h.test (ex n) (sts ex h n N t) c la q a a2
      let c := { c with taken := l }
      -- (what `a` sets is no other value after it, if `a` leaves)
      let more ← (if TypeScript.leaves a && a'.isEmpty then h.within (ex n) (sts ex h n N t) c last [(false, q)] b else sts ex h n N t (c.past (.ifS q a a')) last b : Option (List S))
      some (s ++ more)
    | .switch k cs d :: b => h.switch (ex n) (sts ex h n N t) c last k cs d b

/-- A function's body; `c` has the names and the types of all its variables. -/
def fn (ex : Nat → Write) (h : How) (fuel : Nat) (c : Cx) (name : String) (f : JFn) (ts : List Ty) (r : Ty) : Option Fun := do
  let ps ← f.params.mapM fun x => (c.vars.lookup x).map (·.1)
  let b ← sts ex h fuel c.vars r { c with vars := f.params.zip (ps.zip ts) } f.loop f.body
  some ⟨name, ps.map (·, ""), if f.loop then [.loop b] else b⟩

end Leanto.Backend.Flow
