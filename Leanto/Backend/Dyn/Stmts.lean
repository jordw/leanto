import Leanto.Backend.Dyn.Tree
import Leanto.Backend.Flow.Stmts
/-!
# Statements

What the printers write for the statements of the proved tree; a variable's type is in its text alone.
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read Leanto.Backend.Tree Leanto.Backend.Dyn

/-- What a case is for, and what it does. -/
abbrev Arm := List String × List S
/-- Cases that do the same are written together. -/
def merge (as : List Arm) : List Arm := as.foldl (init := []) fun gs (ns, b) =>
  if gs.any (fun g => oneSs g.2 b) then gs.map fun g => if oneSs g.2 b then (g.1 ++ ns, g.2) else g else gs ++ [(ns, b)]
/-- The cases that a `switch` on `k` is written with (one that does what the default does is the default), and the default. -/
abbrev Switch := Rec → Cx → JE → List Arm → List S → Option (List S)
/-- How a language writes statements: `before` is what is done to the proved tree first. -/
structure How where
  before : Cx → List JS → Option (List JS)
  switch : Switch
  /-- whether a variable that has no value yet is written -/
  declares : Bool := true
  /-- `if x`, then these, else those -/
  ifs : X → List S → List S → List S := fun x a b => [.ifS x a b]
  /-- a value of this type, where a variable or the caller gets it -/
  given : Ty → X → X := fun _ x => x
  /-- a type's name, where the tree is made to be written as text: what a variable is declared as is in it then, and where a block
  is that has to be one. The proofs are about the tree without. -/
  typed : Option (Ty → String) := none
/-- The variables that statements declare. -/
partial def newIn (ss : List S) : List String := ss.flatMap fun
  | .decl x _ _ => [x] | .block b | .loop b => newIn b | .ifS _ a b => newIn a ++ newIn b
  | .switch _ cs d => cs.flatMap (newIn ·.2.2) ++ newIn (d.getD []) | _ => []
/-- A new variable, with its first value. -/
def How.first (h : How) (y : String) (t : Ty) (x : X) : S := match h.typed with | none => .set y x | some f => .decl y (f t) (some x)
def How.type (h : How) (t : Ty) : String := match h.typed with | none => "" | some f => f t
/-- `a`, whose variables are its own, and then `b`. -/
def How.seq (h : How) (a b : List S) : List S := match h.typed with
  | none => a ++ b | some _ => if (newIn a).any (newIn b).contains then .block a :: b else a ++ b

section
variable (r : Rec) (c : Cx)
/-- Whether `k` is one of `ns`. -/
def among (w : Wr) (k : JE) (ns : List String) : Option X := match ns, k with
  | [n], k => r c boolTy (.eqs k n)
  | ns, .mem e "tag" => do
    let (t, x) ← on r c e; let d ← c.data t
    if d.shape == .union && ns.all (fun n => (d.ctors.lookup n).isSome) then some (.isA x (ns.map (c.ctor d)) none) else none
  | ns, k => do let (t, x) ← on r c k; some (.call (.id "in") (x :: (← ns.mapM (exStr w c t))))
/-- `if … elif … else`. -/
def chain (w : Wr) (k : JE) : List Arm → List S → Option (List S)
  | [], d => some d
  | (ns, b) :: as, d => do some [.ifS (← among r c w k ns) b (← chain w k as d)]
end

/-- What `r` writes, for the statements of Flow/Stmts.lean: nothing goes before an expression. -/
def write (r : Rec) : Flow.Write := fun c _ t e => (r c t e).map fun x => (c.taken, [], x)
def reads (ex : Flow.Write) : Rec := fun c t e => (ex c false t e).map (·.2.2)
theorem reads_write (r : Rec) : reads (write r) = r := by funext c t e; simp [reads, write, Function.comp_def]
/-- Blocks have no variables of their own, and a case is written where it is chosen. -/
def How.flow (h : How) : Flow.How where
  before := h.before
  given := h.given
  first y t x more := some (h.first y t x :: more)
  decl go c last x y t b := do
    some ((if h.declares then [.decl y (h.type t) none] else []) ++ (← go { c.forget x with vars := (x, y, t) :: c.vars, unset := x :: c.unset } last b))
  set y x := [.set y x]
  seq _ a b := some (h.seq a b)
  within _ go c last qs b := go (qs.foldl (fun c (v, q) => c.learn v q) c) last b
  test ex go c la q a a' := do some (c.taken, h.ifs (← reads ex c boolTy q) (← go (c.learn true q) la a) a')
  switch ex go c last k cs d b := do
    let la := last && b.isEmpty
    let dl ← go ((cs.map fun p => (false, JE.eqs k p.1)).foldl (fun c (v, q) => c.learn v q) c) la d
    let arms ← cs.mapM fun (m, b) => do some ([m], ← go (c.learn true (.eqs k m)) la b)
    if !decide (cs.map (·.1)).Nodup then none else
    some ((← h.switch (reads ex) c k (merge (arms.filter fun a => !oneSs a.2 dl)) dl) ++ (← go (c.past (.switch k cs d)) last b))

/-- A function's body; `c` has the names and the types of all its variables. -/
abbrev fn (w : Wr) (h : How) : Nat → Cx → String → JFn → List Ty → Ty → Option Fun := Flow.fn (fun n => write (ex w n)) h.flow

/-- The variables of a function that its text declares, in order, and their types. (No part of the proofs.) -/
partial def scan (h : How) (D : List (String × Data)) (c : Cx) (ss : List JS) : List (String × Ty) :=
  let add (x : String) (t : Ty) (c : Cx) : Cx := { c.forget x with vars := (x, x, t) :: c.vars }
  match (h.before c ss).getD ss with
  | [] | .ret _ :: _ | .cont :: _ => []
  | .const x t _ :: b | .decl x t :: b => (x, t) :: scan h D (add x t c) b
  | .set x _ :: b => scan h D (c.forget x) b
  | .block a :: b => scan h D c a ++ scan h D (c.past (.block a)) b
  | .ifS q a a' :: b => scan h D (c.learn true q) a ++ scan h D (c.learn false q) a' ++
    scan h D (if TypeScript.leaves a && a'.isEmpty then c.learn false q else c.past (.ifS q a a')) b
  | .switch k cs d :: b => scan h D (cs.foldl (fun c (m, _) => c.learn false (.eqs k m)) c) d ++
    cs.flatMap (fun (m, b) => scan h D (c.learn true (.eqs k m)) b) ++ scan h D (c.past (.switch k cs d)) b

mutual
/-- A statement without what its text says of types: a variable that is declared with a value just gets it. -/
def bare1 : S → S
  | .decl x _ (some e) => .set x e
  | .decl x _ none => .decl x "" none
  | .block b => .block (bareS b)
  | .loop b => .loop (bareS b)
  | .ifS q a b => .ifS q (bareS a) (bareS b)
  | .switch e cs none => .switch e (bareC cs) none
  | .switch e cs (some d) => .switch e (bareC cs) (some (bareS d))
  | s => s
def bareS : List S → List S | [] => [] | s :: ss => bare1 s :: bareS ss
def bareC : List (List X × Option String × List S) → List (List X × Option String × List S)
  | [] => [] | (ls, y, b) :: cs => (ls, y, bareS b) :: bareC cs
end

end Leanto.Backend.Dyn.Tree
