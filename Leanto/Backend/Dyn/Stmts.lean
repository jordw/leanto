import Leanto.Backend.Dyn.Tree
import Leanto.Backend.File
import Leanto.Backend.Flow.BodyWrite
import Leanto.Backend.Flow.Cases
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

/-- Code of these languages. `declares`: whether a variable that has no value yet is written; `typed`: see `How`. A block whose variables
have the names of later ones is one in the text. -/
@[reducible] def code (declares : Bool) (typed : Option (Ty → String)) : Flow.Body.Code where
  B := List S
  X := X
  empty := []
  letE t y x b := (match typed with | none => .set y x | some f => .decl y (f t) (some x)) :: b
  letN t y b := if declares then .decl y (match typed with | none => "" | some f => f t) none :: b else b
  assign y x b := .set y x :: b
  ret x := [.ret x]
  cont := [.cont]
  seq a b := match typed with
    | none => a ++ b | some _ => if (newIn a).any (newIn b).contains then .block a :: b else a ++ b
  tail := false
  value _ := []
  letB _ a b := a ++ b
@[reducible] def How.code (h : How) : Flow.Body.Code := Tree.code h.declares h.typed

/-- `if q yes else no`, and then `more`. -/
def branchOf (how : How) (r : Rec) (c : Cx) (q : JE) (yes no : Cx → Option (List S)) (more : List S) : Option (List S) := do
  let x ← r c boolTy q; let a ← yes (c.learn true q); let b ← no (c.learn false q); some (how.ifs x a b ++ more)
/-- `if q yes`, which leaves, and otherwise `no`. -/
def guardOf (how : How) (r : Rec) (c : Cx) (q : JE) (yes no : Cx → Option (List S)) : Option (List S) := do
  let x ← r c boolTy q; let a ← yes (c.learn true q); let b ← no (c.learn false q); some (how.ifs x a [] ++ b)
def casesOf (how : How) (r : Rec) (c : Cx) (_ : Body.Tail) (k : JE) (cs : List (String × (Cx → Option (List S)))) (no : Cx → Option (List S)) (more : List S) : Option (List S) := do
  let d ← no ((cs.map fun p => (false, JE.eqs k p.1)).foldl (fun c (v, q) => c.learn v q) c)
  let arms ← cs.mapM fun p => do some ([p.1], ← p.2 (c.learn true (.eqs k p.1)))
  let sw ← how.switch r c k (Flow.merge oneSs (arms.filter fun a => !oneSs a.2 d)) d
  some (sw ++ more)
def How.splits (how : How) : Body.Splits String how.code := .told (branchOf how) (guardOf how) (casesOf how)

/-- The body of a function that gives a `T`, or some statements of it. -/
def write (w : Wr) (h : How) (T : Ty) (n : Nat) : Body.GoOf String h.code :=
  -- (a test isn't given to a variable, or to the caller)
  Body.sts T (fun n c t e => (ex w n c t e).map (h.given t)) (Body.parting h.before (Body.branches (fun _ => h.splits) (ex w) Body.nothing)) n
/-- A function of type `ts → r`. -/
def fn (w : Wr) (h : How) (fuel : Nat) (c : Cx) (name : String) (f : JFn) (ts : List Ty) (r : Ty) : Option Fun :=
  (Body.fnBody (write w h r fuel) c f ts).map fun (ps, b) => ⟨name, ps.map (·, ""), if f.loop then [.loop b] else b⟩
/-- The name in `N` of a variable, or, if that is in use, one that isn't; none is in `no`. -/
def naming (no : Table Unit) (N : List (String × String × Ty)) (l : List String) (x : String) : String :=
  let other (_ : Unit) := freeFrom (l ++ no.list.map (·.1)) x (l.length + no.list.length + 1) 1
  match Names.look x N with
  | some (y, _) => if Names.has l y || no.has y then other () else y
  | none => other ()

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
