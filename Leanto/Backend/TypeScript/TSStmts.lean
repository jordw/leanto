import Leanto.Backend.TypeScript.OpProof
import Leanto.Backend.File
import Leanto.Backend.Flow.BodyWrite
/-!
# Statements

What TypeScript does in its own way where the shared `sts` (Flow/BodyWrite.lean) writes the statements of the proved tree. Its variables
have the names that they have there. What a test has found is known after it, since TypeScript knows it too, and refuses to test it again.
-/
namespace Leanto.Backend.TypeScript
open Leanto.Core Leanto.Verification
open Leanto.Backend.Tree (key freeFrom)
open ToJS (boolTy)
attribute [local instance high] Names.dec

/-- What is known where a statement is. Of the text at a path, `(n, true)` says that it is `n`, and `(n, false)` that it isn't. -/
abbrev Ctx := Tree.Cx Bool
abbrev Rec := Ctx → Ty → JE → Option (X × X)
abbrev To := Ctx → Option (List S)

/-! ## Which code -/

mutual
/-- The code that `expr` is proved of: all but what the compiler doesn't write. Its variables have their own names, and values. -/
def okE (C : Cx) (c : Ctx) (e : JE) : Bool :=
  match e with
  | .bool _ | .null | .str _ => true
  | .var x => match Names.look x c.vars with | some (y, _) => Names.same y x && !Names.has c.unset x | none => false
  | .big i nat => !nat || decide (0 ≤ i)
  | .num n _ => decide (n < 4294967296)
  | .ncmp _ a b | .and a b | .or a b => okE C c a && okE C c b
  | .not a | .mem a _ | .isNull a | .eqs a _ => okE C c a
  | .idx a i => okE C c a && safe i
  | .cond q a b => okE C c q && okE C c a && okE C c b
  | .prim o es => okOp o && okEs C c es
  | .call f es => (Names.look f C.names).isSome && okEs C c es
  | .arr es => okEs C c es
  | .obj fs es => decide fs.Nodup && okEs C c es
  | .spread a _ es => okE C c a && okEs C c es
  | .host f _ es => (match f with | .var _ => true | _ => false) && okE C c f && okEs C c es
def okEs (C : Cx) (c : Ctx) (es : List JE) : Bool :=
  match es with
  | [] => true
  | e :: es => okE C c e && okEs C c es
end
/-- An expression, as it is written: by itself, and where a variable of type `t` gets it. -/
def written1 (C : Cx) (T : Ty → Option String) (t : Ty) (e : JE) : X × X := (expr C e, value C T (some t) e)
/-- The same of code that the proofs are about. -/
def proved (C : Cx) (T : Ty → Option String) : Rec := fun c t e => if okE C c e then some (written1 C T t e) else none

/-! ## What the code before has found -/

/-- The type of what facts are about: the names of constructors, and strings. -/
def text : Ty := .data ""
/-- Whether the text at `k` is `n`, if that is known. -/
def told (c : Ctx) (k : JE) (n : String) : Option Bool :=
  match key k with
  | none => none
  | some p => c.facts.findSome? fun (q, t, m, is) => if q ≠ p then none else if t ≠ text then none else if m = n then is else if is = some true then some false else none
def know (c : Ctx) (k : JE) (n : String) (is : Bool) : Ctx :=
  match key k with | some p => { c with facts := (p, text, n, some is) :: c.facts } | none => c
def learn (c : Ctx) (q : JE) (is : Bool) : Ctx := match q with | .eqs k n => know c k n is | _ => c

/-! ## `if` and `switch` -/

/-- An `else`, if there is anything in it. -/
def orElse (b : List S) : Option (List S) := if b.isEmpty then none else some b
section
variable (r : Rec) (c : Ctx)
def tellQ : JE → Option Bool | .eqs k n => told c k n | _ => none
def branch (q : JE) (yes no : To) (more : List S) : Option (List S) :=
  match tellQ c q with
  | some t => do some (inBraces (← (if t then yes else no) c) ++ more)
  | none => do some (.ifS (← r c boolTy q).1 (← yes (learn c q true)) (orElse (← no (learn c q false))) :: more)
/-- (What a test isn't written for comes after what leaves, as before.) -/
def ifLeaves (q : JE) (yes no : To) : Option (List S) :=
  match tellQ c q with
  | some true => do some (inBraces (← yes c) ++ (← no c))
  | some false => no c
  | none => do some (.ifS (← r c boolTy q).1 (← yes (learn c q true)) none :: (← no c))
/-- `ld`, `lv`: whether the default's statements, or those for this string, leave. -/
def switch (lv : String → Bool) (ld : Bool) (k : JE) (cs : List (String × To)) (no : To) (more : List S) : Option (List S) := do
  let x ← r c .str k
  let d ← no (cs.foldr (fun p c => know c k p.1 false) c)
  let arms ← (cs.filter fun p => told c k p.1 != some false).mapM fun p => do some (p.1, ← p.2 (know c k p.1 true), lv p.1)
  some (switchS x.1 arms d ld ++ more)
end

/-- How TypeScript puts code together; of an expression, the first is by itself, and the second for a variable. -/
@[reducible] def code : Flow.Body.Code where
  B := List S
  X := X × X
  empty := []
  inner := false
  letE _ y x b := .const y x.2 :: b
  letN _ y b := .decl y :: b
  assign y x b := .set y x.2 :: b
  ret x := [.ret x.1]
  cont := [.cont]
  seq a b := inBraces a ++ b
  tail := false
  value _ := []
  letB _ a b := a ++ b
def splits : Body.Splits Bool code where
  branch r c q yes no rest := do branch r c q yes no (← rest [])
  guard := ifLeaves
  cases _ lv ld r c _ k cs no rest := do switch r c lv ld k cs no (← rest [])

/-- The body of a function, or some statements of it. -/
def write (r : Rec) (T : Ty) (n : Nat) : Body.GoOf Bool code := Body.sts T (fun _ => r) (Body.branches (fun _ => splits) (fun _ => r) Body.nothing) n

/-- Where a function begins, in a file where no variable has a name of `R`. -/
def start (R : List String) : Ctx where
  -- (`text` alone: the facts are about nothing else)
  types := ⟨.node .leaf 0 "" { kind := .opt, shape := .opt, base := "", args := "", ctors := [] } .leaf, by decide⟩
  sigs := .empty
  fns := .empty
  field := id
  variant := id
  free l x := if Names.has l x then freeFrom l x (l.length + 1) 1 else x
  taken := R
/-- A function, as it is written; `ts`: its parameters' types. -/
def funcOf (C : Cx) (r : Rec) (R : List String) (ts : List Ty) (f : String) (fn : JFn) : Option Func :=
  (Body.fnBody (write r .nat 100000) (start R) fn ts).map fun (ps, b) => ⟨C.name f, ps, if fn.loop then [.loop b] else b⟩

end Leanto.Backend.TypeScript
