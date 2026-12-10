import Leanto
import Std.Data.HashMap

/-! TypeScript printer edge cases, each once a tsc or syntax error (TS audit
follow-ups, docs/archive/findings-2026-11-27_2026-12-06.md 2026-12-05). `Fixtures.Cases.run` replays them
as `print.*` in every language. -/

namespace Fixtures.Printing

/-- `o.getD d` (`o ?? d`) as an operand of `||` / `&&`: JavaScript rejects
`??` mixed with either without parentheses. -/
@[leanto] def getDOr (o : Option Bool) (b : Bool) : Bool := o.getD false || b
@[leanto] def getDAnd (o : Option Bool) (b : Bool) : Bool := b && o.getD true
@[leanto] def orGetD (o : Option Bool) (b : Bool) : Bool := b || o.getD false
@[leanto] def headOr (xs : List Nat) (b : Bool) : Bool := (xs.head?.map (fun x => decide (x > 2))).getD false || b
@[leanto] def firstOr (xs : Array Bool) (b : Bool) : Bool := xs[0]?.getD false || b
@[leanto] def findAnd (xs : List Bool) (b : Bool) : Bool := b && (xs.find? id).getD true

/-- A pair's unused half in a lambda that calls another function. -/
def big (k : Nat) : Bool := k > 2
@[leanto] def allBig (ps : List (Nat × String)) : Bool := ps.all fun (k, _) => big k
inductive Fault where | loss | dup | crash
  deriving BEq, Repr
structure Decl where
  loss : Bool
  dup : Bool
def Decl.allows (d : Decl) : Fault → Bool
  | .loss => d.loss
  | .dup => d.dup
  | .crash => true
@[leanto] def allAllowed (d : Decl) (lost : List (Fault × String)) (b : Bool) : Bool :=
  !(lost.all fun (k, _) => d.allows k) && b
@[leanto] def restarted (d : Decl) (lost : List (Fault × String)) (n : Nat) (same : Bool) : Nat :=
  if lost.isEmpty then n
  else if !(lost.all fun (k, _) => d.allows k) && same && d.dup then n + 100
  else lost.foldl (fun a (k, s) => if k == .crash then a + s.length else a + 1) n
/-- An unused parameter gets a `_` prefix in every backend; `η` was `_` and
`ηη` `__`, so the unused `η` and the used `ηη` were both `__` (a duplicate
parameter: a SyntaxError in TS, the wrong argument in Ruby). -/
@[leanto] def underscores (η : Nat) (ηη : Nat) : Nat := ηη + 1
@[leanto] def foldFirst (ps : List (Nat × String)) : Nat := ps.foldl (fun acc (k, _) => acc + k) 0

/-- A recursion through `Option.map`: its loop's temporary was untyped
(TS7022). -/
def takeOne (p : Nat) : List Nat → Option (List Nat)
  | [] => none
  | q :: qs => if q == p then some qs else (takeOne p qs).map (q :: ·)

structure Audit where
  count : Nat
  bad : Nat
  seen : Std.HashMap Nat Nat

/-- `!=` on `Nat` next to `HashMap.insert`: a `BEq Nat` instance shared by
both reached the insert un-erased (`rt.map_insert(inst, …)`). -/
def onSent (a : Audit) (id : Nat) : Audit :=
  let a := if id != a.count then { a with bad := a.bad + 1 } else a
  { a with count := a.count + 1, seen := a.seen.insert id 0 }

/-- A lambda over a pair whose second half is unused (TS6133). -/
def allFirst (ps : List (Nat × String)) : Bool := ps.all fun (k, _) => k > 2

def nums (arg : String) : List Nat := (arg.splitOn ",").filterMap String.toNat?

def optBool (s : String) : Option Bool :=
  if s == "t" then some true else if s == "f" then some false else none

@[leanto] def runPrinting (w arg : String) : String :=
  let xs := nums arg
  if w == "getD" then
    -- `o,b`: `o` is t, f or anything else (`none`)
    match arg.splitOn "," with
    | [o, b] => s!"{getDOr (optBool o) (b == "t")} {getDAnd (optBool o) (b == "t")} {orGetD (optBool o) (b == "t")}"
    | _ => "bad arg"
  else if w == "takeOne" then
    match takeOne 3 xs with
    | some ys => s!"some {ys}"
    | none => "none"
  else if w == "onSent" then
    let a := xs.foldl onSent { count := 0, bad := 0, seen := {} }
    s!"{a.count} {a.bad} {a.seen.size}"
  else if w == "allFirst" then toString (allFirst (xs.map fun n => (n, toString n)))
  else if w == "underscores" then toString (underscores 1 (xs.length))
  else if w == "allAllowed" then
    toString (allAllowed { loss := true, dup := false } (xs.map fun n => (if n % 3 == 0 then .loss else if n % 3 == 1 then .dup else .crash, toString n)) true)
  else if w == "restarted" then
    toString (restarted { loss := false, dup := true } (xs.map fun n => (if n % 3 == 0 then .loss else if n % 3 == 1 then .dup else .crash, toString n)) 7 true)
  else if w == "headOr" then toString (headOr xs false)
  else "unknown"

end Fixtures.Printing
