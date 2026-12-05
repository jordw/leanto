import Leanto
import Std.Data.HashMap
/-! Shapes that stress the Go printer's type inference (`synth`, expected
types, `nil` vs `[]T{}`), each compared with Lean's own result. -/
namespace Probe.Typing
open Std

def sl (xs : List Nat) : String := "[" ++ ",".intercalate (xs.map toString) ++ "]"

@[leanto] def optEmpty (b : Bool) : Option (List Nat) := if b then none else some []
@[leanto] def pairNone (n : Nat) : Option Nat × Option String := (none, if n > 2 then some "x" else none)
def emptyL {α : Type} : List α := []
@[leanto] def useEmpty (n : Nat) : List Nat × List String := (emptyL ++ [n], emptyL)
@[leanto] def fm (xs : List Nat) : List Nat := xs.filterMap fun x => if x % 2 == 0 then none else some (x * 10)

@[leanto] structure Ops where
  f : Nat → Nat
  name : String

@[leanto] def applyOps (os : List Ops) (x : Nat) : Nat := os.foldl (fun acc o => o.f acc) x
@[leanto] def mkOps (k : Nat) : List Ops := [⟨(· + k), "add"⟩, ⟨(· * 2), "dbl"⟩, ⟨Nat.succ, "succ"⟩]
@[leanto] def runOps (k x : Nat) : Nat := applyOps (mkOps k) x

def twice {α : Type} (f : α → α) (x : α) : α := f (f x)
@[leanto] def useTwice (n : Nat) : Nat × String × List Nat :=
  (twice (· + 3) n, twice (· ++ "!") "hi", twice (fun xs => n :: xs) [])

@[leanto] def pointFree (xs : List Nat) : Nat × List Nat := (xs.foldl Nat.max 0, xs.map (Nat.add 1))

@[leanto] def nested (o : Option (Option Nat)) : String :=
  match o with
  | none => "none"
  | some none => "some none"
  | some (some n) => s!"some some {n}"
@[leanto] def mkNested (n : Nat) : Option (Option Nat) := if n == 0 then none else if n == 1 then some none else some (some n)

@[leanto] def exc (n : Nat) : Except String (Option Nat) := do
  if n == 0 then throw "zero"
  if n == 1 then return none
  return some (n * 2)
@[leanto] def excStr (n : Nat) : String :=
  match exc n with
  | .error e => s!"error {e}"
  | .ok none => "ok none"
  | .ok (some v) => s!"ok {v}"

@[leanto] def tupleKeys (xs : List (Nat × String)) : Nat :=
  let m : HashMap (Nat × String) Nat := xs.foldl (fun m k => m.insert k (m.getD k 0 + 1)) {}
  m.getD (1, "a") 0 * 100 + m.size

@[leanto] def setOpt (n : Nat) : Array (Option Nat) := (Array.replicate 4 none).set! (n % 6) (some n)

@[leanto] structure P4 where
  a : Nat
  b : Nat
  c : String
  d : List Nat
  deriving Repr

-- a record update that swaps two fields, in a loop
@[leanto] def swapLoop (k : Nat) : String := Id.run do
  let mut s : P4 := { a := 1, b := 2, c := "c", d := [] }
  for i in [0:k] do
    s := { s with a := s.b, b := s.a + i }
  return s!"{s.a} {s.b} {s.c} {sl s.d}"

-- the same, outside a loop
@[leanto] def swapOnce (s : P4) : P4 := { s with a := s.b, b := s.a }
@[leanto] def swapOnceStr (x y : Nat) : String := let s := swapOnce ⟨x, y, "c", [x]⟩; s!"{s.a} {s.b} {sl s.d}"

-- a field updated from another field of the updated copy
@[leanto] def chainUpd (n : Nat) : String := Id.run do
  let mut s : P4 := { a := n, b := 0, c := "", d := [] }
  for _ in [0:3] do
    s := { s with b := s.a + s.b, a := s.b, d := s.d ++ [s.a] }
  return s!"{s.a} {s.b} {sl s.d}"

@[leanto] def optFn (b : Bool) : Option (Nat → Nat) := if b then some (· * 7) else none
@[leanto] def useOptFn (n : Nat) : Nat := match optFn (n % 2 == 0) with | some f => f n | none => 0

@[leanto] def zipSum (xs ys : List Nat) : List Nat := (xs.zip ys).map fun (a, b) => a + b
@[leanto] def unzipL (xs : List (Nat × String)) : List Nat × List String := xs.unzip

def genId {α : Type} (x : α) : α := x
@[leanto] def genFn (n : Nat) : Nat := (genId (fun (x : Nat) => x + 1)) n

@[leanto] structure Box (α : Type) where
  items : List α
  label : String

@[leanto] def emptyBox (s : String) : Box Nat := { items := [], label := s }
@[leanto] def boxLen (b : Box Nat) : Nat := b.items.length

@[leanto] def earlyRet (xs : List Nat) : Nat := Id.run do
  for x in xs do
    if x > 10 then return x
  return 0

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end
@[leanto] def evenOdd (n : Nat) : Bool × Bool := (isEven n, isOdd n)

def ss (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"
def so (o : Option Nat) : String := match o with | none => "none" | some n => s!"some {n}"
def sos (o : Option String) : String := match o with | none => "none" | some n => s!"some {n}"
def sol (o : Option (List Nat)) : String := match o with | none => "none" | some n => s!"some {sl n}"

@[leanto] def line (i : Nat) : String :=
  let xs := [i % 7, i % 5, 12, i % 3, i]
  let (p1, p2) := pairNone i
  let (e1, e2) := useEmpty i
  let (t1, t2, t3) := useTwice i
  let (f1, f2) := pointFree xs
  let (u1, u2) := unzipL [(i, "q")]
  let (b1, b2) := evenOdd (i % 9)
  s!"{sol (optEmpty (i % 2 == 0))} {so p1} {sos p2} {sl e1} {ss e2} {sl (fm xs)} {runOps i 3} {t1} {t2} {sl t3} {f1} {sl f2} " ++
  s!"{nested (mkNested (i % 3))} {excStr (i % 3)} {tupleKeys [(1, "a"), (i % 2, "a"), (1, "b")]} {",".intercalate ((setOpt i).toList.map so)} " ++
  s!"{swapLoop (i % 5)} {swapOnceStr i (i + 1)} {chainUpd i} {useOptFn i} {sl (zipSum xs [1, 2])} {sl u1} {ss u2} {genFn i} " ++
  s!"{boxLen (emptyBox "x")} {earlyRet xs} {b1} {b2}"

#eval show IO Unit from do
  IO.FS.writeFile "expected/typing.txt" (String.intercalate "\n" ((List.range 40).map line) ++ "\n")
end Probe.Typing
