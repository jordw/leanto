import Probe.Common
/-! Harder in-place shapes for rw/brisk-crane: one array in two fields of a
result, results built from arguments, owned variants called across
functions. -/
namespace Probe.Alias2
open Probe

@[leanto] structure Two where
  x : Array Nat
  y : Array Nat
  deriving Leanto.EncodeJson

def pushAll (a : Array Nat) (k : Nat) : Array Nat := Id.run do
  let mut a := a
  for i in [0:k] do a := a.push i
  return a

def dup (k : Nat) : Two := let a := pushAll #[] k; { x := a, y := a }
def addX (t : Two) (v : Nat) : Two := { t with x := t.x.push v }
def wrap (a : Array Nat) : Two := { x := a, y := pushAll #[] 1 }
def both (a : Array Nat) : Two := { x := a, y := a }
def loopX (t : Two) (k : Nat) : Two := Id.run do
  let mut t := t
  for i in [0:k] do t := addX t i
  return t

@[leanto] def dupPush (k : Nat) : Two := let t := dup k; { t with x := t.x.push 9 }
@[leanto] def dupAdd (k : Nat) : Two := addX (dup k) 9
@[leanto] def dupLoop (k : Nat) : Two := loopX (dup k) 3
@[leanto] def wrapKeep (k : Nat) : Array Nat × Two := let a := pushAll #[] k; (a, addX (wrap a) 5)
@[leanto] def bothLoop (k : Nat) : Two := loopX (both (pushAll #[] k)) 2
@[leanto] def swapXY (k : Nat) : Two := Id.run do
  let mut t : Two := { x := pushAll #[] k, y := #[] }
  for i in [0:3] do
    t := { x := t.y, y := t.x }
    t := addX t i
  return t
@[leanto] def selfAssign (k : Nat) : Two := Id.run do
  let mut t : Two := { x := pushAll #[] k, y := #[] }
  for i in [0:3] do
    t := { t with y := t.x }
    t := addX t i
  return t
@[leanto] def condShare (k : Nat) : Two := Id.run do
  let mut t : Two := { x := pushAll #[] k, y := #[] }
  for i in [0:4] do
    if i % 2 == 0 then t := { t with y := t.x } else t := addX t i
  return t
@[leanto] def arrOfTwo (k : Nat) : Array Two := Id.run do
  let t := dup k
  let mut out : Array Two := #[t]
  for i in [0:2] do out := out.push (addX t i)
  return out
@[leanto] def retArg (a : Array Nat) : Two := loopX (both a) 2

def cases : List String :=
  [0, 2].flatMap fun k => [case "dupPush" [j k] (dupPush k), case "dupAdd" [j k] (dupAdd k), case "dupLoop" [j k] (dupLoop k),
    case "wrapKeep" [j k] (wrapKeep k), case "bothLoop" [j k] (bothLoop k), case "swapXY" [j k] (swapXY k),
    case "selfAssign" [j k] (selfAssign k), case "condShare" [j k] (condShare k), case "arrOfTwo" [j k] (arrOfTwo k),
    case "retArg" [j (pushAll #[] k)] (retArg (pushAll #[] k))]

#eval emit "Alias2" cases
end Probe.Alias2
