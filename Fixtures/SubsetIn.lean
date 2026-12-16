import Leanto

/-! The provable subset (docs/provable-subset.md): one function per row of
the page's "In" lists. Every function here is in the subset
(tests/subset/run.sh checks `leanto list --subset`), and `gen` translates
this module in every language (an In row that gen refuses is a bug in the
page). -/

namespace Fixtures.SubsetIn

/-! ### Types: numbers, scalars -/

@[leanto] def inNat (a : Nat) (b : Int) : Int := a + b
@[leanto] def inUInt (a : UInt8) (b : UInt16) (c : UInt32) (d : UInt64) : UInt64 :=
  a.toUInt64 + b.toUInt64 + c.toUInt64 + d
@[leanto] def inSInt (a : Int8) (b : Int16) (c : Int32) (d : Int64) : Int64 :=
  a.toInt64 + b.toInt64 + c.toInt64 + d
@[leanto] def inFloat (x : Float) : Float := x * 2.0
@[leanto] def inScalars (b : Bool) (s : String) (c : Char) (_u : Unit) : String :=
  if b then s.push c else s

/-! ### Refinements -/

@[leanto] def inFin (i : Fin 10) : Nat := i.val
@[leanto] def inVector (v : Vector Nat 3) : Nat := v[0] + v[2]
@[leanto] def inSubtype (x : { n : Nat // n > 0 }) : Nat := x.val - 1
@[leanto] def inBounded (a : Leanto.Nat53) (b : Leanto.Int53) : Leanto.Int53 := b + a.toInt53

/-! ### Library containers -/

@[leanto] def inOption (x : Option Nat) : Nat := x.getD 0
@[leanto] def inExcept (x : Except String Nat) : Nat := match x with | .ok n => n | .error _ => 0
@[leanto] def inPair (p : Nat × String) : String := p.2 ++ toString p.1
@[leanto] def inList (xs : List Nat) : Nat := xs.foldl (· + ·) 0
@[leanto] def inArray (xs : Array Int) : Int := xs.foldl (· + ·) 0
@[leanto] def inByteArray (b : ByteArray) : Nat := b.size
@[leanto] def inHashMap (m : Std.HashMap String Nat) : Nat := m.getD "a" 0
@[leanto] def inTreeMap (m : Std.TreeMap Nat String) : String := m.getD 1 ""
@[leanto] def inHashSet (s : Std.HashSet Nat) : Bool := s.contains 3
@[leanto] def inTreeSet (s : Std.TreeSet String) : Nat := s.size
@[leanto] def inOrdering (a b : Nat) : Ordering := compare a b
@[leanto] def inStep (n : Nat) : Leanto.Step Nat String Nat :=
  if n > 3 then .done n else .await (n + 1) "more"

/-! ### Your types -/

@[leanto] inductive Light where
  | red | yellow | green
  deriving BEq, Ord

@[leanto] structure Account where
  owner : String
  balance : Int
  deriving BEq

@[leanto] inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)

@[leanto] inductive Chain where
  | stop
  | link (n : Nat) (rest : Chain)

mutual
@[leanto] inductive Ev where
  | zero
  | succ (o : Od)
@[leanto] inductive Od where
  | succ (e : Ev)
end

@[leanto] inductive Rose where
  | node (label : Nat) (children : List Rose)

@[leanto] def inEnum (l : Light) : Light := match l with | .red => .green | .green => .yellow | .yellow => .red
@[leanto] def inRecord (a : Account) (d : Int) : Account := { a with balance := a.balance + d }
@[leanto] def inSum (s : Shape) : Nat := match s with | .circle r => 3 * r * r | .rect w h => w * h
@[leanto] def inRecursive : Chain → Nat
  | .stop => 0
  | .link n rest => n + inRecursive rest
mutual
@[leanto] def evCount : Ev → Nat
  | .zero => 0
  | .succ o => odCount o + 1
@[leanto] def odCount : Od → Nat
  | .succ e => evCount e + 1
end
@[leanto] def inNested : Rose → Nat
  | .node l cs => l + (cs.attach.map fun ⟨c, _⟩ => inNested c).sum

/-! ### Aliases, proofs -/

abbrev Money := Int
def Cents := Nat
@[leanto] def inAbbrev (m : Money) : Money := m * 100
@[leanto] def inDefAlias (c : Cents) : Cents := Nat.succ c
@[leanto] def inProof (xs : Array Nat) (i : Nat) (h : i < xs.size) : Nat := xs[i]

/-! ### Code -/

@[leanto] def inMatchIfLet (n : Nat) : Nat :=
  let m := n * 2
  have k := m + 1
  match n with
  | 0 => k
  | _ => if m > 10 then m else k

@[leanto] def inDoLoop (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do
    if x == 0 then continue
    if x > 100 then break
    s := s + x
  return s

@[leanto] def inDoReturn (xs : Array Nat) : Option Nat := Id.run do
  for i in [0:xs.size] do
    if xs[i]! > 5 then return some i
  return none

@[leanto] def inStructural : List Nat → Nat
  | [] => 0
  | x :: xs => x + inStructural xs

@[leanto] def inTermination (n k : Nat) : Nat :=
  if k ≤ 1 then 0 else if n < k then 0 else 1 + inTermination (n / k) k
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

@[leanto] def inLambda (xs : List Nat) : List Nat := (xs.map (fun x => x + 1)).filter (· > 2)

def bumpBy (k x : Nat) : Nat := x + k
@[leanto] def inNamedArg (xs : List Nat) : List Nat := (xs.map (bumpBy 3)).map Nat.succ

@[leanto] def inLocalFn (xs : List Nat) : Nat :=
  let sq := fun (x : Nat) => x * x
  sq 3 + (xs.map sq).sum

instance : BEq Shape where
  beq a b := match a, b with
    | .circle r, .circle s => r == s
    | .rect w h, .rect v k => w == v && h == k
    | _, _ => false
@[leanto] def inInstances (a b : Shape) (l m : Light) : Bool := a == b && compare l m == .lt

/-! ### Monads -/

@[leanto] def inId (n : Nat) : Nat := Id.run do
  let mut x := n
  x := x + 1
  return x

@[leanto] def inOptionDo (a b : Option Nat) : Option Nat := do
  let x ← a
  let y ← b
  return x + y

@[leanto] def inExceptDo (n : Nat) : Except String Nat := do
  if n == 0 then throw "zero"
  return 100 / n

end Fixtures.SubsetIn
