import Leanto
/-! Scaling probes: each is linear in Lean (unique values updated in place). -/
namespace Probe.Perf

/-- `set!` in a `for` loop; the index does not read the array. -/
@[leanto] def setBangLoop (n : Nat) : Nat := Id.run do
  let mut arr := (List.replicate n 0).toArray
  for i in [0:n] do
    arr := arr.set! i (i + 1)
  return arr.size + arr[n / 2]!

/-- `set!` by tail recursion. -/
@[leanto] def setBangRec (arr : Array Nat) (i n : Nat) : Array Nat :=
  if i < n then setBangRec (arr.set! i i) (i + 1) n else arr
termination_by n - i

@[leanto] def setBangRecSum (n : Nat) : Nat := (setBangRec ((List.replicate n 0).toArray) 0 n)[n / 2]!

/-- `arr[i] := v` with a proof (the `set` with `h : i < size`). -/
@[leanto] def setProofLoop (n : Nat) : Nat := Id.run do
  let mut arr := (List.replicate n 0).toArray
  for h : i in [0:arr.size] do
    if h' : i < arr.size then
      arr := arr.set i (i + 1) h'
  return arr.size + arr[n / 2]!

/-- A structure holding an array, updated in a loop. -/
@[leanto] structure Buf where
  data : Array Nat
  count : Nat

@[leanto] def bufLoop (n : Nat) : Nat := Id.run do
  let mut b : Buf := { data := #[], count := 0 }
  for i in [0:n] do
    b := { b with data := b.data.push i, count := b.count + 1 }
  return b.data.size + b.count

/-- A string built with `push` while its length is read. -/
@[leanto] def strLenLoop (n : Nat) : Nat := Id.run do
  let mut s := ""
  for _ in [0:n] do
    s := s.push 'a'
  return s.length

/-- A list consumed with `match` (head and tail) outside a loop, by recursion. -/
@[leanto] def sumList : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => sumList xs (acc + x)

@[leanto] def sumListN (n : Nat) : Nat := sumList (List.range n) 0

/-- A HashMap fold with getD + insert (word count). -/
@[leanto] def mapCount (n : Nat) : Nat :=
  let m := (List.range n).foldl (fun (m : Std.HashMap Nat Nat) i => m.insert (i % 1000) (m.getD (i % 1000) 0 + 1)) {}
  m.size

@[leanto] structure In where
  arr : Array Nat
  k : Nat
@[leanto] structure Out where
  inner : In
  tag : String

/-- An array two fields deep, pushed to in a loop. -/
@[leanto] def nestedPush (n : Nat) : Nat := Id.run do
  let mut o : Out := { inner := { arr := #[], k := 0 }, tag := "t" }
  for i in [0:n] do
    o := { o with inner := { o.inner with arr := o.inner.arr.push i, k := o.inner.k + 1 } }
  return o.inner.arr.size + o.inner.k

/-- `set` with a proof, on an array in a structure field, by a step function. -/
@[leanto] def stepSet (b : Buf) (i : Nat) : Buf :=
  if h : i < b.data.size then { b with data := b.data.set i (i + 1) h, count := b.count + 1 } else b

@[leanto] def fieldSetLoop (n : Nat) : Nat :=
  let b := (List.range n).foldl stepSet { data := (List.replicate n 0).toArray, count := 0 }
  b.count

end Probe.Perf
