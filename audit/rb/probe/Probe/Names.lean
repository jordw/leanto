import Leanto
namespace Probe.Names

-- functions named like Ruby / Module / Kernel methods
@[leanto] def print (n : Nat) : Nat := n + 1
@[leanto] def puts (n : Nat) : Nat := n + 2
@[leanto] def p (n : Nat) : Nat := n + 3
@[leanto] def loop (n : Nat) : Nat := n + 4
@[leanto] def raise (n : Nat) : Nat := n + 5
@[leanto] def it (n : Nat) : Nat := n + 6
@[leanto] def privateClassMethod (n : Nat) : Nat := n + 7
@[leanto] def methodMissing (n : Nat) : Nat := n + 8
@[leanto] def respondToMissing? (n : Nat) : Bool := n > 9
@[leanto] def «then» (n : Nat) : Nat := n + 10
@[leanto] def «end» (n : Nat) : Nat := n + 11
@[leanto] def «self» (n : Nat) : Nat := n + 12
@[leanto] def «__FILE__» (n : Nat) : Nat := n + 13
@[leanto] def freeze (n : Nat) : Nat := n + 14
@[leanto] def inspect (n : Nat) : Nat := n + 15
@[leanto] def constMissing (n : Nat) : Nat := n + 16
@[leanto] def String (n : Nat) : Nat := n + 17
@[leanto] def Integer (n : Nat) : Nat := n + 18
@[leanto] def Array (n : Nat) : Nat := n + 19
@[leanto] def singletonMethodAdded (n : Nat) : Nat := n + 20
@[leanto] def binding (n : Nat) : Nat := n + 21
@[leanto] def exit (n : Nat) : Nat := n + 22
@[leanto] def sleep (n : Nat) : Nat := n + 23
@[leanto] def rand (n : Nat) : Nat := n + 24
@[leanto] def caller (n : Nat) : Nat := n + 25
@[leanto] def dup (n : Nat) : Nat := n + 26

-- `?`, `!` and `'` variants of one name
@[leanto] def get (xs : List Nat) (i : Nat) : Nat := xs.getD i 0
@[leanto] def get? (xs : List Nat) (i : Nat) : Option Nat := xs[i]?
@[leanto] def get! (xs : List Nat) (i : Nat) : Nat := xs[i]!
@[leanto] def get' (xs : List Nat) (i : Nat) : Nat := xs.getD i 1
@[leanto] def get_ (xs : List Nat) (i : Nat) : Nat := xs.getD i 2
@[leanto] def isValid? (n : Nat) : Bool := n > 3

-- locals named like Ruby keywords / methods, one captured in a loop (`loop do`)
@[leanto] def locals (n : Nat) : Nat := Id.run do
  let mut loop := 0
  let mut it := 1
  let mut p := 2
  let mut self := 3
  let mut fs : List (Nat → Nat) := []
  for i in [0:n] do
    let __method__ := i * 2
    let puts := i + 1
    fs := (fun x => x + puts + __method__) :: fs
    loop := loop + puts
    it := it * 2
    p := p + self
    self := self + 1
  return loop + it + p + self + (fs.map (· 1)).foldl (· + ·) 0

-- fields named like Data / Object methods
@[leanto] structure Rec where
  «with» : Nat
  hash : Nat
  «class» : Nat
  members : Nat
  toH : Nat
  send : Nat
  method : Nat
  freeze : Nat
  objectId : Nat
  «then» : Nat
  «end» : Nat
  valid? : Bool
  instanceVariables : Nat
  display : Nat
  pp : Nat
  deriving BEq, Repr

@[leanto] def mkRec (n : Nat) : Rec := ⟨n, n+1, n+2, n+3, n+4, n+5, n+6, n+7, n+8, n+9, n+10, n > 3, n+11, n+12, n+13⟩
@[leanto] def recSum (r : Rec) : Nat := r.with + r.hash + r.class + r.members + r.toH + r.send + r.method + r.freeze + r.objectId + r.then + r.end + (if r.valid? then 1000 else 0) + r.instanceVariables + r.display + r.pp
@[leanto] def bump (r : Rec) : Rec := { r with hash := r.hash + 100, «with» := r.with + 1 }

end Probe.Names
