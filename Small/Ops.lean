import Leanto.Frontend.Translate
/-! Every operation, reached from ordinary Lean, translated and proved. -/
namespace Leanto.Small.Test
open Leanto.Core
def nats (a b : Nat) : Nat × Nat × Nat × Nat × Nat × Bool × Bool × Bool :=
  (a + b, a - b, a * b, a / b, a % b, decide (a < b), decide (a ≤ b), a == b)
def ints (a b : Int) : Int × Int × Int × Int × Int × Bool × Bool × Bool :=
  (a + b, a - b, a * b, a / b, a % b, decide (a < b), decide (a ≤ b), a == b)
def intConv (a : Int) (n : Nat) : Nat × Int := (a.toNat, Int.ofNat n)
def u8 (a b : UInt8) : UInt8 × UInt8 × UInt8 × UInt8 × UInt8 := (a + b, a - b, a * b, a ^^^ b, a >>> b)
def u16 (a b : UInt16) : UInt16 × UInt16 × UInt16 × UInt16 × UInt16 := (a + b, a - b, a * b, a ^^^ b, a >>> b)
def u32 (a b : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 := (a + b, a - b, a * b, a ^^^ b, a >>> b)
def u64 (a b : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 := (a + b, a - b, a * b, a ^^^ b, a >>> b)
def uConv (a : UInt8) (n : Nat) : Nat × UInt32 := (a.toNat, UInt32.ofNat n)
def strs (a b : String) : Bool × Bool × String := (a == b, decide (a < b), a ++ b)
def initials (names : List String) : String :=
  String.ofList (names.filterMap fun n => n.toList.head?)
def digits (s : String) : Bool := s.toList.all fun c => decide (48 ≤ c.toNat) && decide (c.toNat ≤ 57)
def total (n : Nat) : String := "total: " ++ Nat.repr n
def shift (c : Char) : Char := Char.ofNat (c.toNat + 1)
def arrs (xs : Array Nat) (i x : Nat) : Array Nat := if h : i < xs.size then xs.set i (xs[i] + x) else xs.push x
def noNats : Array Nat := Array.empty
def stock (m : Map String Nat) (sku : String) (n : Nat) : Map String Nat :=
  match m.get? sku with
  | some k => if k + n = 0 then m.erase sku else m.insert sku (k + n)
  | none => m.insert sku n
def stockTotal (m : Map String Nat) : Nat := m.toList.foldl (fun t p => t + p.2) m.size
def noStock : Map String Nat := Map.empty
/-- Tail-recursive countdown sum (100k deep: a loop in generated code, not stack). -/
def sumDown : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => sumDown n (acc + (n + 1))
/-- A fold over 100,000 elements: stack-safe in every language. -/
def bigSum : Nat := (List.range 100000).foldl (· + ·) 0
/-- Nat/Int mixed with Nat53/Int53 values (constructed here from plain args). -/
def mulN53 (n q : Nat) : Nat := n * (Leanto.Nat53.ofNat q).val
def addN53 (a b : Nat) : Nat53 := Leanto.Nat53.ofNat a + Leanto.Nat53.ofNat b
def mulI53 (a b : Int) : Int53 := Leanto.Int53.ofInt a * Leanto.Int53.ofInt b
def cmp53 (a b : Int) : Bool × Bool × Bool :=
  let x := Leanto.Int53.ofInt a; let y := Leanto.Int53.ofInt b
  (x ≤ y, x < y, x == y)
/-- 100k-element list operations: generated code must not recurse per element. -/
def bigMap : List Nat := (List.range 100000).map (· + 1)
def bigFilter : List Nat := (List.range 100000).filter (· % 2 == 0)
def bigFoldr : Nat := (List.range 100000).foldr (· + ·) 0
def bigAppend : List Nat := List.range 50000 ++ List.range 50000
def bigFlatMap : List Nat := (List.range 1000).flatMap (fun i => List.range 100)
/-- Foldr-shaped recursion (cons case calls on the tail under one
constructor): translated to `List.foldr`, stack-safe, at 100k. -/
def sumR : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumR xs
def dblR : List Nat → List Nat
  | [] => []
  | x :: xs => (2 * x) :: dblR xs
def filterBigR : List Nat → List Nat
  | [] => []
  | x :: xs => if 50000 < x then x :: filterBigR xs else filterBigR xs
/-- Foldr shape with a pass-through parameter. -/
def idsR (suffix : String) : List (Nat × String) → List String
  | [] => []
  | p :: ps => (p.2 ++ suffix) :: idsR suffix ps
def bigSumR : Nat := sumR (List.range 100000)
def bigDblR : List Nat := dblR (List.range 100000)
def bigFilterR : List Nat := filterBigR (List.range 100000)
def bigIdsR : List String := idsR "!" ((List.range 100000).map (fun i => (i, Nat.repr i)))
/-- Foldr shape whose result is a pair, taken apart and used twice. -/
def countR : List Nat → List Nat × Nat
  | [] => ([], 0)
  | x :: xs =>
    let (l, c) := countR xs
    (x :: l, c + 1)
/-- Two identical recursive calls in exclusive branches. -/
def pickR (flag : Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => if flag then x + pickR flag xs else x + pickR flag xs
def bigCountR : List Nat × Nat := countR (List.range 100000)
def bigPickR : Nat := pickR true (List.range 100000)
set_option maxRecDepth 1000000 in
/-- 20k-entry Leanto.Map: insert, erase, lookup, fold and toList (100k proof terms OOM the kernel; 20k keeps the same shapes)
(countdown accumulators, so both the generated loops and the proofs
stay shallow; Map.insert itself is tree recursion of depth ~17). -/
def buildMap : Nat → Map String Nat → Map String Nat
  | 0, m => m
  | n + 1, m => buildMap n (m.insert (toString n) n)
def eraseEvens : Nat → Map String Nat → Map String Nat
  | 0, m => m
  | n + 1, m => eraseEvens n (m.erase (toString (2 * n)))
def bigStock (n : Nat) : Nat :=
  let m := eraseEvens (n / 2) (buildMap n Map.empty)
  (m.get? (toString (n - 1))).getD 0 + m.size + m.toList.foldl (fun t p => t + p.2) 0
def stockUp (names : List String) : Map String Nat := names.foldl (fun m s => stock m s 1) Map.empty
def remove (m : Map String Nat) (s : String) : Map String Nat := m.erase s
def stockList (m : Map String Nat) : List (String × Nat) := m.toList
def noteFor (m : Map String (Option Nat)) (s : String) : Nat :=
  match m.get? s with | none => 0 | some none => 1 | some (some n) => n + 2
def notes (names : List String) : List Nat :=
  let m := names.foldl (fun m s => m.insert s (if s == "a" then none else some 5)) (Map.empty : Map String (Option Nat))
  names.map (noteFor m) ++ [noteFor m "absent"]
def lists (xs ys : List Nat) : List Nat × List Nat × List Nat × Nat × Nat :=
  (xs ++ ys, xs.filter (· < 100), xs.flatMap (fun x => [x, x]), (xs.map (· + 1)).length, ys.foldr (fun a b => a - b) 3)
def slices (xs ys : Array Nat) (a b : Nat) : Array Nat × Array Nat × Array Nat := (xs ++ ys, xs.extract a b, if a < xs.size then xs.eraseIdx! a else xs)
def arrays (xs : Array Nat) : Array Nat × List Nat := (xs.map (· + 1), xs.toList)
/-! Lean's own functions and `do`, as ordinary code has them. -/
def yes (b : Bool) : String := if b then "yes" else "no"
def nat? (n : Option Nat) : String := match n with | none => "none" | some n => toString n
/-- The string functions, of `a`, with `b` as what to look for. -/
def text (a b : String) : List String :=
  [yes (a.startsWith b), yes (a.endsWith b), yes (a.contains b), yes (a.contains 'a'), yes (a.startsWith 'a'), yes (a.endsWith 'b'),
   yes (a.any Char.isDigit), yes (a.all Char.isDigit), a.trimAscii.toString, a.trimAsciiStart.toString, a.trimAsciiEnd.toString,
   (a.take 2).toString, (a.drop 2).toString, (a.takeEnd 2).toString, (a.dropEnd 2).toString, ((a.drop 1).dropEnd 1).toString,
   (a.takeWhile Char.isAlpha).toString, (a.dropWhile Char.isAlpha).toString, a.toUpper, a.toLower, a.push 'x',
   nat? a.toNat?, nat? (a.drop 1).toNat?, (match a.toInt? with | none => "none" | some i => s!"{i}"),
   toString (a.foldl (fun n c => n * 31 + c.toNat) 7), b.intercalate [a, "-", a], s!"{a.length}{yes a.isEmpty}"]
/-- The pieces of JSON text, and text in quotes. -/
def json (s : String) : List String × String := (Json.tokens s, Leanto.EncodeJson.str s)
def splits (a b : String) : List String × List String × List String :=
  (a.splitOn b, (a.split ',').toList.map (·.copy), (a.split Char.isWhitespace).toList.map (·.copy))
/-- `do` in `Except`, with `throw`. -/
def addUnder (limit t x : Nat) : Except String Nat := do
  if x > limit then throw s!"{x} is over {limit}"
  let t := t + x
  if t == 8 then throw "eight"
  return t
def sumUnder (limit t : Nat) : List Nat → Except String Nat
  | [] => return t
  | x :: xs => do sumUnder limit (← addUnder limit t x) xs
def checked (xs : List Nat) (limit : Nat) : String :=
  match sumUnder limit 0 xs with | .ok n => s!"ok {n}" | .error e => e
inductive Shape where | dot | line (n : Nat) | box (w h : Nat)
/-- A value with a constructor that is known in part, matched on all of them. -/
def narrow (n : Nat) : Nat × Nat :=
  let s := if n < 8 then Shape.line n else .box n 2
  let t := Shape.dot
  let area : Shape → Nat := fun s => match s with | .dot => 0 | .line n => n | .box w h => w * h
  let u := match s with | .dot => 1 | .line n => n + 1 | .box w h => w * h + (match s with | .line _ => 5 | _ => 7)
  (u, area t + area s)
mutual
/-- Two functions that call each other: the depth of brackets, and what is left. -/
def open_ (fuel : Nat) (cs : List Char) : Nat × List Char :=
  match fuel, cs with
  | fuel + 1, '(' :: cs => let (d, cs) := close fuel cs; let (e, cs) := open_ fuel cs; (max (d + 1) e, cs)
  | _, cs => (0, cs)
def close (fuel : Nat) (cs : List Char) : Nat × List Char :=
  match fuel with
  | 0 => (0, cs)
  | fuel + 1 => match open_ fuel cs with
    | (d, ')' :: cs) => (d, cs)
    | (d, cs) => (d, cs)
end
def depth (s : String) : List Nat := let (d, cs) := open_ (s.length * 2 + 1) s.toList; [d, cs.length]
set_option maxHeartbeats 2000000 in
#small text
#small narrow
#small json
#small splits
#small checked
#small depth
#small stockUp
#small remove
#small stockList
#small notes
#small lists
#small arrays
#small slices
#small nats
#small ints
#small intConv
#small u8
#small u16
#small u32
#small u64
#small uConv
#small strs
#small initials
#small digits
#small total
#small shift
#small arrs
#small noNats
#small stock
#small stockTotal
#small noStock
#small sumDown
#small bigSum
#small bigMap
#small bigFilter
#small bigFoldr
#small bigAppend
#small bigFlatMap
#small bigSumR
#small bigDblR
#small bigFilterR
#small bigIdsR
#small bigCountR
#small bigPickR
#small bigStock
#small mulN53
#small addN53
#small mulI53
#small cmp53
end Leanto.Small.Test
