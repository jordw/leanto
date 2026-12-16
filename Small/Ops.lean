import Small.Translate
/-! Every operation, reached from ordinary Lean, translated and proved. -/
namespace Small.Test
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
end Small.Test
