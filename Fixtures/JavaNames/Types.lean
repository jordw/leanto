import Leanto
import Std.Data.HashMap

/-! Types named like the JDK and runtime types generated Java uses
(`java.lang.String`, `java.util.List`, `leanto.rt.Codecs`…): ordinary Lean
names that must not hide those types (docs/archive/findings-2026-11-27_2026-12-06.md, 2026-12-05). Every
function below makes the Java printer write one of the shadowed names;
`javac` over tests/java/gen proves they are qualified. Lean's own types are
written `_root_.String` here, since the structures take their names. -/

open Leanto

namespace Fixtures.JavaNames.Types

@[leanto] structure BigInteger where
  v : Nat
@[leanto] structure List where
  v : Nat
@[leanto] structure Optional where
  v : Nat
@[leanto] structure Map where
  v : Nat
@[leanto] structure Supplier where
  v : Nat
@[leanto] structure Function where
  v : Nat
@[leanto] structure BiFunction where
  v : Nat
@[leanto] structure String where
  s : _root_.String
@[leanto] structure StringBuilder where
  v : Nat
/-- A game's character: a plausible name (`String.push` prints `Character.toString`). -/
@[leanto] structure Character where
  name : _root_.String
  hp : Nat
@[leanto] structure Long where
  v : Nat
@[leanto] structure Boolean where
  v : Bool
@[leanto] structure Integer where
  v : Nat
@[leanto] structure Math where
  v : Nat
@[leanto] structure Object where
  v : Nat
@[leanto] structure Rt where
  v : Nat
@[leanto] structure Unit where
  v : Nat
@[leanto] structure Result where
  v : Nat
@[leanto] structure Pair where
  v : Nat
@[leanto] structure Codec where
  v : Nat
@[leanto] structure Codecs where
  v : Nat
@[leanto] structure Fn3 where
  v : Nat

/-- A record holding every shadowed JDK type (its codec writes them all). -/
@[leanto] structure Uses where
  n : Nat
  s : _root_.String
  xs : _root_.List UInt64
  bs : _root_.List Bool
  cs : _root_.List Char
  o : Option Nat
  m : Std.HashMap _root_.String Nat
  e : Except _root_.String Nat
  p : Nat × _root_.String
  u : _root_.Unit
  b53 : Nat53
  rt : Rt
  str : String

@[leanto] def shout (c : Character) : _root_.String := c.name.push '!'

@[leanto] def firstWord (xs : _root_.List UInt64) (l : Long) : UInt64 := xs.headD 0 + l.v.toUInt64

@[leanto] def firstFlag (xs : _root_.List Bool) (b : Boolean) : Bool := xs.headD b.v

@[leanto] def firstChar (cs : _root_.List Char) (i : Integer) : Nat := (cs.headD 'a').toNat + i.v

@[leanto] def joinAll (xs : _root_.List _root_.String) (s : String) : _root_.String :=
  s.s ++ ", ".intercalate xs ++ _root_.String.singleton 'x'

@[leanto] def below (a b : UInt64) : Bool := a < b && a ≤ b

@[leanto] def codeOf (c : Char) : UInt32 := c.val

@[leanto] def spread (a b : Nat53) (c : Int53) (m : Math) : Nat53 :=
  max a b - min a b + c.toNat53 + Nat53.ofNat m.v

@[leanto] def stars (n : Nat) (sb : StringBuilder) : _root_.String :=
  (_root_.List.range (n + sb.v)).foldl (fun s _ => s.push '*') ""

@[leanto] def lookup (m : Std.HashMap _root_.String Nat) (k : _root_.String) (x : Map) : Option Nat :=
  (m.get? k).map (· + x.v)

@[leanto] def orZero (o : Option Nat) (x : Optional) : Nat := o.getD x.v

@[leanto] def checked (n : Nat) (r : Result) : Except _root_.String Nat :=
  if n > r.v then .ok n else .error "small"

@[leanto] def swap (p : Nat × _root_.String) (x : Pair) : _root_.String × Nat := (p.2, p.1 + x.v)

@[leanto] def apply3 (f : Nat → Nat → Nat → Nat) (x : Fn3) : Nat := f x.v 1 2

@[leanto] def apply2 (f : Nat → Nat → Nat) (x : BiFunction) (y : Function) : Nat := f x.v y.v

@[leanto] def sumA (x : BigInteger) (u : Unit) (o : Object) (c : Codec) : Nat := x.v + u.v + o.v + c.v

@[leanto] def sumB (cs : Codecs) (r : Rt) (s : Supplier) (l : List) : Nat := cs.v + r.v + s.v + l.v

end Fixtures.JavaNames.Types
