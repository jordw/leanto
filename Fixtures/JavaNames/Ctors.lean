import Leanto
import Std.Data.HashMap
import Fixtures.JavaNames.Types

/-! Constructors, enum constants and fields named like the JDK, runtime and
module types generated Java uses: in Java they are records nested in a
sealed interface, enum constants and record components, which hide a type
of the same simple name inside that body (docs/findings.md, 2026-12-05). -/

open Leanto

namespace Fixtures.JavaNames.Ctors

/-- A constructor named like another type of the module (record `Payment`
nested in `Response`, holding a module-level `Payment`). -/
@[leanto] structure Payment where
  cents : Nat

@[leanto] inductive Response where
  | payment (p : Payment)
  | refused (reason : String)

@[leanto] def describe : Response → String
  | .payment p => toString p.cents
  | .refused r => r

/-- A JSON-like value: every constructor named like a type its body uses. -/
@[leanto] inductive JVal where
  | bigInteger (n : Nat)
  | list (xs : List JVal)
  | optional (o : Option Nat)
  | map (m : Std.HashMap String Nat)
  | string (s : String)
  | stringBuilder (s : String)
  | long (xs : List UInt64)
  | boolean (xs : List Bool)
  | integer (cs : List Char)
  | character (c : Char)
  | math (n : Nat53)
  | object
  | rt (n : Nat)
  | unit (u : Unit)
  | result (r : Except String Nat)
  | pair (p : Nat × String)
  | codec (n : Nat)
  | codecs (n : Nat)
  /-- named like the class of `Fixtures.JavaNames.Types` -/
  | types (s : Fixtures.JavaNames.Types.String)
  | payment (p : Payment)
  deriving Inhabited

@[leanto] def jsize : JVal → Nat
  | .bigInteger n => n
  | .list xs => xs.length
  | .optional o => o.getD 0
  | .map m => m.size
  | .string s | .stringBuilder s => s.length
  | .long xs => xs.length
  | .boolean xs => xs.length
  | .integer cs => cs.length
  | .character c => c.toNat
  | .math n => n.val
  | .object => 0
  | .rt n | .codec n | .codecs n => n
  | .unit _ => 1
  | .result r => match r with | .ok n => n | .error _ => 0
  | .pair p => p.1
  | .types s => s.s.length
  | .payment p => p.cents

@[leanto] def mkString (s : String) : JVal := .string (s.push '!')

/-- Function-typed constructors (no codec). -/
@[leanto] inductive Fns where
  | function (f : Nat → Nat)
  | biFunction (f : Nat → Nat → Nat)
  | fn3 (f : Nat → Nat → Nat → Nat)
  | supplier (n : Nat)

@[leanto] def runFn (x : Nat) : Fns → Nat
  | .function f => f x
  | .biFunction f => f x x
  | .fn3 f => f x x x
  | .supplier n => n

/-- Enum constants named like the types its codec uses. -/
@[leanto] inductive Kind where
  | Codecs | Codec | String | Rt | BigInteger | List | Ctors | Types
  deriving BEq, Inhabited

@[leanto] def kindRank : Kind → Nat
  | .Codecs => 0 | .Codec => 1 | .String => 2 | .Rt => 3 | .BigInteger => 4 | .List => 5
  | .Ctors => 6 | .Types => 7

/-- Fields named like the types the record's codec uses, and like the module
classes (`Ctors`, `Types`). -/
@[leanto] structure Fields where
  String : String
  List : List Nat
  Codecs : Nat
  Codec : Nat
  Rt : Nat
  BigInteger : Nat
  Ctors : Nat
  Types : Fixtures.JavaNames.Types.String
  Kind : Kind

@[leanto] def fieldsSum (f : Fields) : Nat :=
  f.String.length + f.List.length + f.Codecs + f.Codec + f.Rt + f.BigInteger + f.Ctors +
    f.Types.s.length + kindRank f.Kind

/-- A field named like the record's static codec field. -/
@[leanto] structure Coded where
  CODEC : Nat
  name : String

@[leanto] def codedSum (c : Coded) : Nat := c.CODEC + c.name.length

end Fixtures.JavaNames.Ctors

namespace Fixtures.JavaNames.Ctors

/-- Types named like type parameters (`α` prints as `A`, `β` as `B`): a
method's or record's type parameter must not hide them. -/
@[leanto] structure A where
  x : Nat
@[leanto] structure B where
  y : Nat

@[leanto] def pick {α : Type} (a : A) (y : α) : α × Nat := (y, a.x)

@[leanto] structure Boxed (α β : Type) where
  first : α
  second : β
  a : A

@[leanto] def boxedSum {β : Type} (b : Boxed Nat β) (bb : B) : Nat := b.first + b.a.x + bb.y

/-- A generic union whose constructor is named like its type parameter (record `A`). -/
@[leanto] inductive Tagged (α : Type) where
  | a (v : α)
  | b (n : Nat)

@[leanto] def taggedN : Tagged String → Nat
  | .a v => v.length
  | .b n => n

end Fixtures.JavaNames.Ctors
