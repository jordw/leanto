import Leanto

/-! Java only (bin/test generates and compiles it on its own): types named
like type parameters (`α` prints as `A`, `β` as `B`), which a method's or
record's own type parameter must not hide (audit/java/REPORT.md, N3).
TypeScript has the same shadowing (`pick<A>(a2: A, …)`) and is not fixed
yet, so this is not part of `Fixtures`. -/

namespace Fixtures.JavaTypeVars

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

end Fixtures.JavaTypeVars
