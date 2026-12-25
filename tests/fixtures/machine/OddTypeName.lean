import Leanto
/-! A type whose name no language but Lean takes: gen refuses it, and says what to rename (tests/genout/odd-names.sh). -/
structure «Odd Name» where
  items : List Nat
@[leanto] def count (o : «Odd Name») : Nat := o.items.length
