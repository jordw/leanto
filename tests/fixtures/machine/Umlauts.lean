import Leanto
namespace Machine.Umlauts
structure Maß where
  größe : Nat
inductive Élan where | über (n : Nat) | sonst
inductive «Цвет» where | «красный» | «青»
@[leanto] def messen (m : Maß) (é : Élan) : Nat := match é with | .über n => m.größe + n | .sonst => 0
@[leanto] def farbe (n : Nat) : «Цвет» := if n == 0 then .«красный» else .«青»
end Machine.Umlauts
