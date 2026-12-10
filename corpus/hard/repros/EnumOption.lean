import Leanto

/-! Repro: an Option of a payload-free enum, built from a name, inside a structure. -/

namespace EnumOption

inductive C where
  | a
  | b
  deriving DecidableEq, Repr

def C.ofName : String → Option C
  | "a" => some .a
  | "b" => some .b
  | _ => none

structure Line where
  tc : C
  deriving Repr

@[leanto] def mkLine (s : String) : Option Line := (C.ofName s).map fun c => { tc := c }

end EnumOption
