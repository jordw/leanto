import Leanto.Scaffold

/-! `leanto-init`: `leanto init` alone, with no backend, so that init.sh
builds only it before the host's language is known (Leanto/Scaffold.lean). -/

def main (args : List String) : IO UInt32 :=
  Leanto.Scaffold.main (if args.head? == some "init" then args.tail else args)
