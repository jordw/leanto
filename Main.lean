import Leanto.Cli
import Leanto.Lang.TS
import Leanto.Lang.Ruby
import Leanto.Lang.Python
import Leanto.Lang.Go
import Leanto.Lang.Java
import Leanto.Lang.Rust

/-! `leanto`: the command line (Leanto/Cli.lean) with every language. -/

open Leanto.Langs in
unsafe def main (args : List String) : IO UInt32 :=
  Leanto.Cli.main [ts, rb, py, go, java, rs] args
