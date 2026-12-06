import Leanto.Cli
import Leanto.Lang.Ruby

/-! `leanto-rb`: `leanto` with the Ruby backend only (Leanto/Lang.lean). -/

unsafe def main (args : List String) : IO UInt32 := Leanto.Cli.main [Leanto.Langs.rb] args
