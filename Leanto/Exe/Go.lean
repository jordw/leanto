import Leanto.Cli
import Leanto.Lang.Go

/-! `leanto-go`: `leanto` with the Go backend only (Leanto/Lang.lean). -/

unsafe def main (args : List String) : IO UInt32 := Leanto.Cli.main [Leanto.Langs.go] args
