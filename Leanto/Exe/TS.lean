import Leanto.Cli
import Leanto.Lang.TS

/-! `leanto-ts`: `leanto` with the TypeScript backend only (Leanto/Lang.lean). -/

unsafe def main (args : List String) : IO UInt32 := Leanto.Cli.main [Leanto.Langs.ts] args
