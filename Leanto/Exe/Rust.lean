import Leanto.Cli
import Leanto.Lang.Rust

/-! `leanto-rs`: `leanto` with the Rust backend only (Leanto/Lang.lean). -/

unsafe def main (args : List String) : IO UInt32 := Leanto.Cli.main [Leanto.Langs.rs] args
