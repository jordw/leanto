import Leanto.Cli
import Leanto.Lang.Java

/-! `leanto-java`: `leanto` with the Java backend only (Leanto/Lang.lean). -/

unsafe def main (args : List String) : IO UInt32 := Leanto.Cli.main [Leanto.Langs.java] args
