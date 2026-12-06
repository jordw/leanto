import Leanto.Cli
import Leanto.Lang.Python

/-! `leanto-py`: `leanto` with the Python backend only (Leanto/Lang.lean). -/

unsafe def main (args : List String) : IO UInt32 := Leanto.Cli.main [Leanto.Langs.py] args
