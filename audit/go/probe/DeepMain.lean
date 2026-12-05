import Probe.Deep
def main (args : List String) : IO Unit := do
  let n := args[1]!.toNat!
  match args[0]! with
  | "parity" => IO.println (Probe.Deep.parity n)
  | _ => IO.println (Probe.Deep.spineSize n)
