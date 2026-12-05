import Leanto.Explore
import Shop.Stock

/-! `lake exe shop-explore <model> ...`: the host's models compiled, for
models too big for `lake exe leanto explore` (which runs them in Lean's
interpreter). Same command line, same output. -/

def main (args : List String) : IO UInt32 :=
  Leanto.Explore.Cli.main "shop-explore" leanto_explore_models% args
