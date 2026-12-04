import Leanto.Explore
import Examples.Explore.PaxosMutant
import Examples.Explore.Raft

/-! # `leanto-explore`: the example models, compiled

The models in `Examples.Explore.*` are tagged `@[leanto_explore]`, so
`leanto explore Examples.Explore.Paxos paxos ...` runs them too, through
Lean's interpreter. This executable is the same command line compiled
(`Leanto.Explore.Cli`), as a host project would build for a big model:
compiled code explores about 30 times faster.

    leanto-explore <model> [--nodes N] [--proposers K] [--timeouts T] ...
                           [--depth D] [--max-states M] [--timeout S] [--exact] [--json] [query]

It is a separate executable from `leanto`, so that `lake exe leanto` in a
host project builds only leanto's compiler, not its example models (whose
`Specs` and `Examples` modules would clash with the host's own). -/

def main (args : List String) : IO UInt32 :=
  Leanto.Explore.Cli.main "leanto-explore" leanto_explore_models% args
