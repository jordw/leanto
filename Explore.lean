import Lean
import Leanto
import Examples.Explore.PaxosMutant
import Examples.Explore.Raft

open Lean

/-! # `leanto-explore`: bounded exhaustive exploration of the example models

A separate executable from `leanto`, so that `lake exe leanto` in a host
project builds only leanto's compiler, not its example models (whose `Specs`
and `Examples` modules would clash with the host's own).

    leanto-explore <model> [--nodes N] [--proposers K] [--timeouts T]
                           [--depth D] [--max-states M] [--exact] [--json] <query>

    queries: explore | violates P | witness P | differ P Q | scenario EVENT...
             | list (models and properties)

The library is `Leanto.Explore` (Leanto/Explore/Core.lean), the models
`Examples.Explore.*`. The answer and trace go to stdout; the wall-clock time
and states/second go to stderr (so stdout can be snapshotted). -/

open Leanto.Explore Examples.Explore

def paxosConfig (opts : List (String × Nat)) : Paxos.Config :=
  let get k d := (opts.lookup k).getD d
  { nodes := get "nodes" 3, proposers := get "proposers" 2, timeouts := get "timeouts" 0 }

def raftConfig (opts : List (String × Nat)) : Raft.Config :=
  let get k d := (opts.lookup k).getD d
  { nodes := get "nodes" 3, timeouts := get "timeouts" 2, heartbeats := get "heartbeats" 0,
    requests := get "requests" 0, restarts := get "restarts" 0 }

def exploreModels (opts : List (String × Nat)) : List Packed :=
  let cfg := paxosConfig opts
  let rcfg := raftConfig opts
  [ .of (Paxos.model cfg) "single-decree Paxos (Examples.Paxos.step)" Paxos.properties,
    .of (Paxos.model cfg "paxos-own-value" PaxosMutant.stepOwnValue)
      "mutant: the proposer ignores values reported in promises" Paxos.properties,
    .of (Paxos.model cfg "paxos-ignore-promise" PaxosMutant.stepIgnorePromise)
      "mutant: acceptors accept ballots below their promise" Paxos.properties,
    .of (Raft.model rcfg) "Raft (Examples.Raft.step)" Raft.properties,
    .of (Raft.model rcfg "raft-forgetful-vote" Raft.stepForgetful)
      "mutant: a voter can vote twice in one term" Raft.properties ]

def modelName (p : Packed) : String := (p.name.splitOn " ").head!

def exploreUsage : String :=
  "usage: leanto-explore <model> [bounds] [--depth D] [--max-states M] [--exact] [--json] <query>
  bounds: paxos*: --nodes N (3) --proposers K (2) --timeouts T (0)
          raft*:  --nodes N (3) --timeouts T (2) --heartbeats H (0) --requests C (0) --restarts R (0)
  queries: explore | violates P | witness P | differ P Q | scenario EVENT... | list"

/-- Split `--flag N` options (anywhere) and `--json` from the query words. -/
partial def parseOpts : List String → Except String (List (String × Nat) × Bool × List String)
  | [] => .ok ([], false, [])
  | "--json" :: rest => do let (o, _, q) ← parseOpts rest; return (o, true, q)
  | "--exact" :: rest => do let (o, j, q) ← parseOpts rest; return (("exact", 1) :: o, j, q)
  | flag :: rest =>
    if flag.startsWith "--" then
      match rest with
      | v :: rest' => match v.toNat? with
        | some n => do let (o, j, q) ← parseOpts rest'; return ((flag.drop 2 |>.toString, n) :: o, j, q)
        | none => .error s!"{flag} needs a number, got {v}"
      | [] => .error s!"{flag} needs a number"
    else do let (o, j, q) ← parseOpts rest; return (o, j, flag :: q)

def parseQuery : List String → Except String Query
  | ["explore"] => .ok .explore
  | ["violates", p] => .ok (.violates p)
  | ["witness", p] => .ok (.witness p)
  | ["differ", p, q] => .ok (.differ p q)
  | "scenario" :: evs => .ok (.scenario evs)
  | _ => .error exploreUsage

def explore (args : List String) : IO UInt32 := do
  match args with
  | [] | ["list"] | ["--help"] =>
    IO.println exploreUsage
    for p in exploreModels [] do
      IO.println s!"\n{modelName p}: {p.description}"
      for (n, d) in p.properties do IO.println s!"  {n}: {d}"
    return if args.isEmpty then 2 else 0
  | name :: rest =>
    match parseOpts rest with
    | .error e => IO.eprintln e; return 2
    | .ok (opts, json, qargs) =>
    let some m := (exploreModels opts).find? (modelName · == name)
      | IO.eprintln s!"unknown model {name}; known: {", ".intercalate ((exploreModels []).map modelName)}"; return 2
    match parseQuery qargs with
    | .error e => IO.eprintln e; return 2
    | .ok q =>
    let lim : Limits := { maxDepth := (opts.lookup "depth").getD 1000, maxStates := (opts.lookup "max-states").getD 5000000,
                          exact := opts.lookup "exact" == some 1 }
    match ← m.run lim q with
    | .error e => IO.eprintln e; return 2
    | .ok r =>
      if json then IO.println r.toJson.compress else IO.print r.render
      IO.eprintln (timeLine r.stats)
      return 0

def main (args : List String) : IO UInt32 := explore args
