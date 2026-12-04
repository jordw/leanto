import Lean
import Examples.Explore.RaftKit

/-! # `leanto-kit`: assumption kits

Checks a model's safety properties under its declared environment fault set
(`Examples.RaftKit.Faults`), under stronger ones and under weakened ones
(docs/assumptions.md). Only Raft has a kit so far.

    leanto-kit raft list
    leanto-kit raft [bounds] [--depth D] [--max-states M] [--runs] report
    leanto-kit raft [bounds] [--allow F,..] [--forbid F,..] [--json] <query>

`report` prints, for each fault set, whether each safety property holds or
the length of the shortest run that breaks it, then which assumptions the
properties depend on (`--runs`: and those runs). A query (`violates P`,
`witness P`, `differ P Q`, `scenario EVENT...`, `explore`, as in
`leanto-explore`) runs under `Faults.spec` changed by `--allow` and
`--forbid`. Times go to stderr. -/

open Leanto.Explore Examples.RaftKit Examples.Explore

def usage : String :=
  "usage: leanto-kit raft list
       leanto-kit raft [bounds] [--depth D] [--max-states M (500000)] [--exact] [--runs] report
       leanto-kit raft [bounds] [--allow F,..] [--forbid F,..] [--json] <query>
  bounds: --nodes N (3) --timeouts T (2) --heartbeats H (0) --requests C (0) --restarts R (0)
  faults: " ++ ", ".intercalate (Fault.all.map Fault.name) ++ "
  queries: explore | violates P | witness P | differ P Q | scenario EVENT..."

structure Opts where
  nums : List (String × Nat) := []
  allow : List String := []
  forbid : List String := []
  json : Bool := false
  runs : Bool := false
  exact : Bool := false
  words : List String := []

partial def parse : List String → Opts → Except String Opts
  | [], o => .ok { o with words := o.words.reverse }
  | "--json" :: r, o => parse r { o with json := true }
  | "--runs" :: r, o => parse r { o with runs := true }
  | "--exact" :: r, o => parse r { o with exact := true }
  | "--allow" :: v :: r, o => parse r { o with allow := o.allow ++ v.splitOn "," }
  | "--forbid" :: v :: r, o => parse r { o with forbid := o.forbid ++ v.splitOn "," }
  | flag :: r, o =>
    if flag.startsWith "--" then
      match r with
      | v :: r' => match v.toNat? with
        | some n => parse r' { o with nums := (flag.drop 2 |>.toString, n) :: o.nums }
        | none => .error s!"{flag} needs a number, got {v}"
      | [] => .error s!"{flag} needs a value"
    else parse r { o with words := flag :: o.words }

def faultNamed (n : String) : Except String Fault :=
  match Fault.all.find? (·.name == n) with
  | some k => .ok k
  | none => .error s!"unknown fault {n}; known: {", ".intercalate (Fault.all.map Fault.name)}"

def parseQuery : List String → Except String Query
  | ["explore"] => .ok .explore
  | ["violates", p] => .ok (.violates p)
  | ["witness", p] => .ok (.witness p)
  | ["differ", p, q] => .ok (.differ p q)
  | "scenario" :: evs => .ok (.scenario evs)
  | _ => .error usage

def listKit : String := Id.run do
  let mut out := "Raft (Examples.RaftKit): the environment faults, and the declared set Faults.spec\n"
  for k in Fault.all do
    let mark := if Faults.spec.allows k then "allowed  " else "forbidden"
    out := out ++ s!"  {mark} {k.name}: absent means \"{k.assumption}\"\n"
  out := out ++ "\nproperties:\n"
  for (p, d) in RaftKit.properties do out := out ++ s!"  {p.name}: {d}\n"
  return out

def run (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] => IO.println usage; return if args.isEmpty then 2 else 0
  | ["raft", "list"] => IO.print listKit; return 0
  | "raft" :: rest =>
    let o ← match parse rest {} with
      | .ok o => pure o
      | .error e => IO.eprintln e; return 2
    let get k d := (o.nums.lookup k).getD d
    let cfg : RaftKit.Config :=
      { nodes := get "nodes" 3, timeouts := get "timeouts" 2, heartbeats := get "heartbeats" 0,
        requests := get "requests" 0, restarts := get "restarts" 0 }
    let lim : Limits := { maxDepth := get "depth" 1000, maxStates := get "max-states" 5000000, exact := o.exact }
    if o.words == ["report"] then
      -- a weakened network (misdelivery) has far more states: cap each search
      let lim := { lim with maxStates := get "max-states" 500000 }
      let t0 ← IO.monoMsNow
      IO.print (← RaftKit.report cfg lim o.runs)
      IO.eprintln s!"{(← IO.monoMsNow) - t0} ms"
      return 0
    let mut f := Faults.spec
    for n in o.allow do
      match faultNamed n with
      | .ok k => f := f.set k true
      | .error e => IO.eprintln e; return 2
    for n in o.forbid do
      match faultNamed n with
      | .ok k => f := f.set k false
      | .error e => IO.eprintln e; return 2
    let label := if f == Faults.spec then "Faults.spec"
      else s!"faults [{", ".intercalate f.names}]"
    let q ← match parseQuery o.words with
      | .ok q => pure q
      | .error e => IO.eprintln e; return 2
    match ← (Packed.of (RaftKit.model f cfg label) "" RaftKit.properties).run lim q with
    | .error e => IO.eprintln e; return 2
    | .ok r =>
      if o.json then IO.println r.toJson.compress else IO.print r.render
      IO.eprintln (timeLine r.stats)
      return 0
  | m :: _ => IO.eprintln s!"no kit for {m}; known: raft"; return 2

def main (args : List String) : IO UInt32 := run args
