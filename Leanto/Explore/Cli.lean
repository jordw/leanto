import Leanto.Explore.Spec

/-!
# The explorer's command line

Shared by `leanto explore` (which imports your module and evaluates its
`@[leanto_explore]` entries) and by a compiled explorer of your own, which
is faster on big models:

```lean
import Leanto.Explore
import MyProject.Models
def main (args : List String) : IO UInt32 :=
  Leanto.Explore.Cli.main "my-explore" leanto_explore_models% args
```

    <model> [--<bound> N]... [--depth D] [--max-states M] [--timeout S]
            [--exact] [--no-symmetry] [--json] [query]

The answer and trace go to stdout; the wall-clock time and states/second go
to stderr (so stdout can be snapshotted). The exit code is 1 when `check`
finds a failure, 2 on a usage error, 0 otherwise.
-/

namespace Leanto.Explore.Cli

def queries : String :=
  "check (the default: every invariant holds, every reachable property is reached)
           | violates P | witness P | differ P Q | scenario ACTION... | explore | list"

def usage (prog : String) : String :=
  s!"usage: {prog} <model> [--<bound> N]... [--depth D] [--max-states M] [--timeout SECONDS]
                [--exact] [--no-symmetry] [--json] [query]
  query: {queries}"

/-- Options are `--flag N` (anywhere), `--exact` and `--json`; the rest are
the query's words. -/
partial def parseOpts : List String → Except String (List (String × Nat) × Bool × List String)
  | [] => .ok ([], false, [])
  | "--json" :: rest => do let (o, _, q) ← parseOpts rest; return (o, true, q)
  | "--exact" :: rest => do let (o, j, q) ← parseOpts rest; return (("exact", 1) :: o, j, q)
  | "--no-symmetry" :: rest => do let (o, j, q) ← parseOpts rest; return (("no-symmetry", 1) :: o, j, q)
  | flag :: rest =>
    if flag.startsWith "--" then
      match rest with
      | v :: rest' => match v.toNat? with
        | some n => do let (o, j, q) ← parseOpts rest'; return ((flag.drop 2 |>.toString, n) :: o, j, q)
        | none => .error s!"{flag} needs a number, got {v}"
      | [] => .error s!"{flag} needs a number"
    else do let (o, j, q) ← parseOpts rest; return (o, j, flag :: q)

def parseQuery : List String → Except String Query
  | [] | ["check"] => .ok .check
  | ["explore"] => .ok .explore
  | ["violates", p] => .ok (.violates p)
  | ["witness", p] => .ok (.witness p)
  | ["differ", p, q] => .ok (.differ p q)
  | "scenario" :: evs => .ok (.scenario evs)
  | ws => .error s!"unknown query: {" ".intercalate ws}\nqueries: {queries}"

def limitFlags : List String := ["depth", "max-states", "timeout", "exact", "no-symmetry"]

/-- Does `e` answer to `name`: its model name, its declaration, or the
declaration's last component? -/
def ModelEntry.answers (e : ModelEntry) (name : String) : Bool :=
  e.name == name || e.decl == name || (e.decl.splitOn ".").getLast? == some name

/-- The models, their bounds and properties. -/
def list (entries : List ModelEntry) : String := Id.run do
  let mut out := ""
  for e in entries do
    let p := e.build fun _ => none
    let desc := (e.description.splitOn "\n").head!.trimAscii.toString
    out := out ++ s!"\n{p.name} ({e.decl}){if desc.isEmpty then "" else ": " ++ desc}\n"
    for b in e.params do
      out := out ++ s!"  --{b.name} N  ({b.default}){if b.doc.isEmpty then "" else " " ++ b.doc}\n"
    for (n, k, d) in p.properties do
      out := out ++ s!"  {k.name} {n}{if d.isEmpty then "" else ": " ++ d}\n"
  return out

/-- Run `<model> [options] [query]` against `entries`. -/
def run (prog : String) (entries : List ModelEntry) (args : List String) : IO UInt32 := do
  match args with
  | [] | ["list"] | ["--help"] =>
    IO.println (usage prog)
    IO.print (list entries)
    return if args.isEmpty then 2 else 0
  | name :: rest =>
    let some e := entries.find? (ModelEntry.answers · name)
      | IO.eprintln s!"unknown model {name}; known: {", ".intercalate (entries.map (·.name))}"; return 2
    match parseOpts rest with
    | .error err => IO.eprintln err; return 2
    | .ok (opts, json, qargs) =>
    let bounds := e.params.map (·.name)
    if let some (f, _) := opts.find? fun (f, _) => !bounds.contains f && !limitFlags.contains f then
      IO.eprintln s!"unknown option --{f} for {name}; its bounds: {if bounds.isEmpty then "none" else
        ", ".intercalate (bounds.map ("--" ++ ·))}; limits: --depth, --max-states, --timeout, --exact, --no-symmetry"
      return 2
    match parseQuery qargs with
    | .error err => IO.eprintln err; return 2
    | .ok q =>
    let p := e.build (opts.lookup ·)
    let label := if e.params.isEmpty then p.name else
      p.name ++ " (" ++ ", ".intercalate (e.params.map fun b => s!"{b.name} {(opts.lookup b.name).getD b.default}") ++ ")"
    let lim : Limits := { maxDepth := (opts.lookup "depth").getD 1000, maxStates := (opts.lookup "max-states").getD 5000000,
                          exact := opts.lookup "exact" == some 1, noSymmetry := opts.lookup "no-symmetry" == some 1, timeoutMs := 1000 * (opts.lookup "timeout").getD 0 }
    match ← p.run lim q with
    | .error err => IO.eprintln err; return 2
    | .ok r =>
      let r := { r with model := label }
      if json then IO.println r.toJson.compress else IO.print r.render
      IO.eprintln (timeLine r.stats)
      return match q with
        | .check => if r.found then 1 else 0
        | _ => 0

/-- `main` for a compiled explorer over `entries` (usually `leanto_explore_models%`). -/
def main (prog : String) (entries : List ModelEntry) (args : List String) : IO UInt32 := run prog entries args

end Leanto.Explore.Cli
