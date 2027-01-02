import Leanto.Cli.Gen.Target
import Leanto.Cli.SameCode
import Leanto.ContractText

/-! `leanto gen` and the files on disk: those of the models that a module uses must be what gen writes for them, and its own are
written, or compared (`leanto verify`), only when every target is proved. -/
namespace Leanto.Cli.Gen
open Lean System

/-- A step of gen: what it gives, or the exit code, once it has said why. -/
abbrev Step := ExceptT UInt32 IO

/-- Error text for users: no internal names (`Nat.brecOn✝`, `casesOn`,
matcher internals) -- say the construct in the user's terms instead. -/
def userError (s : String) : String :=
  s.replace "brecOn✝" "recursion"
   |>.replace "WellFounded.fix" "recursion"
   |>.replace "_unsafeDbg_" "the dump"
   |>.replace "✝" ""
   |>.replace "casesOn" "match"
   -- (what Lean says to do about it nobody can, of gen)
   |>.replace "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information"
     "it goes too deep for Lean to follow, in expressions inside one another or in a large number that is taken apart: make parts of it functions of their own"

def refuse {α : Type} (mod : Name) (why : String) : Step α := do IO.eprintln s!"error: {mod}: {why}"; throw 1
/-- What `x` gives, or `other` if it can't be read. (A `try` in a `Step` catches the step's own refusals, not what `IO` throws.) -/
def readOr {α : Type} (x : IO α) (other : α) : Step α := ExceptT.lift (try x catch _ => pure other)
/-- What `x` gives, or its error as gen's; `at_` is said first. -/
def orRefuse {α : Type} (mod : Name) (x : IO (Except String α)) (at_ : String := "") : Step α := do
  match ← x with
  | .ok a => return a
  | .error e => refuse mod (at_ ++ userError e)

/-- A path's one spelling, for comparing two: absolute, each link followed where it stands
(a dangling one too: its target may be what gen is about to write), `.` dropped and `..`
taken from the directory reached so far, as the OS does; on a case-insensitive file system
(macOS by default) in lower case, a guess that errs towards refusing. -/
partial def samePath (p : String) : IO String := do
  let cwd ← IO.currentDir
  let comps (s : String) : List String := (s.splitOn "/").filter (· != "")
  -- `done`: the resolved directories so far; `todo`: what is left; `hops`: links followed
  let rec go (done : List String) (todo : List String) (hops : Nat) : IO (List String) := do
    match todo with
    | [] => return done
    | "." :: r => go done r hops
    | ".." :: r => go done.dropLast r hops
    | c :: r =>
      let here : System.FilePath := "/" ++ "/".intercalate (done ++ [c])
      let link ← try pure ((← here.symlinkMetadata).type == .symlink) catch _ => pure false
      if !link || hops > 40 then go (done ++ [c]) r hops else
      let out ← IO.Process.output { cmd := "readlink", args := #[here.toString] }
      let target := String.ofList (out.stdout.toList.reverse.dropWhile (· == (Char.ofNat 10))).reverse
      if out.exitCode != 0 || target.isEmpty then go (done ++ [c]) r hops
      else if target.startsWith "/" then go [] (comps target ++ r) (hops + 1)
      else go done (comps target ++ r) (hops + 1)
  let start := if p.startsWith "/" then comps p else comps cwd.toString ++ comps p
  let s := "/" ++ "/".intercalate (← go [] start 0)
  return if System.Platform.isOSX then s.toLower else s

/-- Every model that these reach, directly or through another, once. A stale file anywhere in the chain would leave the proof about
code that is not on disk. -/
partial def closure (builds : List DepBuild) : List DepBuild := go builds []
where go : List DepBuild → List DepBuild → List DepBuild
  | [], seen => seen
  | b :: rest, seen => if seen.any (·.module == b.module) then go rest seen else go (rest ++ b.subs) (seen ++ [b])

/-- The proof of `mod` covers the code of the models it uses, and its file refers to theirs instead of repeating it: that is sound only
if the file in `--out` is what this run generates for each. -/
def checkDepCode (targets : List (Target × FilePath)) (mod : Name) (builds : List DepBuild) : Step Unit := do
  for b in builds do
    for ((t, out), r) in targets.zip b.results do
      let some (path, text) := r.files.head? | continue
      let f := out / path
      let disk ← readOr (IO.FS.readFile f) ""
      if SameCode.key t.code disk != SameCode.key t.code text then
        let on := s!"depends on {b.module} ({Leanto.modelWhy b.module b.model}), but {f}"
        if disk.isEmpty && !(← f.pathExists) then
          refuse mod s!"{on} is missing: generate {b.module} into {out} first (same --out, same options)"
        refuse mod s!"{on} differs from what this leanto generates for {b.module}: regenerate {b.module} into {out} (same --out, same options)"

/-- A dependency's other files (a signature, a package's `__init__.py`): this gen writes them too, or they are as it would. `results`:
the module's own files, by target. -/
def checkDepFiles (targets : List (Target × FilePath)) (mod : Name) (builds : List DepBuild) (results : List Files) : Step Unit := do
  for b in builds do
    for (((t, out), r), mine) in (targets.zip b.results).zip results do
      for (path, text) in r.files.drop 1 do
        if mine.any (·.1 == path) then continue
        let disk ← readOr (IO.FS.readFile (out / path)) "(missing)"
        if SameCode.key t.code disk != SameCode.key t.code text then
          refuse mod s!"depends on {b.module} ({Leanto.modelWhy b.module b.model}), but {out / path} is missing or differs from what this leanto generates for {b.module}: regenerate {b.module} into {out} (same --out, same options)"

/-- The files by directory. Targets that share an `--out` are written at once: one after another, each would take the files of the one
before (the same owner, not on its own list) for stale, and delete them. -/
def byDirectory (targets : List (Target × FilePath)) (o : Opts) (mod : Name) (results : List Files) : Step (Array (FilePath × Files)) := do
  let mut dirs : Array (FilePath × Files) := #[]
  for ((t, out), files) in targets.zip results do
    let files ← orRefuse mod (t.shared o mod out files)
    let some i := dirs.findIdx? (·.1 == out) | dirs := dirs.push (out, files)
    let mut all := dirs[i]!.2
    for (path, text) in files do
      match all.lookup path with
      | none => all := all ++ [(path, text)]
      | some kept => if kept != text then
          refuse mod s!"targets writing to {out} disagree on {path} (the same file with different contents); give them different --out directories"
    dirs := dirs.set! i (out, all)
  return dirs

/-- The schema is written last: a path that is one of the generated files, or a manifest, would replace it (the same file by another
spelling, a `..` or a link, too). -/
def checkSchemaPath (mod : Name) (schema : String) (dirs : Array (FilePath × Files)) : Step Unit := do
  let s ← samePath schema
  for (out, files) in dirs do
    for p in files.map (·.1) ++ [Leanto.Cli.manifestName] do
      if s == (← samePath (out / p).toString) then
        refuse mod s!"--emit-schema {schema} is {out / p}, which gen writes: give the schema a path of its own"

/-- `leanto verify`: the files on disk are these, to the byte, and there are no others of the module's. `schema`: its path and text. -/
def compareFiles (mod : Name) (dirs : Array (FilePath × Files)) (schema : Option (String × String)) : Step Unit := do
  let mut bad := 0
  let mut contracts := 0
  for (out, files) in dirs do
    for (path, text) in files do
      let f := out / path
      let why ← readOr (do return if (← IO.FS.readBinFile f) == text.toUTF8 then none else some "isn't what was proved") (some "can't be read")
      if let some why := why then
        bad := bad + 1; IO.eprintln s!"error: {mod}: {f} {why}"
        let there ← readOr (IO.FS.readFile f) ""
        if Contract.contractBlocks there != Contract.contractBlocks text then contracts := contracts + 1
    -- what an earlier gen of the module left there is no part of what was proved
    for (p, owners) in ← Leanto.Cli.readManifest out do
      if owners.contains mod.toString && !files.any (·.1 == p) then
        bad := bad + 1; IO.eprintln s!"error: {mod}: {out / p} is listed as generated from it, and isn't"
  if let some (f, text) := schema then
    unless (← readOr (IO.FS.readBinFile f) .empty) == text.toUTF8 do
      bad := bad + 1; IO.eprintln s!"error: {mod}: the schema {f} isn't the one of what was proved"
  if bad != 0 then
    if contracts != 0 then
      IO.eprintln s!"note: the specs in the comments of {contracts} of them are others too: they come from `--proofs <Modules…>`, which `verify` has to be given as `gen` was (`bin/logic gen` gives it each model's Spec and Proof)"
    IO.eprintln s!"leanto verify: {mod}: {bad} file(s) differ; nothing was written. Generate again with the same options, or find out who changed them"
    throw 1

def writeFiles (mod : Name) (dirs : Array (FilePath × Files)) : Step Unit := do
  for (out, files) in dirs do
    -- a refusal (a file leanto did not write at a generated path, a target that is not a regular file) is the user's to act on
    orRefuse mod do
      try Leanto.Cli.writeOut out files.toArray (owner := mod.toString); return .ok ()
      catch e => return .error e.toString

/-- Where `leanto models` has several models generated at once, one at a time reads and writes what their folders share: it names the file that
they wait for. -/
def oneAtATime (x : Step α) : Step α := ExceptT.mk do
  let some f ← IO.getEnv "LEANTO_OUT_LOCK" | x.run
  let h ← IO.FS.Handle.mk f .append
  h.lock
  try x.run finally h.unlock

def writeSchema (mod : Name) (dirs : Array (FilePath × Files)) (schema text : String) : Step Unit := do
  let f : FilePath := schema
  -- `checkSchemaPath` once more, by the file system itself, now that every generated file exists
  if ← f.pathExists then
    let real ← IO.FS.realPath f
    for (out, files) in dirs do
      for (p, _) in files do
        if real == (← readOr (IO.FS.realPath (out / p)) "") then
          refuse mod s!"--emit-schema {schema} is {out / p}, which gen wrote: give the schema a path of its own (the schema was not written)"
  orRefuse mod (at_ := s!"cannot write the schema to {schema}: ") do
    try
      if let some parent := f.parent then IO.FS.createDirAll parent
      IO.FS.writeFile f text; return .ok ()
    catch e => return .error e.toString

end Leanto.Cli.Gen
