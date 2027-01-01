import Lean

/-! Safe generated-file writing, `.leanto-files` manifest tracking, and module path expansion. -/
open Lean

namespace Leanto.Cli

/-- The name of the file in `--out` that lists what the last run wrote. -/
def manifestName : String := ".leanto-files"

/-- A line of the manifest: a path, and after a tab the modules it was written for (none: the whole run). -/
def manifestEntry (line : String) : String × List String :=
  match line.splitOn "\t" with
  | p :: o :: _ => (p, (o.splitOn " ").filter (· != ""))
  | _ => (line, [])

/-- What the manifest in `out` lists. -/
def readManifest (out : System.FilePath) : IO (Array (String × List String)) := do
  let manifest := out / manifestName
  match ← try pure (some (← manifest.symlinkMetadata).type) catch | .noFileOrDirectory .. => pure none | e => throw e with
  | none => return #[]
  | some .file => return (← IO.FS.lines manifest).map manifestEntry
  | some _ => throw <| IO.userError s!"{manifest}: not a regular file (a symlink or a directory)"

/-- A plain relative path: components separated by `/`, none empty, `.` or
`..`, and no `\\` or `:` (Windows separators and drive letters), so it
cannot leave the directory it is joined to. -/
def safeRelative (p : String) : Bool :=
  !p.isEmpty && (p.splitOn "/").all fun c =>
    !c.isEmpty && c != "." && c != ".." && !c.any (fun ch => ch == '\\' || ch == ':' || ch == '\x00')

/-- The type of the entry at `p` itself (a symlink is `.symlink`, not what it
points to), or `none` if there is none. -/
def entryType? (p : System.FilePath) : IO (Option IO.FS.FileType) := do
  try return some (← p.symlinkMetadata).type
  catch | .noFileOrDirectory .. => return none
        | e => throw e

/-- `out / rel` if every directory between them is a real directory (not a
symlink): missing ones are created with `create`, else give `none`. Throws if
`rel` is not `safeRelative` or a directory on the way is not a directory. -/
def underOut (out : System.FilePath) (rel : String) (create : Bool) :
    IO (Option System.FilePath) := do
  unless safeRelative rel do
    throw <| IO.userError s!"{rel}: not a plain relative path inside {out}"
  let mut dir := out
  for part in (rel.splitOn "/").dropLast do
    dir := dir / part
    match ← entryType? dir with
    | some .dir => pure ()
    | none => if create then IO.FS.createDir dir else return none
    | some _ => throw <| IO.userError <|
        s!"{dir}: not a directory (a symlink or a file): leanto writes only inside {out}"
  return some (out / rel)

/-- A fresh temporary staging directory under `out` (never an existing
entry: `out` may be a user's directory). -/
partial def freshStageDir (out : System.FilePath) (pid : UInt32) (k : Nat := 0) :
    IO System.FilePath := do
  if k > 100 then throw <| IO.userError s!"{out}: could not create a staging directory"
  let d := out / s!".leanto-stage-{pid}-{k}"
  match ← entryType? d with
  | none =>
    try
      IO.FS.createDir d
      return d
    catch _ => freshStageDir out pid (k + 1)
  | some _ => freshStageDir out pid (k + 1)

/-- `o` among the modules of a line, which stay in the order that they have: the same whichever of two that run at once is first. -/
def withOwner (os : List String) (o : String) : List String :=
  if os.contains o then os else os.takeWhile (· < o) ++ o :: os.dropWhile (· < o)

/-- Write `files` into `out`, then the manifest. `.leanto-files` in `out` lists
what the previous run wrote: files it lists that this run does not write
are stale and removed. Files leanto did not write are never touched: a file
already at a path this run writes, that the manifest does not list and that
differs from what would be written, stops the run (every such path is named)
before anything is removed or written; so does a path that is not a regular
file. Nothing the manifest names that is not a regular file inside `out` is
removed (the manifest is a file in the user's tree, so it is not trusted).

Every new file is written into a staging directory under `out` first; only
when all of them (and the manifest) are written are they renamed over their
targets, and stale files are removed last. A failure while writing therefore
leaves `out` untouched (no stale file removed, no target half-written), and a
rename failure leaves every target it did replace complete and the old
manifest in place, which a rerun repairs.

With `owner` (a module), the files are that module's: what the manifest lists for
other modules stays, and a file of several modules (the runtime) is stale only
when none is left. -/
def writeOut (out : System.FilePath) (files : Array (String × String)) (owner : Option String := none) : IO Unit := do
  let paths := files.map (·.1)
  IO.FS.createDirAll out
  let manifest := out / manifestName
  let listed ← readManifest out
  let old := listed.map (·.1)
  -- another module's files, which stay
  let others : Array (String × List String) := match owner with
    | none => #[]
    | some o => listed.filterMap fun (p, os) =>
      let os := os.filter (· != o)
      if os.isEmpty then none else some (p, os)
  let line (p : String) : String :=
    -- the owner joins only the files this run writes; a preserved file
    -- keeps the modules it was written for (else owners accumulate and
    -- repeated/multi-model gens are not idempotent)
    -- (in the place that it had: the line stays as it is)
    let had := ((listed.find? (·.1 == p)).map (·.2)).getD []
    let os := if paths.contains p && owner.any had.contains then had else 
      let os := ((others.find? (·.1 == p)).map (·.2)).getD []
      if paths.contains p then owner.toList.foldl withOwner os else os
    if os.isEmpty then p else s!"{p}\t{" ".intercalate os}"
  -- Every target is checked before anything changes, so a refusal leaves `out`
  -- as it was (no stale file removed, no file half-written).
  let mut foreign : Array String := #[]
  for (path, contents) in files do
    let some file ← underOut out path (create := false) | continue
    match ← entryType? file with
    | none => pure ()
    | some .file =>
      if !old.contains path then
        if (← IO.FS.readBinFile file) != contents.toUTF8 then foreign := foreign.push file.toString
    | some _ => throw <| IO.userError <|
        s!"{file}: not a regular file (a symlink or a directory): leanto writes only inside {out}"
  unless foreign.isEmpty do
    throw <| IO.userError <| s!"{out}: nothing written: leanto would overwrite " ++
      s!"{foreign.size} file(s) it did not write ({manifestName} does not list them):\n  " ++
      "\n  ".intercalate foreign.toList ++
      "\nMove them out of the way (or delete them, if they are old generated files) and rerun."
  let stage ← freshStageDir out (← IO.Process.getPID)
  try
    -- Stage every file (and the manifest) before touching any target.
    let mut staged : Array (String × System.FilePath) := #[]
    for (path, contents) in files do
      let dst := stage / path
      if let some d := dst.parent then IO.FS.createDirAll d
      IO.FS.writeFile dst contents
      staged := staged.push (path, dst)
    let stagedManifest := stage / manifestName
    IO.FS.writeFile stagedManifest <| String.join <|
      ((paths ++ (others.map (·.1)).filter (!paths.contains ·)).qsort (· < ·)).toList.map (line · ++ "\n")
    -- Replace targets with whole files, then remove stale files (last).
    for (path, src) in staged do
      let some file ← underOut out path (create := true) | unreachable!
      match ← entryType? file with
      | none | some .file => IO.FS.rename src file
      | some _ => throw <| IO.userError <|
          s!"{file}: not a regular file (a symlink or a directory): leanto writes only inside {out}"
      if (← IO.getEnv "LEANTO_VERBOSE").isSome && (← IO.getEnv "LEANTO_VERBOSE") != some "0" then IO.println s!"wrote {file}"
    for p in old do
      if p.isEmpty || paths.contains p || others.any (·.1 == p) then continue
      try
        let some file ← underOut out p (create := false) | continue
        match ← entryType? file with
        | none => pure ()
        | some .file =>
          IO.FS.removeFile file
          if (← IO.getEnv "LEANTO_VERBOSE").isSome && (← IO.getEnv "LEANTO_VERBOSE") != some "0" then IO.println s!"removed {file}"
        | some _ => throw <| IO.userError s!"{file}: not a regular file (a symlink or a directory)"
      catch e => IO.eprintln s!"leanto: not removed: {e}"
    match ← entryType? manifest with
    | none | some .file => IO.FS.rename stagedManifest manifest
    | some _ => throw <| IO.userError s!"{manifest}: not a regular file (a symlink or a directory)"
    IO.FS.removeDirAll stage
  catch e =>
    (try IO.FS.removeDirAll stage catch _ => pure ())
    throw e

/-- A `check`/`summary` argument as a module name: `Specs`, `Specs.Money`,
and the path forms `Specs/`, `./Specs/Money.lean` all work. `none` if it is
not one (empty, or a component that is empty, `.` or `..`). -/
def moduleArg? (arg : String) : Option String := Id.run do
  let mut a := arg
  while a.startsWith "./" do a := (a.drop 2).toString
  while a.endsWith "/" do a := (a.dropEnd 1).toString
  if a.endsWith ".lean" then a := (a.dropEnd 5).toString
  let parts := a.splitOn "/" |>.flatMap (·.splitOn ".")
  if parts.any (·.isEmpty) then return none
  return some (".".intercalate parts)

/-- `Specs` names the module `Specs.lean` if it exists, plus every module in
the directory `Specs/`. -/
partial def expandModule (root : System.FilePath) (arg : String) : IO (Array Name) := do
  let some m := moduleArg? arg
    | throw <| IO.userError s!"{arg}: not a module name (Specs.Money) or a path to one (Specs/Money.lean)"
  let base : System.FilePath := root / (m.replace "." "/")
  let pre := base.toString ++ "/"
  let mut mods := #[]
  if ← (base.addExtension "lean").pathExists then mods := mods.push m.toName
  if ← base.isDir then
    let files ← base.walkDir
    for f in files.qsort (·.toString < ·.toString) do
      let rel := (f.withExtension "").toString
      if f.extension == some "lean" && rel.startsWith pre then
        mods := mods.push (m ++ "." ++ (rel.drop pre.length).toString.replace "/" ".").toName
  -- a module name that is no file under the root but is built (a batch runs in
  -- the dev package, whose root holds none of the sources): the module itself
  if mods.isEmpty && !(← base.isDir) then
    try
      if ← (← findOLean m.toName).pathExists then return #[m.toName]
    catch _ => pure ()
  -- an existing directory with no modules (proposals/ with none open) is empty
  if mods.isEmpty && !(← base.isDir) then throw <| IO.userError s!"no module or directory {arg} in {root}"
  return mods


end Leanto.Cli
