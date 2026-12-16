import Lean
import Leanto.IR
import Leanto.Transcribe
import Leanto.Validate

/-!
# A cache of link-1 verdicts, for the end-to-end measurement only

`leanto gen --validate` proves each exported function's transcription equal to
its source (Leanto/Validate.lean), and that is where the time of
tests/e2e/coverage.sh goes (docs/end-to-end.md, "Measuring it fast"). This
file keeps each function's verdict on disk, keyed by a digest of everything the
verdict depends on, so a rerun proves again only what changed.

**The cache serves the measurement only.** It is consulted by
`gen --e2e-count <dir>` (Leanto/Cli.lean), which writes no generated code, so no
label a backend prints ever comes from it: `gen --validate` alone proves
everything every time.

A stale hit would be a false proof claim, so the key over-invalidates. It is the
SHA-256 of:

* the toolchain (Lean's version and commit);
* the validator's own code: the source of Leanto/Validate.lean, of this file,
  and of every `Leanto.*` module they import, transitively (so Denote.lean and
  Transcribe.lean, whose edits change what a proof means);
* the library: the `.olean` bytes of every imported module that is not the
  toolchain's (`Init`, `Std`, `Lean`, `Lake`) and not a user module (`Fixtures`,
  `Examples`), hint lemmas (Correctness/Validate/Hints.lean) and the `Leanto`
  runtime library included;
* the user modules' theorems and instances (a `@[simp]` lemma changes what
  `simp_all` does), by name and statement;
* the module's type declarations (printed into the denotation proofs);
* for the function itself and each function it calls, transitively (and its
  Lean mutual block): its printed transcription, its fold lemma, and, for each
  constant its Lean source definition uses, transitively, in a user module, a
  digest of the constant's statement and body.

What it does not track: syntax extensions (a `macro`, `notation`) declared in a
user module. And a proof sees the lemmas of every function proved before it in
the module (`Validate.verdictsOf`), not only its callees': the key names the
callees. `tests/e2e/agree.sh` compares the cached count with the uncached one
on modules, which is the check of that.
-/

namespace Leanto.E2eCache

open Lean

/-! ## SHA-256 -/

def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def hex32 (x : UInt32) : String :=
  let digits := "0123456789abcdef".toList
  String.ofList ((List.range 8).map fun i => digits[((x >>> (28 - 4 * i.toUInt32)) &&& 0xf).toNat]!)

/-- The SHA-256 digest of `data`, in lower-case hexadecimal. -/
def sha256 (data : ByteArray) : String := Id.run do
  let len := data.size
  let mut msg := data.push 0x80
  let padLen := (55 + 64 - len % 64) % 64
  for _ in [0:padLen] do msg := msg.push 0
  let bits : UInt64 := len.toUInt64 * 8
  for i in [0:8] do msg := msg.push ((bits >>> (8 * (7 - i)).toUInt64).toUInt8)
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  let mut w : Array UInt32 := Array.replicate 64 0
  for blk in [0:msg.size / 64] do
    for t in [0:16] do
      let o := blk * 64 + t * 4
      w := w.set! t ((msg.get! o).toUInt32 <<< 24 ||| (msg.get! (o + 1)).toUInt32 <<< 16 |||
        (msg.get! (o + 2)).toUInt32 <<< 8 ||| (msg.get! (o + 3)).toUInt32)
    for t in [16:64] do
      let a := w[t - 15]!
      let b := w[t - 2]!
      let s0 := rotr a 7 ^^^ rotr a 18 ^^^ (a >>> 3)
      let s1 := rotr b 17 ^^^ rotr b 19 ^^^ (b >>> 10)
      w := w.set! t (w[t - 16]! + s0 + w[t - 7]! + s1)
    let mut a := h[0]!
    let mut b := h[1]!
    let mut c := h[2]!
    let mut d := h[3]!
    let mut e := h[4]!
    let mut f := h[5]!
    let mut g := h[6]!
    let mut hh := h[7]!
    for t in [0:64] do
      let t1 := hh + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ ((~~~e) &&& g)) +
        sha256K[t]! + w[t]!
      let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
      hh := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
    h := #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]
  return String.join (h.toList.map hex32)

def sha256Str (s : String) : String := sha256 s.toUTF8

/-! ## Digests of Lean declarations -/

/-- A structural digest of an expression: its nodes, shared subterms numbered
once, so the cost is the size of the DAG. -/
partial def exprDigest (e : Expr) : String :=
  let (_, (_, buf)) := (go e).run ({}, "")
  sha256Str buf
where
  go (e : Expr) : StateM (Std.HashMap Expr Nat × String) Nat := do
    if let some i := (← get).1[e]? then return i
    let line ← match e with
      | .bvar i => pure s!"b{i}"
      | .fvar i => pure s!"v{i.name}"
      | .mvar i => pure s!"m{i.name}"
      | .sort l => pure s!"s{l}"
      | .const n ls => pure s!"c{n}.{ls}"
      | .app f a => do let f ← go f; let a ← go a; pure s!"a{f} {a}"
      | .lam n t b bi => do let t ← go t; let b ← go b; pure s!"l{n} {repr bi} {t} {b}"
      | .forallE n t b bi => do let t ← go t; let b ← go b; pure s!"p{n} {repr bi} {t} {b}"
      | .letE n t v b _ => do let t ← go t; let v ← go v; let b ← go b; pure s!"t{n} {t} {v} {b}"
      | .lit (.natVal n) => pure s!"n{n}"
      | .lit (.strVal s) => pure s!"S{s.quote}"
      | .mdata _ e => do let e ← go e; pure s!"d{e}"
      | .proj s i e => do let e ← go e; pure s!"j{s}.{i} {e}"
    let (m, buf) ← get
    let id := m.size
    set (m.insert e id, buf ++ s!"{id}={line}\n")
    return id

/-- What a constant says and, but for a theorem, how it is defined. -/
def constDigest (env : Environment) (ci : ConstantInfo) : String :=
  let kind := match ci with
    | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo i => s!"inductive {i.ctors} {i.numParams} {i.isRec}"
    | .ctorInfo c => s!"ctor {c.induct} {c.cidx} {c.numParams} {c.numFields}"
    | .recInfo _ => "rec"
  let body := match ci with
    | .defnInfo d => exprDigest d.value ++ s!" {repr d.safety}"
    | .opaqueInfo d => exprDigest d.value
    | _ => ""
  let red := reprStr (getReducibilityStatusCore env ci.name)
  s!"{ci.name} {kind} {red} {exprDigest ci.type} {body}"

/-- The constants `ci` mentions: in its statement, its body, and (an inductive
type) its constructors. -/
def usedOf (ci : ConstantInfo) : Array Name :=
  let a := ci.type.getUsedConstants ++ (match ci with
    | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .inductInfo i => i.ctors.toArray
    | .ctorInfo c => #[c.induct]
    | _ => #[])
  a

/-- Where a constant is declared, for the closure: a user module (hashed
here), the toolchain (named only) or the library (named only; its modules are
hashed whole). -/
inductive Home | user | other
  deriving BEq

def toolchainRoots : List String := ["Init", "Std", "Lean", "Lake"]
def userRoots : List String := ["Fixtures", "Examples"]

def rootOf (n : Name) : String := n.getRoot.toString

def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

/-- The digests of the user-module constants `f`'s source reaches, by name,
sorted: its statement and body, and those of everything it uses in a user
module, transitively. -/
partial def sourceDigests (env : Environment) (memo : IO.Ref (Std.HashMap Name String))
    (f : Name) : IO (Array (Name × String)) := do
  let mut seen : Std.HashSet Name := {}
  let mut todo : List Name := [f]
  let mut out : Array (Name × String) := #[]
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := env.find? c | continue
      let some m := moduleOf env c | continue
      unless userRoots.contains (rootOf m) do continue
      let d ← match (← memo.get)[c]? with
        | some d => pure d
        | none => do
          let d := constDigest env ci
          memo.modify (·.insert c d)
          pure d
      out := out.push (c, d)
      todo := (usedOf ci).toList ++ todo
  return out.qsort (fun a b => a.1.toString < b.1.toString)

/-! ## Fingerprints shared by every function of a run -/

/-- The directory that holds `Leanto/` and `Correctness/`: `LEANTO_E2E_SRC_ROOT`,
else the working directory or its parent. -/
def sourceRoot : IO (Option System.FilePath) := do
  if let some r ← IO.getEnv "LEANTO_E2E_SRC_ROOT" then return some r
  for c in [".", ".."] do
    if ← System.FilePath.pathExists (System.FilePath.mk c / "Leanto" / "Validate.lean") then
      return some (System.FilePath.mk c)
  return none

/-- The sources of the validator: `Leanto/Validate.lean`, this file, and what
they import under `Leanto`, transitively; one digest. `none` if one is missing
(the cache is then off). -/
partial def validatorFingerprint : IO (Option String) := do
  let some root ← sourceRoot | return none
  let mut seen : Std.HashSet String := {}
  let mut todo : List String := ["Leanto.Validate", "Leanto.E2eCache"]
  let mut acc := ""
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | m :: rest =>
      todo := rest
      if seen.contains m then continue
      seen := seen.insert m
      let path := root / (m.replace "." "/" ++ ".lean")
      unless ← path.pathExists do return none
      let text ← IO.FS.readFile path
      acc := acc ++ s!"{m} {sha256Str text}\n"
      for l in text.splitOn "\n" do
        if l.startsWith "import Leanto" then
          todo := (l.drop 7).trimAscii.toString :: todo
  return some (sha256Str acc)

/-- The digest of every imported module that is neither the toolchain's nor a
user module: the bytes of its `.olean`. Hashing them takes seconds, so a file
whose size and modification time are those of its entry in `<dir>/oleans.tsv`
keeps that entry's digest (a changed file is a new file to the build system:
the stamp is a cache of this one digest, and any difference rehashes). -/
def libraryFingerprint (dir : System.FilePath) (env : Environment) : IO String := do
  let stampFile := dir / "oleans.tsv"
  let mut stamps : Std.HashMap String String := {}
  if ← stampFile.pathExists then
    for l in (← IO.FS.readFile stampFile).splitOn "\n" do
      match l.splitOn "\t" with
      | [p, st, d] => stamps := stamps.insert (p ++ "\t" ++ st) d
      | _ => pure ()
  let mut acc := ""
  let mut out := ""
  let names := env.header.moduleNames.qsort (fun a b => a.toString < b.toString)
  for m in names do
    let r := rootOf m
    if toolchainRoots.contains r || userRoots.contains r then continue
    let path ← findOLean m
    let md ← path.metadata
    let st := s!"{md.byteSize} {md.modified.sec} {md.modified.nsec}"
    let k := path.toString ++ "\t" ++ st
    let d ← match stamps[k]? with
      | some d => pure d
      | none => do pure (sha256 (← IO.FS.readBinFile path))
    out := out ++ s!"{path}\t{st}\t{d}\n"
    acc := acc ++ s!"{m} {d}\n"
  IO.FS.createDirAll dir
  let tmp := dir / s!"oleans.tsv.{← IO.monoNanosNow}.tmp"
  IO.FS.writeFile tmp out
  IO.FS.rename tmp stampFile
  return sha256Str acc

/-- The theorems and instances of the user modules, by name and statement: what
`simp_all`, `omega` and `decide` may use that no function's source mentions. -/
def userLemmaFingerprint (env : Environment) : String := Id.run do
  let mut rows : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some m := moduleOf env n | continue
    unless userRoots.contains (rootOf m) do continue
    if ci.isTheorem || Meta.isInstanceCore env n then
      rows := rows.push s!"{n} {exprDigest ci.type}"
  return sha256Str ("\n".intercalate (rows.qsort (· < ·)).toList)

structure Fingerprints where
  /-- toolchain, validator, library, user lemmas, types: one digest -/
  base : String
  /-- the memo of constant digests -/
  memo : IO.Ref (Std.HashMap Name String)

def fingerprints (dir : System.FilePath) (env : Environment) (types : List IR.TypeDecl) : IO (Option Fingerprints) := do
  let some v ← validatorFingerprint | return none
  let lib ← libraryFingerprint dir env
  let lem := userLemmaFingerprint env

  let ty := sha256Str (Json.arr (types.map toJson).toArray).compress
  let base := sha256Str s!"leanto-e2e-cache 1\n{Lean.versionString} {Lean.githash}\n{v}\n{lib}\n{lem}\n{ty}"
  return some { base, memo := ← IO.mkRef {} }

/-! ## One function's key -/

/-- The functions `f` needs proved first: those it calls, transitively, and the
other functions of its Lean mutual block. -/
partial def calleeClosure (env : Environment) (byName : Std.HashMap Name IR.FnDecl)
    (fs : List Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := fs
  let mut out : Array Name := #[]
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | g :: rest =>
      todo := rest
      if seen.contains g then continue
      let some d := byName[g]? | continue
      seen := seen.insert g
      out := out.push g
      let group := match env.find? g with
        | some (.defnInfo i) => i.all
        | _ => []
      todo := (Transcribe.callsS d.body) ++ group ++ todo
  return out

def keyOf (fp : Fingerprints) (env : Environment) (byName : Std.HashMap Name IR.FnDecl)
    (texts : Std.HashMap Name String) (lemmas : Std.HashMap Name String) (f : Name) :
    IO String := do
  let clo := (calleeClosure env byName [f]).qsort (fun a b => a.toString < b.toString)
  let mut acc := s!"{fp.base}\nfn {f}\n"
  for g in clo do
    acc := acc ++ s!"== {g}\n{texts.getD g "<not transcribed>"}\n{lemmas.getD g ""}\n"
    for (c, d) in ← sourceDigests env fp.memo g do
      acc := acc ++ s!"{c} {d}\n"
  return sha256Str acc

/-! ## The store -/

def verdictToJson (v : Validate.Verdict) : Json :=
  Json.mkObj [("fn", toJson v.fn.toString), ("proved", toJson v.proved), ("why", toJson v.why),
    ("detail", toJson v.detail), ("denoted", toJson v.denoted), ("denWhy", toJson v.denWhy)]

def verdictOfJson (fn : Name) (j : Json) : Option Validate.Verdict := do
  let proved ← (j.getObjValAs? Bool "proved").toOption
  let why ← (j.getObjValAs? String "why").toOption
  let detail ← (j.getObjValAs? String "detail").toOption
  let denoted ← (j.getObjValAs? Bool "denoted").toOption
  let denWhy ← (j.getObjValAs? String "denWhy").toOption
  pure { fn, proved, why, detail, denoted, denWhy }

def load (dir : System.FilePath) (key : String) (fn : Name) : IO (Option Validate.Verdict) := do
  let path := dir / (key ++ ".json")
  unless ← path.pathExists do return none
  try
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    return verdictOfJson fn j
  catch _ => return none

def store (dir : System.FilePath) (key : String) (v : Validate.Verdict) : IO Unit := do
  IO.FS.createDirAll dir
  let tmp := dir / s!"{key}.json.{← IO.monoNanosNow}.tmp"
  IO.FS.writeFile tmp (verdictToJson v).compress
  IO.FS.rename tmp (dir / (key ++ ".json"))

/-! ## The verdicts -/

structure Stats where
  hits : Nat := 0
  misses : Nat := 0
  /-- functions proved again: the misses and what they call -/
  reproved : Nat := 0
  /-- milliseconds: the fingerprints, the transcription and keys, the proofs -/
  msFingerprint : Nat := 0
  msKeys : Nat := 0
  msProofs : Nat := 0

/-- `Validate.verdicts` for `fns`, from the store where the key matches and
proved again where it does not; the verdict of each exported function of
`fns` (`exported`), in order. The misses are proved with their callees
(`Validate.verdictsOf` on the closure), and stored. `none` when the validator's
sources are not found (no cache then: the caller proves everything). -/
def cachedVerdicts (dir : System.FilePath) (env : Environment) (fns : Array IR.FnDecl)
    (types : List IR.TypeDecl) (exported : Name → Bool) :
    IO (Option (Array Validate.Verdict × Stats)) := do
  let t0 ← IO.monoMsNow
  let some fp ← fingerprints dir env types | return none
  let t1 ← IO.monoMsNow
  let ((parts, lemmas), _) ← (Transcribe.transcribeAll fns).toIO
    { fileName := "<leanto>", fileMap := default } { env }
  let byName : Std.HashMap Name IR.FnDecl := fns.foldl (fun m f => m.insert f.name f) {}
  let texts : Std.HashMap Name String := parts.foldl (init := {}) fun m (f, r) =>
    match r with
    | .ok t => m.insert f.name t
    | .error w => m.insert f.name s!"<refused: {w}>"
  let mut stats : Stats := {}
  let mut got : Std.HashMap Name Validate.Verdict := {}
  let mut missKeys : Array (Name × String) := #[]
  for f in fns do
    unless exported f.name do continue
    let key ← keyOf fp env byName texts lemmas f.name
    match ← load dir key f.name with
    | some v => got := got.insert f.name v; stats := { stats with hits := stats.hits + 1 }
    | none => missKeys := missKeys.push (f.name, key)
  let t2 ← IO.monoMsNow
  stats := { stats with msFingerprint := t1 - t0, msKeys := t2 - t1 }
  if !missKeys.isEmpty then
    let need := calleeClosure env byName (missKeys.toList.map (·.1))
    let needSet : Std.HashSet Name := need.foldl (·.insert ·) {}
    let sub := fns.filter (needSet.contains ·.name)
    let subParts := parts.filter (needSet.contains ·.1.name)
    let vs ← Validate.verdictsOf env sub subParts lemmas types
    let proved : Std.HashMap Name Validate.Verdict := vs.foldl (fun m v => m.insert v.fn v) {}
    for (f, key) in missKeys do
      let v := proved.getD f { fn := f, proved := false, why := "not validated" }
      store dir key v
      got := got.insert f v
    stats := { stats with misses := missKeys.size, reproved := sub.size, msProofs := (← IO.monoMsNow) - t2 }
  let out := fns.filterMap fun f => if exported f.name then got[f.name]? else none
  return some (out, stats)

end Leanto.E2eCache
