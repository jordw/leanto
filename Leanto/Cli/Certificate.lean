import Lean
import Leanto.Host
/-!
# The proofs of a gen, kept, and checked by others than Lean's kernel

`leanto gen --certificate <dir>` writes the module's proofs as a compiled Lean module, `LeantoCert.olean`, and `certificate.json`: the
theorem of each function, and the SHA-256 of each file. `leanto verify --independent` has the proofs, which it makes again, checked by
two programs that come with Lean and have none of its kernel's code. (A certificate isn't taken from disk for that: its theorems
could have the right names and say something else.)
-/
namespace Leanto.Cli.Certificate
open Lean

/-! ## SHA-256 (FIPS 180-4) -/

private def ks : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
def sha256 (data : ByteArray) : String := Id.run do
  let bits := data.size * 8
  let mut msg := data.push 0x80
  while msg.size % 64 != 56 do msg := msg.push 0
  for i in [0:8] do msg := msg.push (bits >>> (8 * (7 - i))).toUInt8
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for b in [0:msg.size / 64] do
    let mut w : Array UInt32 := Array.mkEmpty 64
    for i in [0:16] do
      let at_ (k : Nat) : UInt32 := (msg.get! (b * 64 + i * 4 + k)).toUInt32
      w := w.push ((at_ 0 <<< 24) ||| (at_ 1 <<< 16) ||| (at_ 2 <<< 8) ||| at_ 3)
    for i in [16:64] do
      let x := w[i - 15]!; let y := w[i - 2]!
      w := w.push (w[i - 16]! + (rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)) + w[i - 7]! + (rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)))
    let mut v := h
    for i in [0:64] do
      let e := v[4]!; let a := v[0]!
      let t1 := v[7]! + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& v[5]!) ^^^ ((~~~e) &&& v[6]!)) + ks[i]! + w[i]!
      let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& v[1]!) ^^^ (a &&& v[2]!) ^^^ (v[1]! &&& v[2]!))
      v := #[t1 + t2, a, v[1]!, v[2]!, v[3]! + t1, e, v[5]!, v[6]!]
    h := (h.zip v).map fun (a, b) => a + b
  let hex (n : Nat) := let s := String.ofList (Nat.toDigits 16 n); "".pushn '0' (8 - s.length) ++ s
  return String.join (h.toList.map fun x => hex x.toNat)

/-! ## What is kept -/

/-- Leanto's modules that say what the theorems `thms` say: those of every definition that the statements are in terms of, and of what these are
in terms of. What is only in a proof isn't among them. -/
def statedIn (env : Environment) (thms : List Name) : List Name := Id.run do
  let mut todo := thms.filterMap fun t => (env.find? t).map (·.type)
  let mut seen : NameSet := {}
  let mut mods : List Name := []
  while !todo.isEmpty do
    let e :: rest := todo | break
    todo := rest
    for c in e.getUsedConstants do
      if seen.contains c then continue
      seen := seen.insert c
      let some i := env.find? c | continue
      if let some m := env.getModuleIdxFor? c then
        let m := env.header.moduleNames[m.toNat]!
        if m.getRoot == `Leanto && !mods.contains m then mods := m :: mods
      todo := match i with
        | .thmInfo _ => todo
        | .defnInfo d => d.type :: d.value :: todo
        | .opaqueInfo d => d.type :: d.value :: todo
        | .inductInfo d => d.type :: (d.ctors.map fun k => mkConst k) ++ todo
        | i => i.type :: todo
  return mods.toArray.qsort (·.toString < ·.toString) |>.toList

def module : Name := `LeantoCert
/-- The proofs of an environment, as a compiled module in `dir`. -/
def saveProofs (env : Environment) (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  writeModule (env.setMainModule module) (dir / "LeantoCert.olean") (writeIR := false)
/-- `kernel`: whether Lean's kernel checked the proofs. `trusted`, by language: the compiled modules with its model, which the theorems are in terms of, and with what writes a file's tree, and their SHA-256. `theorems`: by language. `files`: by language, their paths in its `--out`. -/
def describe (mod leanto : String) (options : List String) (kernel : Bool) (trusted : List (String × List (Name × String))) (theorems : List (String × List Name)) (files : List (String × String × String)) (proofs : ByteArray) : String :=
  let obj := Json.mkObj
  (obj [("module", mod), ("leanto", leanto), ("lean", Lean.versionString), ("options", toJson options), ("kernel", toJson kernel),
    ("trusted", obj (trusted.map fun (l, ms) => (l, obj (ms.map fun (m, h) => (m.toString, Json.str h))))), ("proofs", obj [("path", "LeantoCert.olean"), ("sha256", sha256 proofs)]),
    ("theorems", obj (theorems.map fun (l, ts) => (l, toJson (ts.map (·.toString))))),
    ("files", Json.arr (files.map fun (l, p, text) => obj [("language", l), ("path", p), ("sha256", sha256 text.toUTF8)]).toArray)]).pretty ++ "\n"

/-! ## Checked by others -/

/-- What is wrong with an export: a theorem of `want` that it doesn't have, or an axiom that isn't one of Lean's three. (The exporter ends
well without a theorem that isn't there, and a checker finds nothing wrong with nothing.) -/
def lacks (export_ : System.FilePath) (want : List Name) : IO (List String) := do
  let h ← IO.FS.Handle.mk export_ .read
  let mut names : Std.HashMap Nat Name := {}
  let mut thms : NameSet := {}
  let mut bad := []
  let mut go := true
  while go do
    let l ← h.getLine
    if l.isEmpty then go := false; continue
    -- (most lines are of an expression)
    unless l.startsWith "{\"in\"" || l.startsWith "{\"str\"" || l.startsWith "{\"num\"" || l.startsWith "{\"thm\"" || l.startsWith "{\"axiom\"" do continue
    let .ok j := Json.parse l | return [s!"a line of the export isn't read: {l.take 80}"]
    let name (j : Json) (k : String) : Option Name := match j.getObjValAs? Nat k with | .ok 0 => some .anonymous | .ok n => names[n]? | _ => none
    if let .ok n := j.getObjValAs? Nat "in" then
      if let .ok s := j.getObjVal? "str" then
        let (some p, .ok x) := (name s "pre", s.getObjValAs? String "str") | return ["a name of the export isn't read"]
        names := names.insert n (.str p x)
      else if let .ok s := j.getObjVal? "num" then
        let (some p, .ok x) := (name s "pre", s.getObjValAs? Nat "i") | return ["a name of the export isn't read"]
        names := names.insert n (.num p x)
    else if let .ok t := j.getObjVal? "thm" then
      let some n := name t "name" | return ["a theorem of the export has no name"]
      thms := thms.insert n
    else if let .ok t := j.getObjVal? "axiom" then
      let some n := name t "name" | return ["an axiom of the export has no name"]
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do bad := s!"the axiom {n}" :: bad
  return bad ++ (want.filter (!thms.contains ·)).map (s!"no theorem {·}")

/-- Has the theorems `want` of the proofs in `dir`, and all that they rest on, checked by con-ron and nanoda: what is wrong, or none. -/
def independent (sysroot : System.FilePath) (path : System.SearchPath) (dir : System.FilePath) (want : List Name) : IO (Option String) := do
  if want.isEmpty then return some "there are no theorems to check"
  let bin (n : String) : System.FilePath := sysroot / "bin" / n
  for n in ["leanexport", "con-ron", "nanoda_bin"] do
    unless ← (bin n).pathExists do return some s!"{bin n} is missing: this Lean doesn't come with it"
  let dir ← IO.FS.realPath dir
  let path ← path.mapM fun p => do try IO.FS.realPath p catch _ => pure p
  let file := dir / "proofs.ndjson"; let config := dir / "nanoda.json"
  let out ← IO.FS.Handle.mk file .write
  -- (it writes to the file as it goes: more than a hundred megabytes)
  -- (each runs in `dir`: one that crashes may leave a file as large as its memory where it is. No `lean-toolchain` is there, so elan,
  -- which the exporter may run Lean by, is told which)
  let child ← IO.Process.spawn { cwd := some dir, cmd := (bin "leanexport").toString, args := #[module.toString, "--"] ++ (want.map (·.toString)).toArray, stdin := .null, stdout := .piped, stderr := .piped
                                 env := #[("LEAN_PATH", some (System.SearchPath.toString (dir :: path))), ("LEAN_ABORT_ON_PANIC", some "1"), ("ELAN_TOOLCHAIN", some Leanto.Host.toolchain)] }
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  let mut more := true
  while more do
    let b ← child.stdout.read 1048576
    if b.isEmpty then more := false else out.write b
  out.flush
  let said ← IO.ofExcept err.get
  let code ← child.wait
  if code != 0 || !said.isEmpty then return some s!"leanexport failed ({code}): {said.take 300}"
  let no ← lacks file want
  unless no.isEmpty do return some s!"the export of the proofs has {", ".intercalate (no.take 5)}"
  IO.FS.writeFile config (Json.mkObj [("export_file_path", file.toString), ("num_threads", 4), ("stack_size_bytes", 1073741824), ("permitted_axioms", toJson ["propext", "Classical.choice", "Quot.sound"]),
    ("unpermitted_axiom_hard_error", true), ("nat_extension", true), ("string_extension", true), ("print_success_message", true)]).compress
  let run (n : String) (args : Array String) : IO (Task (Except IO.Error IO.Process.Output)) := IO.asTask (IO.Process.output { cwd := some dir, cmd := (bin n).toString, args }) .dedicated
  let ron ← run "con-ron" #["--jobs=4", file.toString]
  let nan ← run "nanoda_bin" #[config.toString]
  let ron ← IO.ofExcept ron.get; let nan ← IO.ofExcept nan.get
  let last (o : IO.Process.Output) := " / ".intercalate ((((o.stdout ++ o.stderr).splitOn "\n").filter fun l => !l.trimAscii.isEmpty && (l.splitOn "modelled in-process").length == 1).reverse.take 3)
  if ron.exitCode != 0 then return some s!"con-ron doesn't accept the proofs ({ron.exitCode}): {last ron}"
  if nan.exitCode != 0 || ((nan.stdout ++ nan.stderr).splitOn "with no typechecker errors").length != 2 then return some s!"nanoda doesn't accept the proofs ({nan.exitCode}): {last nan}"
  return none

end Leanto.Cli.Certificate
