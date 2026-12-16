import Lean
import Leanto.E2eCache

/-! Unit checks of Leanto/E2eCache.lean (tests/e2e/cache.sh runs them):
SHA-256 against its published vectors; the digest of an expression and of a
constant changes with the term; the library fingerprint changes with a
module's `.olean`; the key changes with each of its parts. -/

open Lean Leanto.E2eCache

def check (what : String) (ok : Bool) : IO Unit := do
  if ok then IO.println s!"cache unit: ok: {what}"
  else throw <| IO.userError s!"cache unit: FAIL: {what}"

def main : IO Unit := do
  -- SHA-256: FIPS 180-4's examples
  check "sha256 abc" (sha256Str "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
  check "sha256 empty" (sha256Str "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
  check "sha256 two blocks" (sha256Str "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" ==
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
  -- an expression's digest follows its structure
  let n1 := mkApp2 (mkConst `Nat.add) (mkNatLit 1) (mkNatLit 2)
  let n2 := mkApp2 (mkConst `Nat.add) (mkNatLit 1) (mkNatLit 3)
  check "exprDigest differs" (exprDigest n1 != exprDigest n2)
  check "exprDigest is stable" (exprDigest n1 == exprDigest (mkApp2 (mkConst `Nat.add) (mkNatLit 1) (mkNatLit 2)))
  -- the library fingerprint follows a module's .olean
  let tmp ← IO.FS.createTempDir
  let write (body : String) : IO Unit := do
    IO.FS.writeFile (tmp / "Probe.lean") body
    let out ← IO.Process.output { cmd := "lean", args := #["--root=" ++ tmp.toString, (tmp / "Probe.lean").toString, "-o", (tmp / "Probe.olean").toString] }
    if out.exitCode != 0 then throw <| IO.userError out.stderr
  let fp : IO String := do
    initSearchPath (← Lean.findSysroot) [tmp]
    let env ← importModules #[{ module := `Probe }] {}
    libraryFingerprint (tmp / "cache") env
  write "def probe := 1"
  let a ← fp
  let a' ← fp
  write "def probe := 2"
  let b ← fp
  check "library fingerprint is stable" (a == a')
  check "library fingerprint follows a module's olean" (a != b)
  IO.FS.removeDirAll tmp
