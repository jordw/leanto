import Lean

/-!
# The proof cache

`leanto gen` adds its proofs as theorems, and the kernel checks each one: most of a gen's time.
A theorem the kernel accepted once is accepted again if nothing it can reach has changed, so
`addThmCached` keys each theorem on

- its statement and proof term, and
- every constant they mention, transitively: each one's type and value (a definition's body, an
  inductive's constructors), and what those mention, down to the toolchain,
- and the toolchain (`Lean.githash`), which fixes the kernel and every constant from `Init`,
  `Std`, `Lean` and `Lake`.

Editing a function changes its own hash and the hash of every proof that reaches it, through
any chain of calls: a proof about `total` that unfolds `lineCost` is checked again when
`lineCost` changes, even though `total`'s statement only names it. A key seen before (a file in
`.lake/leanto-proof-cache/`, written after the kernel accepted the theorem) adds the theorem
without the kernel's check; any other is checked as before.

The hash is a 64-bit structural one, computed here (Lean's own `Expr.hash` is 32 bits).
The theorem's name is not in the key: a name does not change what is proved. The leanto
binary is not either: a printer change that leaves a proof's terms the same keeps it.
For now the cache is on only with `LEANTO_PROOF_CACHE=1`.
-/
namespace Leanto.Small.ProofCache
open Lean

def cacheDir : System.FilePath := ".lake" / "leanto-proof-cache"

private def mix (a b : UInt64) : UInt64 := mixHash a b

/-- Hashes of expressions met so far in this process, by address, each with the expression itself
(holding it keeps its address from being reused). Large terms (the program, its tails) are shared
between many theorems' statements, so each is hashed once. -/
initialize exprMemo : IO.Ref (Std.HashMap USize (Expr × UInt64)) ← IO.mkRef {}

/-- A structural 64-bit hash of an expression, with sharing (a DAG is hashed in its size). -/
private unsafe def exprHashImpl (e : Expr) : StateM (Std.HashMap USize (Expr × UInt64)) UInt64 := do
  match e with
  | .bvar i => return mix 1 (hash i)
  | .const n ls => return mix 5 (mix (hash n) (hash (ls.map toString)))
  | .lit (.natVal n) => return mix 10 (hash n)
  | _ => pure ()
  let p := ptrAddrUnsafe e
  if let some (_, v) := (← get)[p]? then return v
  let v ← match e with
    | .fvar f => pure (mix 2 (hash f.name))
    | .mvar m => pure (mix 3 (hash m.name))
    | .sort l => pure (mix 4 (hash (toString l)))
    | .app f a => do pure (mix 6 (mix (← exprHashImpl f) (← exprHashImpl a)))
    | .lam n t b bi => do pure (mix 7 (mix (hash n) (mix (hash bi) (mix (← exprHashImpl t) (← exprHashImpl b)))))
    | .forallE n t b bi => do pure (mix 8 (mix (hash n) (mix (hash bi) (mix (← exprHashImpl t) (← exprHashImpl b)))))
    | .letE n t v b nd => do pure (mix 9 (mix (hash n) (mix (hash nd) (mix (← exprHashImpl t) (mix (← exprHashImpl v) (← exprHashImpl b))))))
    | .lit (.strVal s) => pure (mix 11 (hash s))
    | .mdata _ b => exprHashImpl b
    | .proj s i b => do pure (mix 12 (mix (hash s) (mix (hash i) (← exprHashImpl b))))
    | _ => pure 0
  modify (·.insert p (e, v))
  return v

private unsafe def exprHashUnsafe (e : Expr) : IO UInt64 := do
  -- swap, not get: a map still held by the ref is shared, and each insert would copy it
  let (v, m) := (exprHashImpl e).run (← exprMemo.swap {})
  exprMemo.set m
  return v

@[implemented_by exprHashUnsafe] opaque exprHash : Expr → IO UInt64

/-- Hashes of constants met so far, each with the very object it was computed from: a gen can add
the same name to two environments, so a hash counts only for the object it came from (holding
the object keeps its address from being reused). -/
initialize memo : IO.Ref (Std.HashMap Name (ConstantInfo × UInt64)) ← IO.mkRef {}

private unsafe def samePtrImpl (a b : ConstantInfo) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b
@[implemented_by samePtrImpl] opaque samePtr (a b : ConstantInfo) : Bool

/-- Does the constant come from the toolchain (fixed by `Lean.githash`)? -/
def fromToolchain (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => match env.header.moduleNames[i.toNat]? with
    | some m => [`Init, `Std, `Lean, `Lake].contains m.getRoot
    | none => false
  | none => false

/-- The hash of a constant and of everything it mentions, transitively. -/
partial def constHash (env : Environment) (c : Name) :
    StateT (Std.HashMap Name (ConstantInfo × UInt64)) IO UInt64 := do
  if fromToolchain env c then return mix 21 (hash c)
  let some ci := env.find? c | return mix 22 (hash c)
  if let some (ci', v) := (← get)[c]? then
    if samePtr ci ci' then return v
  -- a cycle (mutual definitions) meets this placeholder: the name stands for itself
  modify (·.insert c (ci, mix 20 (hash c)))
  -- what a constant can contribute to a check: its type, and the body of a definition (the
  -- kernel unfolds it). A theorem's proof and an opaque's body are never unfolded, so only
  -- their statements count: library lemmas' large proof terms stay out of the hash.
  let body? : Option Expr := match ci with
    | .defnInfo d => some d.value
    | _ => none
  let own := mix (hash c) (mix (← exprHash ci.type) (← match body? with
    | some b => exprHash b | none => pure 23))
  let extra : List Name := match ci with
    | .inductInfo iv => iv.ctors ++ iv.all
    | .ctorInfo cv => [cv.induct]
    | .recInfo rv => rv.all
    | _ => []
  let mut h := own
  let used := ci.type.getUsedConstants ++ (body?.map (·.getUsedConstants) |>.getD #[])
  for d in used.toList ++ extra do
    h := mix h (← constHash env d)
  modify (·.insert c (ci, h))
  return h

/-- The cache key of a theorem: its statement, its proof, what they reach, and the toolchain. -/
def keyOf (type value : Expr) : CoreM String := do
  let env ← getEnv
  let mut m ← memo.swap {}
  let ht ← exprHash type
  let hv ← exprHash value
  let mut a : UInt64 := mix (hash Lean.githash) (mix ht hv)
  let mut b : UInt64 := mix hv (mix ht 0x9e3779b97f4a7c15)
  for c in type.getUsedConstants ++ value.getUsedConstants do
    let (h, m') ← (constHash env c).run m
    m := m'
    a := mix a h
    b := mix h b
  memo.set m
  return s!"{a}-{b}"

/-- Theorems added so far: reused from the cache, and all. -/
initialize counts : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)

/-- One line per theorem, to the file `SMALL_TIME` names (tests read it). -/
def note (s : String) : IO Unit := do
  let some f ← IO.getEnv "SMALL_TIME" | return
  let h ← IO.FS.Handle.mk f .append
  h.putStrLn s

/-- Add a theorem; the kernel checks it unless it accepted exactly this theorem before (above). -/
def addThmCached (t : TheoremVal) : CoreM Unit := do
  -- LEANTO_KERNEL=skip (bin/test --fast, for iterating): the proof terms are built, the kernel's
  -- check of them is skipped; the output is the same, and nothing is written to the cache
  if (← IO.getEnv "LEANTO_KERNEL") == some "skip" then
    withOptions (debug.skipKernelTC.set · true) <| addDecl (.thmDecl t)
    counts.modify fun (h, n) => (h, n + 1)
    return
  -- off unless LEANTO_PROOF_CACHE=1, until its cost on a cold run is measured
  if (← IO.getEnv "LEANTO_PROOF_CACHE") != some "1" then
    addDecl (.thmDecl t); return
  let key ← keyOf t.type t.value
  let f := cacheDir / key
  if ← f.pathExists then
    withOptions (debug.skipKernelTC.set · true) <| addDecl (.thmDecl t)
    counts.modify fun (h, n) => (h + 1, n + 1)
    note s!"proof cache: hit {t.name}"
  else
    addDecl (.thmDecl t)
    counts.modify fun (h, n) => (h, n + 1)
    note s!"proof cache: miss {t.name}"
    try
      IO.FS.createDirAll cacheDir
      IO.FS.writeFile f ""
    catch _ => pure ()

end Leanto.Small.ProofCache
