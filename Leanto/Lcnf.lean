import Lean
import Leanto.Attr

/-!
# Obtaining LCNF for exported declarations

leanto's frontend input. See docs/findings.md ("LCNF input") for why each stage
looks the way it does. In short:

* `stored`: the base-phase `Decl` persisted in `baseExt` by the real
  compiler. It is taken *after* `implemented_by` replacement and
  `specialize`, so it mentions `…_spec_N`/`_redArg`-style helpers.
* `fresh`: `toDecl` run on demand (kernel `Expr` → LCNF), no passes.
* `early`: `toDecl` without `@[csimp]` replacement, then the first base
  passes with definition inlining off and without `implemented_by`
  replacement or specialisation. Matchers become `cases`, instance
  projections resolve (`Nat.add`), and calls to user and library functions
  keep their source names. This is the input leanto uses.
-/

namespace Leanto.Lcnf

open Lean Compiler LCNF

inductive Stage | stored | fresh | early
  deriving Inhabited, BEq, Repr

def Stage.ofString? : String → Option Stage
  | "stored" => some .stored
  | "fresh" => some .fresh
  | "early" => some .early
  | _ => none

/-- Run a base-phase pass. -/
def runBasePass (p : Pass) (decls : Array (Decl .pure)) : CompilerM (Array (Decl .pure)) :=
  match p with
  | { phase := .base, phaseOut := .base, run, .. } => withPhase .base (run decls)
  | _ => throwError "pass {p.name} is not a base-phase pass"

/-- The first passes of `builtinPassManager.basePasses`, minus `init` (which
saves to `baseExt`); simp without definition inlining. -/
def earlyPasses : Array Pass := #[
  pullInstances,
  cse (shouldElimFunDecls := false),
  simp { inlineDefs := false },
  findJoinPoints,
  pullFunDecls,
  reduceJpArity ]

/-- LCNF for `declName` at `stage` (`none` if no stored decl exists).
`native` are functions leanto maps to native operations: their `@[csimp]`
replacements (`List.length` → `List.lengthTR`) are switched off so calls keep
the original name. Other replacements stay: some make noncomputable
definitions executable (`and` → `Bool.Internal.and`), and the rest give
library code tail-recursive implementations to translate. -/
def getDecl? (stage : Stage) (declName : Name) (native : NameSet := {}) :
    CompilerM (Option (Decl .pure)) := do
  match stage with
  | .stored => getBaseDecl? declName
  | .fresh => return some (← toDecl declName)
  | .early =>
    modifyEnv (CSimp.ext.modifyState · fun st =>
      { st with map := (st.map.toList.filter (!native.contains ·.1)).toSMap })
    let decls := markRecDecls #[← toDecl declName]
    let decls ← earlyPasses.foldlM (fun ds p => runBasePass p ds) decls
    return decls[0]?

/-- Pretty-print a decl with binder and let types. -/
def ppTyped (decl : Decl .pure) : CompilerM Format :=
  withOptions (fun o => o |>.set `pp.funBinderTypes true |>.set `pp.letVarTypes true
      |>.set `pp.explicit true) do
    ppDecl (← decl.internalize)

/-- Print LCNF for every `@[leanto]` definition in the environment, plus `extra` decls. -/
def dump (stage : Stage) (extra : Array Name := #[]) : CoreM Unit := do
  let env ← getEnv
  let tagged := (Leanto.exportedDecls env).filter fun n =>
    match env.find? n with
    | some (.defnInfo _) | some (.opaqueInfo _) => true
    | _ => false
  for n in tagged ++ extra do
    let out ← try
        CompilerM.run do
          match ← getDecl? stage n with
          | some d => ppTyped d
          | none => pure f!"-- {n}: no {repr stage} decl"
      catch e => pure f!"-- {n}: error: {← e.toMessageData.toString}"
    IO.println s!"{out}\n"

end Leanto.Lcnf
