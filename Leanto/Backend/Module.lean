import Leanto.Backend.TypeScript.TSPrint
/-!
# What the module writers begin with

For Go, Rust, Ruby, Python and Java: the program as trees, which functions are the module's, and which types and functions have a
form of their own for the host (see TSPrint's boundary section).
-/
namespace Leanto.Backend
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS

structure Plan where
  /-- the types in the exported functions' signatures, and those inside of them -/
  tys : List Ty
  /-- types that the host has in another form, by their labels, and by the names that stand for one with parameters -/
  mirrors : List String
  bases : List Name
  /-- their names, and those of types with a host twin: these print as `<Name>Core` -/
  mirrorNames : List Name
  /-- the exported functions that convert what they are given or return -/
  wrapped : List String
  cfg : Cfg
  js : JProg

/-- Whether `f` is one of the exported functions `roots`. -/
def isRoot (st : St) (roots : List Name) (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
/-- `generic`: whether a type with parameters that this is has a form of its own for the host. -/
def plan (st : St) (roots : List Name) (lang : String) (cfg : Cfg) (generic : Name → Bool := fun _ => true)
    (labels : St → List Ty → List Ty → List String := TypeScript.mirrorLabelsB) (converts : St → List Ty → List String → Ty → Bool := TypeScript.needsConvB) : MetaM Plan := do
  let sigs := (st.fns.toList.filter (isRoot st roots)).flatMap fun f => f.sig.1 ++ [f.sig.2]
  let tys := TypeScript.walkTysB st sigs
  let own := labels st tys sigs
  let bases := (TypeScript.mirrorBaseConstsB st tys own (TypeScript.untwinnedSigTys st (isRoot st roots))).filter generic
  let mirrors := own ++ bases.map (·.toString)
  let names : List Name := mirrors.filterMap fun l =>
    ((TypeScript.tyInfoOfB st l).bind fun ti => ti.lean.getAppFn.constName?) <|>
    ((st.types.find? fun ti => ti.lean.getAppFn.constName?.map (·.toString) == some l).bind fun ti => ti.lean.getAppFn.constName?)
  let prog : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let some js := toJS cfg prog |
    let bad := prog.find? fun (f, ps, e) => (fnJS cfg 200 f ps e).isNone
    let badT := cfg.D.filter fun (_, d) => !okShape cfg.D d
    throwError "no {lang} for {bad.map (·.1)}; types {repr badT}"
  return { tys, mirrors, bases, cfg, js
           mirrorNames := names ++ (st.twinTypes ++ st.coreTypes).eraseDups.filter (!names.contains ·)
           wrapped := (st.fns.toList.filter fun f => isRoot st roots f && (f.sig.1 ++ [f.sig.2]).any (converts st tys mirrors)).map (·.name) }

/-- The user's types that the functions' types and the translated types mention, each after those it mentions. -/
def usedTypes (st : St) : MetaM (Array Name) := do
  let mut types := #[]
  for f in st.fns do
    let (ts, r) ← lambdaTelescope f.lean fun xs b => return (← xs.mapM inferType, ← inferType b)
    for t in ts.push r do types ← TypeScript.userTypes t types
  -- and those that only a body mentions
  for t in st.types do types ← TypeScript.userTypes t.lean types
  return types.filter (!st.omitTypes.contains ·)

end Leanto.Backend
