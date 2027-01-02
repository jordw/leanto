import Leanto.Backend.Types
import Leanto.Backend.Known
import Leanto.Verification.JSOps
/-! The theorems about a program in a language: one for each exported function, from Lean to what the language's code gives. Every language
states them by `proveRoots`; `proveLang` is for its trees, from the language's laws. -/
namespace Leanto.Backend
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS

/-- What a language's theorems say of the host's functions: they are an `ty`, which `fits` the oracle; and where a function
takes none, there are none, which fit. (`fits`: the oracle, the functions' types, and the functions.) -/
structure HostPart where
  ty : Expr
  fits : Expr → Expr → Expr → Expr
  none : Expr × Expr
/-- What a theorem about the function `f` is made of: the oracle, the types of the host's functions, those and that they fit it, the arguments `vs`
and the result `v` in the core, and proofs of what `f`'s code and signature are, and that the core gives `v`. -/
structure RootPart where
  (f : Fn) (o types host fits vs v hf hS hv : Expr)

/-- Refuses a function that has more expressions inside one another than `toJS` follows (`levels`), whatever the language. -/
def notTooDeep (cfg : Cfg) (st : St) : MetaM Unit := do
  for f in st.fns do
    if (fnJS cfg levels f.name f.params f.code).isNone && (fnJS cfg 100000 f.name f.params f.code).isSome then
      throwError "`{f.name}` has expressions inside one another more than leanto follows ({levels} levels: an operator of a long `a + b + ⋯` is up to three, an `else if` or a `let` one or more). Make parts of it functions of their own."
/-- The program as JavaScript trees. -/
def treesOf (cfg : Cfg) (st : St) : MetaM JProg := do
  let prog : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  if let some js := toJS cfg prog then return js
  notTooDeep cfg st
  if let some f := st.fns.toList.find? fun f => (fnJS cfg levels f.name f.params f.code).isNone then
    throwError "no tree for `{f.name}`, which is a bug in leanto"
  throwError "no tree for the types {repr (cfg.D.filter fun (_, d) => !okShape cfg.D d)}, which is a bug in leanto"
def noTypes : Expr := mkLambda `k .default (mkConst ``Nat) (mkConst ``Ty.nat)
/-- A theorem of each root, by `make`, which may have none; checked by the kernel, and with no axioms but Lean's. -/
def proveRoots (what : String) (name : Name → Name) (base : Name) (st : St) (roots : List Name) (host : HostPart) (make : RootPart → MetaM (Option Expr)) : MetaM (List Name) := do
  let P := mkConst (base ++ `prog)
  let tSig := mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Ty)) (mkConst ``Ty)
  let seen ← IO.mkRef ({} : NameHashSet)
  let mut out := []
  for f in st.fns, i in [0:st.fns.size] do
    let some (l, _) := st.plain.toList.find? fun (l, n) => n == f.name && roots.contains l | continue
    let f0 ← IO.monoMsNow
    let (ts, r) := f.sig
    let pf ← withCurrHeartbeats <| lambdaTelescope f.lean fun xs app => do
      let hf := mkConst (foundName base i)
      let hS := rflOf (mkApp (mkConst ``Option [0]) tSig) <| mkApp2 (mkConst ``Option.some [0]) tSig (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Ty)) (mkConst ``Ty) (toExpr ts) (toExpr r))
      let noO := mkApp (mkConst ``Oracle.mk) (mkLambda `k .default (mkConst ``Nat) (mkLambda `vs .default (mkApp (mkConst ``List [0]) (mkConst ``V)) (mkApp (mkConst ``Option.none [0]) (mkConst ``V))))
      let thm := mkConst (base ++ f.name.toName)
      -- the oracle is a parameter of the theorem, as are the host functions' numbers and that the oracle agrees with them
      let hasCb ← xs.anyM isCb
      let v ← mkEnc app
      if !hasCb then
        let vs := mkL (mkConst ``V) (← xs.toList.mapM mkEnc)
        return ← (← make { f, o := noO, types := noTypes, host := host.none.1, fits := host.none.2, vs, v, hf, hS, hv := mkAppN thm (#[noO] ++ xs) }).mapM (mkLambdaFVars xs ·)
      withLocalDeclD `o (mkConst ``Oracle) fun o => do
      let c : PCtx := { o, P, fns := #[], thms := {} }
      withCbs c xs fun c extra => do
      withLocalDeclD `jty (mkForall `k .default (mkConst ``Nat) (mkConst ``Ty)) fun jty => do
      withLocalDeclD `jext host.ty fun j => do
      withLocalDeclD `hh (host.fits o jty j) fun hh => do
        let vs := mkL (mkConst ``V) (← xs.toList.mapM (encC c))
        (← make { f, o, types := jty, host := j, fits := hh, vs, v, hf, hS, hv := mkAppN thm (#[o] ++ xs ++ extra) }).mapM (mkLambdaFVars (#[o] ++ xs ++ extra ++ #[jty, j, hh]) ·)
    let some pf := pf | continue
    let n := name l
    withOptions (Elab.async.set · false) do
      withCurrHeartbeats do Kernel.addThm { name := n, levelParams := [], type := ← inferType pf, value := pf }
    if let some a ← Kernel.badAxiom seen n then throwError "{n} depends on {a}"
    smallLog s!"{what}: {f.name} in {(← IO.monoMsNow) - f0} ms"
    out := out ++ [n]
  return out

/-- The configuration and the types' search tree, under `kb`, once: what the theorems are about. -/
def declareCfg (cfg : Cfg) (kb : Name) : MetaM Unit := do
  if (← getEnv).contains (kb ++ `cfg) then return
  let D := mkConst (kb ++ `types); let S := mkConst (kb ++ `sigs); let C := mkConst (kb ++ `cfg)
  let tyNames := Name.num (kb ++ `types) 0
  addDecl <| .defnDecl { name := kb ++ `types, levelParams := [], type := mkConst ``Types, value := toExpr cfg.D, hints := .abbrev, safety := .safe }
  addDecl <| .defnDecl { name := kb ++ `sigs, levelParams := [], type := mkConst ``Sigs, value := toExpr cfg.S, hints := .abbrev, safety := .safe }
  addDecl <| .defnDecl { name := kb ++ `cfg, levelParams := [], type := mkConst ``Cfg, value := mkApp6 (mkConst ``Cfg.mk) D S (toExpr cfg.forms) (toExpr cfg.whole) (toExpr cfg.sigT) (toExpr cfg.tyT), hints := .abbrev, safety := .safe }
  -- the search tree of the types holds the types: each entry, at its place in the list
  let tDef := mkConst ``TyDef
  addNames tyNames tDef D (cfg.D.map (·.1))
  let at_ : Std.HashMap String Nat := .ofList (cfg.D.map (·.1)).zipIdx
  let and2 (a b : Expr) : MetaM Expr := do return mkApp4 (mkConst ``And.intro) (← inferType a) (← inferType b) a b
  let rec holds : Names.Tree TyDef → MetaM Expr
    | .leaf => return mkConst ``True.intro
    | .node l k x d r => do
      let some i := at_[x]? | throwError "{x} is not a type of the program"
      let hk := rflOf (mkConst ``Nat) (mkRawNatLit k)
      let hk := mkExpectedPropHint hk (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp (mkConst ``Names.key) (mkStrLit x)) (mkRawNatLit k))
      and2 (← and2 hk (lookupAt tyNames tDef D i x (toExpr d))) (← and2 (← holds l) (← holds r))
  withOptions (Elab.async.set · false) do
    Kernel.addThm { name := tyNames.str "ok", levelParams := [], type := mkApp (mkConst ``Cfg.TypesOK) C, value := ← holds cfg.tyT }

/-- For each root `f`: on arguments that hold `f`'s arguments, its code in the language `lang` returns `f`'s
value. `ok` proves the language's operations; `as` ends the theorem's name. The configuration, and
that the whole program translates (`hasJS`, which the kernel works out), are declared under
`base ++ key`, once: languages with one configuration share them. -/
def proveLang (lang ok as : Name) (cfg : Cfg) (base : Name) (st : St) (roots : List Name) (key : Name := .anonymous) : MetaM (List Name) := do
  let kb := base ++ key
  let D := mkConst (kb ++ `types); let S := mkConst (kb ++ `sigs); let P := mkConst (base ++ `prog)
  let C := mkConst (kb ++ `cfg)
  let tyNames := Name.num (kb ++ `types) 0
  declareCfg cfg kb
  unless (← getEnv).contains (kb ++ `hasJS) do
    let isSome := mkApp2 (mkConst ``Option.isSome [0]) (mkConst ``JProg) (mkApp2 (mkConst ``toJS) C P)
    let tt := mkConst ``Bool.true
    let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) tt
    let h0 ← IO.monoMsNow
    -- one kernel check per function, each with a cache of its own (toJS_isSome_of)
    let lem := mkApp2 (mkConst ``toJS_isSome_of) C P
    let .forallE _ tD (.forallE _ _ _ _) _ ← whnfD (← inferType lem) | throwError "toJS_isSome_of: unexpected type"
    let fnOK := mkApp (mkConst ``fnOK) C
    let tElem := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``String)) (mkConst ``E))
    let some (.defnInfo pv) := (← getEnv).find? (base ++ `prog) | throwError "no {base ++ `prog}"
    let mut elems := #[]
    let mut l := pv.value
    while l.isAppOfArity ``List.cons 3 do
      elems := elems.push (l.appFn!.appArg!, l.appArg!); l := l.appArg!
    unless l.isAppOfArity ``List.nil 1 do throwError "{base ++ `prog} is not a list literal"
    -- chunks of functions: a chunk shares the kernel's cache, which goes when it ends. On billing
    -- (331 functions) the whole program at once peaked at 10 GB; chunks of 40 at 5.7 GB, 10 s slower;
    -- one at a time at 3 GB, but 4× slower (measured 2026-12-17)
    let chunk := 40
    let allOf (t : Expr) := mkApp3 (mkConst ``allOf) tElem fnOK t
    let tail (i : Nat) : Expr := if h : i < elems.size then mkApp3 (mkConst ``List.cons [0]) tElem elems[i].1 elems[i].2 else l
    withOptions (Elab.async.set · false) do
      Kernel.addThm { name := kb ++ `shapes, levelParams := [], type := tD, value := refl }
      -- from the last chunk back: allOf of the tail at i, from the chunk at i and allOf of the tail after it
      let mut pf := mkConst ``True.intro
      let starts := (List.range ((elems.size + chunk - 1) / chunk)).map (· * chunk)
      for i in starts.reverse do
        progress s!"{as}: hasJS chunk {i / chunk + 1}/{starts.length} ({elems.size} functions)..."
        let k := min chunk (elems.size - i)
        let okk := mkApp3 (mkConst ``okUpTo) C (toExpr k) (tail i)
        let n := kb ++ (`chunk).appendIndexAfter i
        Kernel.addThm { name := n, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) okk tt, value := refl }
        pf := mkAppN (mkConst ``allOf_of_okUpTo) #[C, toExpr k, tail i, mkConst n, pf]
      Kernel.addThm { name := kb ++ `hasJS, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) isSome tt, value := mkApp2 lem (mkConst (kb ++ `shapes)) pf }
    smallLog s!"{as}: the whole program translates (hasJS, {elems.size} functions) in {(← IO.monoMsNow) - h0} ms"
  let tJExt := mkForall `k .default (mkConst ``Nat) (mkForall `τ .default (mkConst ``Ty) (mkForall `ws .default (mkApp (mkConst ``List [0]) (mkConst ``J)) (mkApp (mkConst ``Option [0]) (mkConst ``J))))
  let noJ := mkLambda `k .default (mkConst ``Nat) (mkLambda `τ .default (mkConst ``Ty) (mkLambda `ws .default (mkApp (mkConst ``List [0]) (mkConst ``J)) (mkApp (mkConst ``Option.none [0]) (mkConst ``J))))
  proveRoots s!"{as}" (· ++ as) base st roots
    { ty := tJExt
      fits := fun o t j => mkAppN (mkConst ``HostOK) #[mkConst lang, mkApp2 (mkConst ``JHost.mk) t j, o, D]
      none := (noJ, mkAppN (mkConst ``HostOK.none) #[mkConst lang, mkApp2 (mkConst ``JHost.mk) noTypes noJ, D]) }
    fun x => return some <| let jh := mkApp2 (mkConst ``JHost.mk) x.types x.host; mkAppN (mkConst ``ts_ok) #[mkConst lang, jh, mkApp (mkConst ok) jh, C, P, x.o, mkConst (tyNames.str "ok"), x.fits, mkConst (kb ++ `hasJS),
      mkStrLit x.f.name, toExpr x.f.params, qE x.f.code, toExpr x.f.sig.1, toExpr x.f.sig.2, x.vs, x.v, x.hf, x.hS, x.hv]

end Leanto.Backend
