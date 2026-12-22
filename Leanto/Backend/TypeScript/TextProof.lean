import Leanto.Backend.TypeScript.FileProof
import Leanto.Backend.TypeScript.TSPrint
/-!
# The theorem of each exported function, from Lean to the file

`proveText` reads the text of a generated file and has the kernel compare its functions with those that the proofs are
about (FileProof.lean). The theorem `f.typescript.file` is then about the functions that the text reads as, with rt.ts's.
-/
namespace Leanto.Backend.TypeScript
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification

/-- Those of `N` that are written as the proofs say, and call no others. -/
partial def covered (C : ToJS.Cfg) (P : Prog) (own : List Func) (N : List (String × String)) : List (String × String) :=
  let N' := N.filter fun (f, _) => match P.find? (·.1 == f) with
    | some p => fnWritten C N own (reserved own) p
    | none => false
  if N'.length == N.length then N else covered C P own N'

/-- What a file was found to be, against the program that it is the code of. -/
structure Found where
  /-- the functions that it reads as -/
  own : List Func
  /-- those of the program that are written as the proofs say, with their names there -/
  names : List (String × String)
  /-- the twins, by the functions that call them: how many arguments, the function, its twin -/
  calls : List (Nat × String × String)
  /-- what isn't written as the proofs say -/
  not : List String

def readFile (text : String) (cfg : ToJS.Cfg) (st : St) (roots : List Name) : Found :=
  let (own, unread) := readFunctions text
  let all := fileNames st roots
  let free := ("rt" :: globals).all fun g => (find own g).isNone
  let N := if free then covered cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) own all else []
  let calls := st.twins.filterMap fun (f, t) => match N.lookup t, st.fns.toList.find? (·.name == t) with
    | some n, some g => if isWrapper own g.sig.1.length f n then some (g.sig.1.length, f, n) else none
    | _, _ => none
  let renamed := all.filterMap fun (f, n) => if f == n then none else some f
  let known := all.map (·.2) ++ renamed
  { own, names := N, calls
    not := unread ++ (all.filterMap fun (f, _) => if (N.lookup f).isSome then none else some f) ++
      (renamed.filter fun f => !calls.any (·.2.1 == f)).map (s!"{·}, as the host calls it") ++
      -- a function that is none of the program's
      ((own.map (·.name)).filter (!known.contains ·)) }

/-- Proves the theorems of the roots, about the file's functions: their names, and what of the file is not as the proofs say. -/
def proveText (text : String) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (key : Name := .anonymous) : MetaM (List Name × List String) := do
  let t0 ← IO.monoMsNow
  let kb := base ++ key
  let { own, names := N, calls, not } := readFile text cfg st pubRoots
  smallLog s!"typescript: read and compared in {(← IO.monoMsNow) - t0} ms"
  if N.isEmpty then return ([], not)
  declareCfg cfg kb
  let P := mkConst (base ++ `prog); let C := mkConst (kb ++ `cfg)
  let tFuncs := mkApp (mkConst ``List [0]) (mkConst ``Func)
  addDecl <| .defnDecl { name := kb ++ `file, levelParams := [], type := tFuncs, value := X.quote.list (mkConst ``Func) (own.map Func.quote), hints := .abbrev, safety := .safe }
  addDecl <| .defnDecl { name := kb ++ `names, levelParams := [], type := toTypeExpr (List (String × String)), value := toExpr N, hints := .abbrev, safety := .safe }
  let ownE := mkConst (kb ++ `file); let NE := mkConst (kb ++ `names); let R := mkApp (mkConst ``reserved) ownE
  let tt := mkConst ``Bool.true
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) tt
  let isTrue (b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b tt
  let some (.defnInfo pv) := (← getEnv).find? (base ++ `prog) | throwError "no {base ++ `prog}"
  let mut tails := #[pv.value]
  while tails.back!.isAppOfArity ``List.cons 3 do tails := tails.push tails.back!.appArg!
  let n := tails.size - 1
  let chunk := 40
  withOptions (Elab.async.set · false) do
    let args := #[C, NE, ownE, R]
    let mut pf := mkAppN (mkConst ``written_nil) args
    for i in ((List.range ((n + chunk - 1) / chunk)).map (· * chunk)).reverse do
      let k := min chunk (n - i)
      let name := kb ++ (`written).appendIndexAfter i
      Kernel.addThm { name, levelParams := [], type := isTrue (mkAppN (mkConst ``writtenUpTo) (args ++ #[toExpr k, tails[i]!])), value := refl }
      pf := mkAppN (mkConst ``written_upTo) (args ++ #[toExpr k, tails[i]!, mkConst name, pf])
    let .forallE _ _ (.forallE _ _ (.forallE _ _ (.forallE _ tFree (.forallE _ tH _ _) _) _) _) _ ← inferType (mkAppN (mkConst ``text_ok)
        #[held noTypes, mkApp (mkConst ``Oracle.mk) noExt, C, P, NE, ownE, noHost]) | throwError "text_ok: unexpected type"
    Kernel.addThm { name := kb ++ `file_free, levelParams := [], type := tFree, value := refl }
    Kernel.addThm { name := kb ++ `file_written, levelParams := [], type := tH, value := pf }
    addDecl <| .defnDecl { name := kb ++ `calls, levelParams := [], type := toTypeExpr (List (Nat × String × String)), value := toExpr calls, hints := .abbrev, safety := .safe }
    Kernel.addThm { name := kb ++ `file_calls, levelParams := [], type := isTrue (mkApp2 (mkConst ``wrappersOK) ownE (mkConst (kb ++ `calls))), value := refl }
    -- that the whole program translates is part of what the kernel has just worked out
    unless (← getEnv).contains (kb ++ `hasJS) do
      let lem := mkAppN (mkConst ``written_isSome) #[C, NE, ownE, R, P]
      let .forallE _ tD (.forallE _ _ tJ _) _ ← inferType lem | throwError "written_isSome: unexpected type"
      Kernel.addThm { name := kb ++ `shapes, levelParams := [], type := tD, value := refl }
      Kernel.addThm { name := kb ++ `hasJS, levelParams := [], type := tJ, value := mkApp2 lem (mkConst (kb ++ `shapes)) (mkConst (kb ++ `file_written)) }
  smallLog s!"typescript: the file is what was proved ({N.length} functions) in {(← IO.monoMsNow) - t0} ms"
  let D := mkConst (kb ++ `types)
  let thms ← proveRoots "typescript.file" (· ++ `typescript ++ `file) base st roots
    { ty := mkForall `k .default (mkConst ``Nat) (mkForall `vs .default (mkApp (mkConst ``List [0]) (mkConst ``Val)) (mkApp (mkConst ``Option [0]) (mkConst ``Val)))
      fits := fun o t h => mkAppN (mkConst ``HostFns) #[held t, o, D, h]
      none := (noHost, mkAppN (mkConst ``HostFns.none) #[held noTypes, D, noHost]) }
    fun x => do
      let some n := N.lookup x.f.name | return none
      let hn := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) (mkConst ``String)) (toExpr (some n))
      let pf := mkAppN (mkConst ``text_ok) #[held x.types, x.o, C, P, NE, ownE, x.host, mkConst ((Name.num (kb ++ `types) 0).str "ok"), x.fits, mkConst (kb ++ `hasJS), mkConst (kb ++ `file_free), mkConst (kb ++ `file_written),
        mkStrLit x.f.name, mkStrLit n, toExpr x.f.params, qE x.f.code, toExpr x.f.sig.1, toExpr x.f.sig.2, x.vs, x.v, hn, x.hf, x.hS, x.hv]
      -- of a twin it is said under the name that the host calls
      let some i := calls.findIdx? (·.2.2 == n) | return some pf
      let some (k, w, _) := calls[i]? | return some pf
      let hi := mkApp2 (mkConst ``Eq.refl [1]) (toTypeExpr (Option (Nat × String × String))) (toExpr (some (k, w, n)))
      let hw := mkAppN (mkConst ``wrapper_at) #[ownE, mkConst (kb ++ `calls), toExpr k, mkStrLit w, mkStrLit n, toExpr i, mkConst (kb ++ `file_calls), hi]
      return some <| mkAppN (mkConst ``wrapped_ok) #[held x.types, D, toExpr x.f.sig.1, x.vs, ownE, x.host, toExpr x.f.sig.2, x.v, mkStrLit n, mkStrLit w, pf, hw]
  return (thms, not)
where
  /-- How values are held, given the types of the host's functions: what those return is `HostFns`'s to say. -/
  held (types : Expr) : Expr := mkApp2 (mkConst ``JHost.mk) types (mkLambda `k .default (mkConst ``Nat) (mkLambda `τ .default (mkConst ``Ty)
    (mkLambda `ws .default (mkApp (mkConst ``List [0]) (mkConst ``J)) (mkApp (mkConst ``Option.none [0]) (mkConst ``J)))))
  noExt := mkLambda `k .default (mkConst ``Nat) (mkLambda `vs .default (mkApp (mkConst ``List [0]) (mkConst ``V)) (mkApp (mkConst ``Option.none [0]) (mkConst ``V)))
  noHost := mkLambda `k .default (mkConst ``Nat) (mkLambda `vs .default (mkApp (mkConst ``List [0]) (mkConst ``Val)) (mkApp (mkConst ``Option.none [0]) (mkConst ``Val)))

end Leanto.Backend.TypeScript
