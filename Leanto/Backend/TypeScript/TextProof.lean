import Leanto.Backend.TypeScript.FileProof
import Leanto.Backend.TypeScript.TSPrint
import Leanto.Backend.Text
/-!
# The theorem of each exported function, from Lean to the file

`proveFile` has the kernel compare the functions of a generated file, as the tree that its text is printed from (TSFile.lean), with those that the
proofs are about (FileProof.lean). The theorem `f.typescript.file` is then about that tree's functions, with rt.ts's. What is left to the
printer is that the text is the tree; the text is read back too, and has to be the same (`misread`).
-/
namespace Leanto.Backend.TypeScript
open Check.Read (Fun)
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Backend.Text

/-- Those of `N` that are written as the proofs say, and call no others. -/
partial def covered (C : ToJS.Cfg) (P : Prog) (F : File) (Ns : List (String × Names')) (N : Names') : Names' :=
  let N' := N.filter fun (f, _) => match P.find? (·.1 == f) with
    | some p => fnWritten C N Ns F (reserved F) p
    | none => false
  if N'.length == N.length then N else covered C P F Ns N'

/-- A file as it was read: its functions, those of the program that are written as the proofs say, there or in what it imports,
with their names there, and what it imports. -/
inductive Tree where
  | mk (own : List Fun) (exports : List String) (names : Names') (files : List (String × Tree))
  deriving Inhabited
def Tree.names : Tree → Names' | .mk _ _ n _ => n
def Tree.exports : Tree → List String | .mk _ e _ _ => e
def Tree.own : Tree → List Fun | .mk o _ _ _ => o
partial def Tree.file : Tree → File | .mk o e _ fs => .mk o e (fs.map fun (g, t) => (g, t.file))

/-- What an import is of: `import * as g from "path";`, and nothing that isn't written just so. -/
def importOf (l : String) : Option (String × String) := match l.splitOn " " with
  | ["import", "*", "as", g, "from", p] =>
    let p := ((p.drop 1).dropEnd 2).toString
    if l == s!"import * as {g} from \"{p}\";" && !p.any (['"', '\\', '\r', '\u2028', '\u2029'].contains ·) then some (g, p) else none
  | _ => none
def importsOf (text : String) : List (String × String) :=
  (parts text).filterMap fun | .import_ l => importOf l | _ => none

/-- Each function once, where `lookup` finds it: two files may have the same one. -/
def firsts (N : Names') : Names' :=
  (N.foldl (fun (seen, out) (f, n) => if seen.contains f then (seen, out) else (seen.insert f, (f, n) :: out)) (({} : Std.HashSet String), [])).2.reverse

/-- `names`: the program's functions that the file has by itself. And the functions of the text that aren't read. -/
partial def readTree (C : ToJS.Cfg) (P : Prog) (lean : List (Name × String)) (text : String) (names : Names') (deps : List Dep) : Tree × List String :=
  let (own, unread) := readFunctions text
  -- (`pairUp` also gives the functions that this file calls in another)
  let names := names.filter fun (_, n) => own.any (·.name == n)
  let files := (importsOf text).filterMap fun (g, p) => match deps.find? (·.path == p) with
    | some (.mk _ t ns cs _ ds ..) => some (g, (readTree C P lean t (pairUp P cs (lean.filterMap fun (l, f) => (ns.lookup l).map (f, ·))) ds).1)
    | none => none
  let theirs : Names' := files.flatMap fun (g, t) => t.names.filterMap fun (f, m) =>
    if t.exports.contains m && (names.lookup f).isNone then some (f, s!"{g}.{m}") else none
  let exports := (functionTexts text).filter (·.startsWith "export ") |>.map nameIn
  let t : Tree := .mk own exports [] files
  let F := t.file
  let N := if F.free then covered C P F (files.map fun (g, t) => (g, t.names)) (firsts (names ++ theirs)) else []
  (.mk own exports N files, unread)

/-- The same of the tree of a file. What a file of another model is, is in its own tree. -/
partial def treeOf (C : ToJS.Cfg) (P : Prog) (lean : List (Name × String)) (f : TsFile) (names : Names') (deps : List Dep) : Tree :=
  let own := f.functions
  let names := names.filter fun (_, n) => own.any (·.name == n)
  let files := f.imports.filterMap fun (g, p) => match deps.find? (·.path == p) with
    | some (.mk _ _ ns cs _ ds _ (.ts t)) => some (g, treeOf C P lean t (pairUp P cs (lean.filterMap fun (l, f) => (ns.lookup l).map (f, ·))) ds)
    | _ => none
  let theirs : Names' := files.flatMap fun (g, t) => t.names.filterMap fun (f, m) =>
    if t.exports.contains m && (names.lookup f).isNone then some (f, s!"{g}.{m}") else none
  let F := (Tree.mk own f.exports [] files).file
  .mk own f.exports (if F.free then covered C P F (files.map fun (g, t) => (g, t.names)) (firsts (names ++ theirs)) else []) files

/-- What a file was found to be, against the program that it is the code of. -/
structure Found where
  tree : Tree
  /-- what the host calls: the types of the arguments, the function, and what it calls -/
  calls : List (List Ty × String × String)
  checkers : Checkers
  /-- what isn't written as the proofs say -/
  not : List String
def Found.file (f : Found) : File := f.tree.file
def Found.own (f : Found) : List Fun := f.tree.own
def Found.names (f : Found) : Names' := f.tree.names

/-- What the file `tree` is found to be, which imports `imports`; `more`: what else isn't right with it. -/
def foundIn (tree : Tree) (more : List String) (imports : List (String × String)) (cfg : ToJS.Cfg) (st : St) (roots : List Name) (deps : List Dep) (rt : String) : Found :=
  let all := fileNames st roots
  let N := tree.names
  let F := tree.file
  let T := checkers st roots
  let T := if checkersOK cfg.D T F then T else []
  let calls := (wrappers st roots).filterMap fun (t, ts, f) => if isWrapper F T ts f t then some (ts, f, t) else none
  let renamed := all.filterMap fun (f, n) => if f == n then none else some f
  let known := all.map (·.2) ++ renamed ++ T.map (·.2)
  { tree, calls, checkers := T
    not := more ++ (all.filterMap fun (f, _) => if (N.lookup f).isSome then none else some f) ++
      (renamed.filter fun f => !calls.any (·.2.1 == f)).map (s!"{·}, as the host calls it") ++
      -- a function that is none of the program's
      ((tree.own.map (·.name)).filter (!known.contains ·)) ++
      -- an import of something else than the runtime, as `rt`, and the files that gen wrote
      (imports.filterMap fun (g, p) => if if g == "rt" then p == rt else deps.any (·.path == p) then none else some s!"the import of {p}") ++
      -- what the host calls, it has to find
      ((roots.filterMap fun r => (st.plain.toList.lookup r).filter fun f => !tree.exports.contains f).map (s!"{·}, which isn't exported")) }

/-- What the file `f` is found to be. -/
def examine (f : TsFile) (cfg : ToJS.Cfg) (st : St) (roots : List Name) (deps : List Dep := []) (rt : String := "./rt.ts") : Found :=
  let tree := treeOf cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) st.plain.toList f (fileNames st roots) deps
  let more := f.odd ++ if f.qualifiers.contains "rt" && !f.imports.any (·.1 == "rt") then ["no import of the runtime"] else []
  foundIn tree more f.imports cfg st roots deps rt

/-- The same of a text, as it reads. -/
def readFile (text : String) (cfg : ToJS.Cfg) (st : St) (roots : List Name) (deps : List Dep := []) (rt : String := "./rt.ts") : Found :=
  let (tree, unread) := readTree cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) st.plain.toList text (fileNames st roots) deps
  let imports := importsOf text
  let own := tree.own.map (·.name)
  let more := unread ++ twice own ++ strays text ++ ((parts text).filterMap fun | .import_ l => if (importOf l).isSome then none else some l | _ => none) ++
    twice (imports.map (·.1)) ++
    (if (functionTexts text).any (fun t => (t.splitOn "rt.").length > 1) && !imports.any (·.1 == "rt") then ["no import of the runtime"] else []) ++
    ((imports.filter fun (g, _) => own.contains g).map fun (g, _) => s!"{g}, which is the name of a function and of an import; rename the function")
  foundIn tree more imports cfg st roots deps rt

/-- What of the text of `f` doesn't read as `f`. -/
def misread (f : TsFile) : List String :=
  let text := f.text
  let (own, unread) := readFunctions text
  let fns := f.functions
  unread ++ strays text ++ (if importsOf text == f.imports then [] else ["the imports"]) ++
    (if own.length == fns.length then [] else ["the functions"]) ++
    (own.zip fns).filterMap fun (g, h) => if g.name == h.name && g.args == h.args && Check.Read.oneSs (g.body.map (Check.Read.mapS erase)) h.body then none else some s!"{h.name}, as it is read"

/-- Declares a file, and what it imports, and that each function that its names name is written; the file, its names, those of what it imports, and the proof of `Linked`. -/
partial def declareFile (C P : Expr) (kb : Name) (tails : Array Expr) (t : Tree) : MetaM (Expr × Expr × Expr × Expr) := do
  let .mk own exports N files := t
  let tFuncs := mkApp (mkConst ``List [0]) (mkConst ``Fun)
  let tFiles := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``File)
  let tNames := toTypeExpr Names'
  let tNamed := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) tNames
  let mut fs := mkApp (mkConst ``List.nil [0]) tFiles
  let mut Ns := mkApp (mkConst ``List.nil [0]) tNamed
  let mut all := mkApp2 (mkConst ``LinkedAll.nil) C P
  for (g, t) in files.reverse do
    let (f, n, _, pf) ← declareFile C P (kb ++ `imports ++ g.toName) tails t
    all := mkAppN (mkConst ``LinkedAll.cons) #[C, P, mkStrLit g, f, n, fs, Ns, pf, all]
    fs := mkApp3 (mkConst ``List.cons [0]) tFiles (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``String) (mkConst ``File) (mkStrLit g) f) fs
    Ns := mkApp3 (mkConst ``List.cons [0]) tNamed (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``String) tNames (mkStrLit g) n) Ns
  let args := #[toExpr own, toExpr exports, fs]
  let decl (n : Name) (type value : Expr) := addDecl <| .defnDecl { name := kb ++ n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  decl `functions tFuncs args[0]!
  let F := mkAppN (mkConst ``File.mk) (args.set! 0 (mkConst (kb ++ `functions)))
  decl `file (mkConst ``File) F
  decl `names tNames (toExpr N)
  let FE := mkConst (kb ++ `file); let NE := mkConst (kb ++ `names)
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let n := tails.size - 1
  let chunk := 20
  let args := #[C, NE, Ns, FE, mkApp (mkConst ``reserved) FE]
  let mut pf := mkAppN (mkConst ``written_nil) args
  let mut parts := []
  for i in ((List.range ((n + chunk - 1) / chunk)).map (· * chunk)).reverse do
    let k := min chunk (n - i)
    let name := kb ++ (`written).appendIndexAfter i
    let is := mkAppN (mkConst ``writtenUpTo) (args ++ #[toExpr k, tails[i]!])
    parts := { name, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) is (mkConst ``Bool.true), value := refl } :: parts
    pf := mkAppN (mkConst ``written_upTo) (args ++ #[toExpr k, tails[i]!, mkConst name, pf])
  Kernel.addThms parts
  let mk := mkAppN (mkConst ``Linked.mk) #[C, P, F.getAppArgs[0]!, F.getAppArgs[1]!, F.getAppArgs[2]!, NE, Ns]
  let .forallE _ tFree (.forallE _ tH _ _) _ ← inferType mk | throwError "Linked.mk: unexpected type"
  Kernel.addThm { name := kb ++ `file_free, levelParams := [], type := tFree, value := refl }
  Kernel.addThm { name := kb ++ `file_written, levelParams := [], type := tH, value := pf }
  Kernel.addThm { name := kb ++ `linked, levelParams := [], type := mkAppN (mkConst ``Linked) #[C, P, FE, NE], value := mkApp3 mk (mkConst (kb ++ `file_free)) (mkConst (kb ++ `file_written)) all }
  return (FE, NE, Ns, mkConst (kb ++ `linked))

/-- Proves the theorems of the roots, about the functions of the file `f`: their names, and what of the file is not as the proofs say. -/
def proveFile (f : TsFile) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (key : Name := .anonymous) (deps : List Dep := []) (rt : String := "./rt.ts") (look := false) : MetaM (List Name × List String) := do
  let t0 ← IO.monoMsNow
  let kb := base ++ key
  let { tree, calls, checkers, not } := examine f cfg st pubRoots deps rt
  let not := not ++ misread f
  let N := tree.names
  smallLog s!"typescript: compared in {(← IO.monoMsNow) - t0} ms"
  if look || N.isEmpty then return ([], not)
  declareCfg cfg kb
  let P := mkConst (base ++ `prog); let C := mkConst (kb ++ `cfg)
  let tt := mkConst ``Bool.true
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) tt
  let isTrue (b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b tt
  let some (.defnInfo pv) := (← getEnv).find? (base ++ `prog) | throwError "no {base ++ `prog}"
  let mut tails := #[pv.value]
  while tails.back!.isAppOfArity ``List.cons 3 do tails := tails.push tails.back!.appArg!
  let FE := mkConst (kb ++ `file); let NE := mkConst (kb ++ `names)
  let hL ← withOptions (Elab.async.set · false) do
    let (_, _, Ns, hL) ← declareFile C P kb tails tree
    addDecl <| .defnDecl { name := kb ++ `calls, levelParams := [], type := toTypeExpr (List (List Ty × String × String)), value := toExpr calls, hints := .abbrev, safety := .safe }
    addDecl <| .defnDecl { name := kb ++ `checkers, levelParams := [], type := toTypeExpr Checkers, value := toExpr checkers, hints := .abbrev, safety := .safe }
    let T := mkConst (kb ++ `checkers)
    Kernel.addThm { name := kb ++ `file_calls, levelParams := [], type := isTrue (mkApp3 (mkConst ``wrappersOK) FE T (mkConst (kb ++ `calls))), value := refl }
    Kernel.addThm { name := kb ++ `file_checks, levelParams := [], type := isTrue (mkApp3 (mkConst ``checkersOK) (mkConst (kb ++ `types)) T FE), value := refl }
    -- that the whole program translates is part of what the kernel has just worked out
    unless (← getEnv).contains (kb ++ `hasJS) do
      let lem := mkAppN (mkConst ``written_isSome) #[C, NE, Ns, FE, mkApp (mkConst ``reserved) FE, P]
      let .forallE _ tD (.forallE _ _ tJ _) _ ← inferType lem | throwError "written_isSome: unexpected type"
      Kernel.addThm { name := kb ++ `shapes, levelParams := [], type := tD, value := refl }
      Kernel.addThm { name := kb ++ `hasJS, levelParams := [], type := tJ, value := mkApp2 lem (mkConst (kb ++ `shapes)) (mkConst (kb ++ `file_written)) }
    return hL
  smallLog s!"typescript: the file is what was proved ({N.length} functions) in {(← IO.monoMsNow) - t0} ms"
  let D := mkConst (kb ++ `types)
  -- each theorem finds its function's name by where it is, given once that the names differ: `lookup` compares strings, all that stand before it
  let differ := kb ++ `file_names
  addNames differ (mkConst ``String) NE (N.map (·.1))
  let at_ : Std.HashMap String Nat := .ofList (N.map (·.1)).zipIdx
  let thms ← proveRoots "typescript.file" (· ++ `typescript ++ `file) base st roots
    { ty := mkForall `k .default (mkConst ``Nat) (mkForall `vs .default (mkApp (mkConst ``List [0]) (mkConst ``Val)) (mkApp (mkConst ``Option [0]) (mkConst ``Val)))
      fits := fun o t h => mkAppN (mkConst ``HostFns) #[held t, o, D, h]
      none := (noHost, mkAppN (mkConst ``HostFns.none) #[held noTypes, D, noHost]) }
    fun x => do
      let some i := at_[x.f.name]? | return none
      let some (_, n) := N[i]? | return none
      let hn := lookupAt differ (mkConst ``String) NE i x.f.name (mkStrLit n)
      let pf := mkAppN (mkConst ``text_ok) #[held x.types, x.o, C, P, NE, FE, x.host, mkConst ((Name.num (kb ++ `types) 0).str "ok"), x.fits, mkConst (kb ++ `hasJS), hL,
        mkStrLit x.f.name, mkStrLit n, toExpr x.f.params, qE x.f.code, toExpr x.f.sig.1, toExpr x.f.sig.2, x.vs, x.v, hn, refl, x.hf, x.hS, x.hv]
      -- it is said under the name that the host calls
      let some i := calls.findIdx? (·.2.2 == n) | return some pf
      let some (k, w, _) := calls[i]? | return some pf
      let hi := mkApp2 (mkConst ``Eq.refl [1]) (toTypeExpr (Option (List Ty × String × String))) (toExpr (some (k, w, n)))
      let hw := mkAppN (mkConst ``wrapper_at) #[FE, mkConst (kb ++ `checkers), mkConst (kb ++ `calls), toExpr k, mkStrLit w, mkStrLit n, toExpr i, mkConst (kb ++ `file_calls), hi]
      return some <| mkAppN (mkConst ``wrapped_ok) #[held x.types, D, mkConst (kb ++ `checkers), toExpr x.f.sig.1, x.vs, FE, x.host, toExpr x.f.sig.2, x.v, mkStrLit n, mkStrLit w,
        mkConst (kb ++ `shapes), mkConst (kb ++ `file_free), mkConst (kb ++ `file_checks), pf, hw]
  return (thms, not)
where
  /-- How values are held, given the types of the host's functions: what those return is `HostFns`'s to say. -/
  held (types : Expr) : Expr := mkApp2 (mkConst ``JHost.mk) types (mkLambda `k .default (mkConst ``Nat) (mkLambda `τ .default (mkConst ``Ty)
    (mkLambda `ws .default (mkApp (mkConst ``List [0]) (mkConst ``J)) (mkApp (mkConst ``Option.none [0]) (mkConst ``J)))))
  noHost := mkLambda `k .default (mkConst ``Nat) (mkLambda `vs .default (mkApp (mkConst ``List [0]) (mkConst ``Val)) (mkApp (mkConst ``Option.none [0]) (mkConst ``Val)))

end Leanto.Backend.TypeScript
