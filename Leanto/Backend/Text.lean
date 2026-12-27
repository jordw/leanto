import Leanto.Backend.Host
import Leanto.Backend.Check.World
import Leanto.Backend.Check.Quote
import Leanto.Backend.TypeScript.TSPrint
/-!
# From the text of a file to a theorem of each exported function

For every language with a model whose file is compared with the trees that the proofs are about (File.lean): what it is compared
with, the kernel's comparison, and the theorems, which are then about the functions that the text reads as.
-/
namespace Leanto.Backend.Text
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree

deriving instance ToExpr for Shape
deriving instance ToExpr for Leanto.Backend.Go.Kind
deriving instance ToExpr for Data
deriving instance ToExpr for Spelling
deriving instance ToExpr for Unit'

/-! ## The files that a file imports

Each function and type of an imported file has, there and where it is used, a name that begins with the file's path: the
functions of all of the files are one module's. -/

/-- A file that a file imports, as gen wrote it: its path, its text, the names there of the Lean functions that it has, what each
function there calls, in order, the names that no variable there was given, and what the file imports itself. -/
inductive Dep where
  | mk (path : String) (text : String) (names : List (Name × String)) (calls : List (String × List String)) (used : List String) (deps : List Dep)
  deriving Inhabited
def Dep.path : Dep → String | .mk p .. => p
def Dep.text : Dep → String | .mk _ t .. => t
partial def Dep.all (d : Dep) : List Dep := match d with | .mk _ _ _ _ _ ds => d :: ds.flatMap Dep.all
/-- The files, each once. -/
def allOf (deps : List Dep) : List Dep := (deps.flatMap Dep.all).foldl (fun ds d => if ds.any (·.path == d.path) then ds else ds ++ [d]) []

/-- `known`, and the functions that those call: the n-th call of one, here and in the other file, is of the same function. (That
finds the names of those that have none in Lean. Whether each is right is for the check to say.) -/
partial def pairUp (P : Prog) (calls : List (String × List String)) (known : List (String × String)) : List (String × String) :=
  let new := known.flatMap fun (f, n) => match P.find? (·.1 == f), calls.lookup n with
    | some (_, _, e), some ns => let fs := callsOf e; if fs.length == ns.length then fs.zip ns else []
    | _, _ => []
  let all := new.foldl (fun all (f, n) => if (all.lookup f).isSome then all else all ++ [(f, n)]) known
  if all.length == known.length then all else pairUp P calls all
/-- Where each of `names` is, as `at_` says of all. -/
def places (at_ : Table Nat) (names : List String) : Table Nat := .of (names.filterMap fun n => (at_.lookup n).map (n, ·))
/-- Where each function is. -/
def whereIs (names : List String) : Table Nat := .of names.zipIdx
/-- An imported file's names of the program's functions, its own and those of what it imports. `own`: the functions that it has;
`name`: what one is called, by the file's path. -/
partial def Dep.units (P : Prog) (lean : List (Name × String)) (own : String → List String) (at_ : Table Nat) (name : String → String → String) : Dep → List (String × Unit')
  | .mk path _ ns calls used ds =>
    let subs := ds.map (·.units P lean own at_ name)
    let have_ := own path
    let mine := (pairUp P calls (lean.filterMap fun (l, f) => (ns.lookup l).map (f, ·))).map (fun (f, n) => (f, name path n)) |>.filter (have_.contains ·.2)
    let theirs := subs.flatMap fun us => (us.head?.map (·.2.fns.list)).getD []
    (path, { own := places at_ have_, fns := .of (mine ++ theirs.filter fun (f, _) => (mine.lookup f).isNone), used }) :: subs.flatten

/-- The names of the program's functions in a file, and the units: the file, and those that it imports. `fns`: the names in it, by the
printer; `mine`: the functions that it has; `theirs`: those of a file that it imports, by its path; `name`: as in `Dep.units`; `used`: the names
that no variable in it was given. -/
def unitsOf (P : Prog) (st : St) (deps : List Dep) (fns : List (String × String)) (mine : List String) (theirs : List (String × List String)) (name : String → String → String)
    (used : List String) : List (String × String) × List Unit' :=
  let at_ := whereIs (mine ++ theirs.flatMap (·.2))
  let units := deps.flatMap (·.units P st.plain.toList (fun p => (theirs.lookup p).getD []) at_ name)
  let direct := deps.flatMap fun d => ((units.lookup d.path).map (·.fns.list)).getD []
  let here := fns.filter fun (_, n) => mine.contains n
  let fns := here ++ direct.filter fun (f, _) => (here.lookup f).isNone
  (fns, { own := places at_ mine, fns := .of fns, used } :: (units.foldl (fun us u => if us.any (·.1 == u.1) then us else us ++ [u]) []).map (·.2))

/-! A file calls another file's function `f` as `alias.f`: that is one word here, the file's path, `.` and `f`. -/

open Check.Read (X S Tok Word)
/-- The name that `s` begins with. -/
def nameOf (s : String) : String := String.ofList (s.toList.takeWhile fun c => c.isAlphanum || c == '_')
def pathed (path x : String) : String := if path.isEmpty then x else path ++ "." ++ x
/-- `alias.x` as one word, if `alias` is a file's name. -/
def join (aliases : List (String × String)) (prev : Word) : List Tok → List Tok
  | a :: d :: b :: ts => match a.w, d.w, b.w with
    | .word x, .sym ".", .word y => match if prev == .sym "." then none else aliases.lookup x with
      | some p => { a with w := .word (pathed p y) } :: join aliases b.w ts
      | none => a :: d :: join aliases d.w (b :: ts)
    | _, _, _ => a :: join aliases a.w (d :: b :: ts)
  | ts => ts
termination_by ts => ts.length
/-- `f` of every part of an expression, the inner ones first. -/
partial def mapX (f : X → X) (e : X) : X :=
  let m := mapX f
  f <| match e with
  | .un o e => .un o (m e) | .bin o a b => .bin o (m a) (m b) | .cond q a b => .cond (m q) (m a) (m b)
  | .call f es => .call (m f) (es.map m) | .mem e f => .mem (m e) f | .idx e i => .idx (m e) (m i) | .slice e i j => .slice (m e) (m i) (m j)
  | .tup es => .tup (es.map m) | .arr es => .arr (es.map m) | .dots e => .dots (m e) | .kw f e => .kw f (m e) | .new c es => .new c (es.map m)
  | .obj c fs => .obj c (fs.map fun (f, e) => (f, m e)) | .isA e cs y => .isA (m e) cs y | .cast t e => .cast t (m e) | .isNull e => .isNull (m e)
  | .id _ | .int .. | .chr _ | .str _ | .sym _ | .cls _ => e
/-- `g` of the names of functions and types. -/
def renameX (g : String → String) : X → X := mapX fun
  | .id x => .id (g x) | .new c es => .new (g c) es | .obj c fs => .obj (g c) fs | .isA e cs y => .isA e (cs.map g) y | .cast t e => .cast (g t) e | .cls c => .cls (g c) | e => e
/-- `f` of every expression. -/
partial def mapS (f : X → X) : S → S
  | .decl x t e => .decl x t (e.map f) | .set x e => .set x (f e) | .setF x g e => .setF x g (f e)
  | .ret e => .ret (f e) | .cont => .cont | .run e => .run (f e)
  | .block b => .block (b.map (mapS f)) | .loop b => .loop (b.map (mapS f))
  | .ifS q a b => .ifS (f q) (a.map (mapS f)) (b.map (mapS f))
  | .switch e cs d => .switch (f e) (cs.map fun (ls, y, b) => (ls.map f, y, b.map (mapS f))) (d.map (·.map (mapS f)))
/-- The variables that statements declare, or give a value. -/
partial def declaredIn (ss : List S) : List String := ss.flatMap fun
  | .decl x _ _ | .set x _ => [x] | .block b | .loop b => declaredIn b
  | .ifS q a b => (match q with | .isA _ _ (some y) => [y] | _ => []) ++ declaredIn a ++ declaredIn b
  | .switch _ cs d => cs.flatMap (fun (_, y, b) => y.toList ++ declaredIn b) ++ declaredIn (d.getD []) | _ => []

/-! ## The program that it is compared with -/

mutual
/-- The variables that statements declare. -/
def bound : List JS → List String
  | [] => []
  | s :: ss => (match s with
    | .const x .. | .decl x _ | .set x _ => [x]
    | .block b => bound b
    | .ifS _ a b => bound a ++ bound b
    | .switch _ cs d => boundC cs ++ bound d
    | _ => []) ++ bound ss
def boundC : List (String × List JS) → List String | [] => [] | (_, b) :: cs => bound b ++ boundC cs
end
/-- How the names of the program, and `more` that a tree may start a new name with, are written, as tables. -/
def spelling (w : Check.World) (js : JProg) (var : String → String) (more : List String := []) : Spelling :=
  let used : Std.HashSet String := Id.run do
    let mut out : Std.HashSet String := .ofList more
    for (_, f) in js do
      for x in f.params ++ bound f.body do out := out.insert x
    for (_, d) in w.types do for (k, fs) in d.ctors do
      out := out.insert k
      for (f, _) in fs do out := out.insert f
    return out
  let names := used.toList.mergeSort (· ≤ ·)
  let table (h : String → String) := names.filterMap fun x => if h x == x then none else some (x, h x)
  ⟨table var, .of (table w.field), .of (table w.variant)⟩
/-- Those that are there more than once. -/
def twice (xs : List String) : List String := (xs.zipIdx.filterMap fun (x, i) => if (xs.take i).contains x then some s!"{x}, again" else none)

/-! ## The theorems -/

/-- `lem`, given its first arguments by their names: `args`, which has no others. -/
def named (lem : Name) (args : List (Name × Expr)) : MetaM Expr := do
  let rec go (e : Expr) (n : Nat) : Expr → MetaM Expr
    | .forallE x _ b _ => match args.lookup x.eraseMacroScopes with
      | some a => go (mkApp e a) (n + 1) b
      | none => if n == args.length then return e else throwError "{lem} has the argument {x}, which it wasn't given"
    | _ => return e
  go (mkConst lem) 0 (← inferType (mkConst lem))
/-- What `lem` asks for by the names `ask`, where it has the arguments `args`. -/
def asks (lem : Name) (args : List (Name × Expr)) (ask : List Name) : MetaM (List Expr) := do
  let (xs, _, _) ← forallMetaTelescope (← inferType (mkConst lem))
  let named (n : Name) : MetaM Expr := do
    for x in xs do if (← x.mvarId!.getDecl).userName.eraseMacroScopes == n then return x
    throwError "{lem} has no {n}"
  for (n, v) in args do (← named n).mvarId!.assign v
  ask.mapM fun n => do instantiateMVars (← inferType (← named n))

/-- What a language's theorem about a file is made with. -/
structure Of where
  /-- the language, in the theorems' names -/
  code : Name
  /-- its operations -/
  lang : Name
  /-- the model's values; how they are held (`Tree.holds`), by the names that a module has; those, and whether they are right -/
  val : Name
  holds : Name
  world : Name
  worldOk : Name
  /-- what a file was read as -/
  fn : Expr
  /-- what holds of a file, and of a function that only calls another: `areWrappers` of the list, and that of its first and of the others -/
  textOk : Name
  wrapped : Name × Name × Name × Name
  /-- what is made of a function's theorem at the end, where that takes a model's word for the runtime's functions -/
  real : Option Name := none
/-- A file as terms. -/
structure Terms where
  /-- the names of the program's functions in the file: what `W` says of them -/
  fns : Table String
  world : Expr
  /-- the functions' types: what `W` says of them -/
  sigs : Table (List Ty × Ty)
  /-- what `textOk` knows by a name of its own (`cx`): its type, and what it is -/
  known : List (Name × Expr × Expr)
  /-- the comparison, from those (constants, in their order) and the functions that were read -/
  agrees : Array Expr → Expr → Expr
  files : List Unit'
  functions : Expr
  /-- the wrappers: the other function, the name that the host calls, and what `areWrappers` has of one: that, and its parts -/
  calls : List (String × String × Expr × Array Expr)
  callsT : Expr
  /-- what `areWrappers` is given before the functions, from `known` and `W`; and what else `wrapped` asks, by name -/
  callsWith : Array Expr → Expr → Array Expr := fun _ _ => #[]
  callsAsk : List Name := []
  /-- of `known`, what `textOk` has no need of -/
  callsKnow : List Name := []
  /-- what else `textOk` asks about the file, by the names that it has there; from `known` and that the names are right -/
  facts : Array Expr → Expr → List (Name × Expr)

def isTrue (b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``Bool.true)
def listE (t : Expr) (es : List Expr) : Expr := es.foldr (mkApp3 (mkConst ``List.cons [0]) t) (mkApp (mkConst ``List.nil [0]) t)
/-- How values are held, given the types of the host's functions: what those return is `HostFns`'s to say. -/
def held (types : Expr) : Expr := mkApp2 (mkConst ``JHost.mk) types (mkLambda `k .default (mkConst ``Nat) (mkLambda `τ .default (mkConst ``Ty)
  (mkLambda `ws .default (mkApp (mkConst ``List [0]) (mkConst ``J)) (mkApp (mkConst ``Option.none [0]) (mkConst ``J)))))

/-- That `names` differ, which are `out` and the `name` of each of `M`. -/
def differ (names : List String) (out name M : Expr) : Expr :=
  let str := mkConst ``String; let t := match M.getAppArgs[0]? with | some t => t | none => str
  let l := mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) (toTypeExpr (List String)) (toTypeExpr (List String)) (toTypeExpr (List String))
    (mkApp2 (mkConst ``instHAppendOfAppend [0]) (toTypeExpr (List String)) (mkApp (mkConst ``List.instAppend [0]) str)) out (mkApp4 (mkConst ``List.map [0, 0]) t str name M)
  mkApp4 (mkConst ``Names.nodup_of) l (toExpr (names.map (·.toList))) (rflOf (toTypeExpr (List String)) l) (rflOf (mkConst ``Bool) (mkConst ``Bool.true))

/-- The kernel's comparison, `<rb>.file_written`, beside which it checks `others`, which rest on nothing here; and, for all languages
with this configuration, that the program translates. -/
def proveWritten (base kb rb : Name) (C A U : Expr) (others : List TheoremVal) : MetaM Unit := do
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let some (.defnInfo pv) := (← getEnv).find? (base ++ `prog) | throwError "no {base ++ `prog}"
  let mut tails := #[pv.value]
  while tails.back!.isAppOfArity ``List.cons 3 do tails := tails.push tails.back!.appArg!
  let args := #[C, A, U]
  let n := tails.size - 1
  -- (what the names are is worked out again in each: fewer functions make more work in all, and parts that end sooner side by side)
  let chunk := 20
  let mut pf := mkAppN (mkConst ``written_nil) args
  let mut parts := []
  for i in ((List.range ((n + chunk - 1) / chunk)).map (· * chunk)).reverse do
    let k := min chunk (n - i)
    let name := rb ++ (`written).appendIndexAfter i
    parts := { name, levelParams := [], type := isTrue (mkAppN (mkConst ``writtenUpTo) (args ++ #[toExpr k, tails[i]!])), value := refl } :: parts
    pf := mkAppN (mkConst ``written_upTo) (args ++ #[toExpr k, tails[i]!, mkConst name, pf])
  Kernel.addThms (others ++ parts)
  let lem := mkAppN (mkConst ``written_isSome) (args ++ #[mkConst (base ++ `prog)])
  let .forallE _ tD (.forallE _ tH tJ _) _ ← inferType lem | throwError "written_isSome: unexpected type"
  Kernel.addThm { name := rb ++ `file_written, levelParams := [], type := tH, value := pf }
  unless (← getEnv).contains (kb ++ `hasJS) do
    Kernel.addThm { name := kb ++ `shapes, levelParams := [], type := tD, value := refl }
    Kernel.addThm { name := kb ++ `hasJS, levelParams := [], type := tJ, value := mkApp2 lem (mkConst (kb ++ `shapes)) (mkConst (rb ++ `file_written)) }

/-- The exported functions, by the names under which they are called (`pub`), with no theorem in `thms`: each needs its own, or its
twin's where it is the twin that is called. `calls`: those that only call another, which has the function's theorem. -/
def missing (code : Name) (fns : List (String × String)) (st : St) (pub : List (String × String)) (thms : List Name) (calls : List (String × String) := []) : List String :=
  pub.filterMap fun (f, p) =>
    let called := if fns.lookup f == some p || calls.any (fun (q, n) => q == p && fns.lookup f == some n) then some f else st.twins.lookup f
    let proved := called.any fun g => st.plain.toList.any fun (l, n) => n == g && thms.contains (l ++ code ++ `file)
    if proved then none else some s!"{p}, which has no theorem"

/-- The theorems of the roots, about the functions of the file `T`. -/
def prove (L : Of) (T : Terms) (cfg : ToJS.Cfg) (base kb : Name) (st : St) (roots : List Name) : MetaM (List Name) := do
  let t0 ← IO.monoMsNow
  TypeScript.declareCfg cfg kb
  let rb := kb ++ L.code
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let decl (n : Name) (type value : Expr) : MetaM Expr := do
    addDecl <| .defnDecl { name := rb ++ n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
    return mkConst (rb ++ n)
  let C := mkConst (kb ++ `cfg); let P := mkConst (base ++ `prog); let D := mkConst (kb ++ `types)
  withOptions (Elab.async.set · false) do
  let W ← decl `world (mkConst L.world) T.world
  let mut known := #[]
  for (n, t, v) in T.known do known := known.push (n, ← decl n t v)
  let U ← decl `files (toTypeExpr (List Unit')) (toExpr T.files)
  let F ← decl `functions (mkApp (mkConst ``List [0]) L.fn) T.functions
  let A ← decl `agrees (mkConst ``Agrees) (T.agrees (known.map (·.2)) F)
  let hW := mkConst (rb ++ `world_ok)
  proveWritten base kb rb C A U [{ name := rb ++ `world_ok, levelParams := [], type := isTrue (mkApp (mkConst L.worldOk) W), value := refl }]
  smallLog s!"{L.code}: the kernel compared the file ({T.fns.list.length} functions) in {(← IO.monoMsNow) - t0} ms"
  -- what every root's theorem uses, once
  let file := [(`C, C), (`P, P), (`files, U), (`W, W), (`fns, F)] ++ known.toList
  let tFns := toTypeExpr (Table String)
  let facts := (`hM, mkApp3 (mkConst ``List.Mem.head [0]) tFns (toExpr T.fns) (toExpr (T.files.drop 1 |>.map (·.fns)))) :: T.facts (known.map (·.2)) hW
  let mut shared := []
  let mut batch : List TheoremVal := []
  let ours := file.filter (!T.callsKnow.contains ·.1)
  for (n, v) in facts, type in ← asks L.textOk ours (facts.map (·.1)) do
    shared := (n, mkConst (rb ++ n)) :: shared
    batch := { name := rb ++ n, levelParams := [], type, value := v } :: batch
  -- the wrappers, all in one: what the names are is worked out once
  let (are, first, others, ok) := L.wrapped
  let calls := T.calls.map (·.2.2.1)
  let pre := T.callsWith (known.map (·.2)) W
  let mut wraps := []
  if !calls.isEmpty then
    batch := { name := rb ++ `wrappers_ok, levelParams := [], type := isTrue (mkAppN (mkConst are) (pre ++ #[F, listE T.callsT calls])), value := refl } :: batch
    let mut pf := mkConst (rb ++ `wrappers_ok)
    let mut rest := calls
    for (n, p, _, x) in T.calls do
      let tl := listE T.callsT (rest.drop 1)
      wraps := (n, p, mkAppN (mkConst first) (pre ++ #[F] ++ x ++ #[tl, pf])) :: wraps
      pf := mkAppN (mkConst others) (pre ++ #[F, rest.head!, tl, pf])
      rest := rest.drop 1
  Kernel.addThms batch
  let vals := mkApp (mkConst ``List [0]) (mkConst L.val)
  let S := mkApp (mkConst L.holds) W
  let noHost := mkLambda `k .default (mkConst ``Nat) (mkLambda `vs .default vals (mkApp (mkConst ``Option.none [0]) (mkConst L.val)))
  let lang := mkConst L.lang
  let wrappers := wraps
  let found {α} [ToExpr α] (a : α) : Expr := let t := toTypeExpr α; rflOf (mkApp (mkConst ``Option [0]) t) (mkApp2 (mkConst ``Option.some [0]) t (toExpr a))
  TypeScript.proveRoots s!"{L.code}.file" (· ++ L.code ++ `file) base st roots
    { ty := mkForall `k .default (mkConst ``Nat) (mkForall `vs .default vals (mkApp (mkConst ``Option [0]) (mkConst L.val)))
      fits := fun o t h => mkAppN (mkConst ``HostFns) #[mkConst L.val, lang, held t, o, D, S, h]
      none := (noHost, mkAppN (mkConst ``HostFns.none) #[mkConst L.val, lang, held TypeScript.noTypes, D, S, noHost]) }
    fun x => do
      let some n := T.fns.lookup x.f.name | return none
      let some sig := T.sigs.lookup x.f.name | return none
      let hg := found n; let hsig := found sig
      let pf ← named L.textOk (ours ++ shared ++ [(`J0, held x.types), (`O, x.o), (`h, x.host), (`hT, mkConst ((Name.num (kb ++ `types) 0).str "ok")), (`hh, x.fits), (`hJ, mkConst (kb ++ `hasJS)), (`hW, hW),
        (`H, mkConst (rb ++ `file_written)), (`f, mkStrLit x.f.name), (`g, mkStrLit n), (`ps, toExpr x.f.params), (`b, qE x.f.code), (`ts, toExpr x.f.sig.1), (`r, toExpr x.f.sig.2), (`vs, x.vs), (`v, x.v),
        (`hf, x.hf), (`hS, x.hS), (`hg, hg), (`hsig, hsig), (`hv, x.hv)])
      -- of a twin it is said under the name that the host calls
      let mut (pf, p) := (pf, n)
      if let some (_, p', hw) := wrappers.find? (·.1 == n) then
        p := p'
        pf ← named ok <| (file ++ shared ++ [(`hW, hW)]).filter (T.callsAsk.contains ·.1) ++ [(`J0, held x.types), (`D, D), (`W, W), (`fns, F), (`h, x.host), (`ts, toExpr x.f.sig.1), (`r, toExpr x.f.sig.2), (`vs, x.vs), (`v, x.v), (`f, mkStrLit p), (`t, mkStrLit n), (`hw, hw), (`H, pf)]
      let some real := L.real | return some pf
      return some (← named real (file.filter ([`W, `fns, `cs].contains ·.1) ++ [(`J0, held x.types), (`D, D), (`h, x.host), (`ts, toExpr x.f.sig.1), (`r, toExpr x.f.sig.2), (`vs, x.vs), (`v, x.v), (`f, mkStrLit p), (`H, pf)]))

end Leanto.Backend.Text
