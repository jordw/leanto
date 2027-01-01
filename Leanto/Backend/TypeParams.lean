import Leanto.Frontend.Translate
import Leanto.Backend.Data
/-!
# The type parameters of users' types, as the languages have them

Their names, and what each stands for. TypeScript, Python, Java and Ruby hold an option as the value or null, and an option of what is null
itself (an option, a list, a map) in a box: so a field `Option α` holds an `α` at `Nat`, and a box at `Option Nat`, and one declaration in
terms of `α` can't say both. Where a file uses a type at both kinds, its parameter stands for what an option of `α` *holds*:
`Cell<A> { v: A | null }` is used as `Cell<bigint>` and as `Cell<Some<…>>`. If it has fields of `α` itself too, it gets a second parameter.
That is only for type checkers and compilers; no value is another.
-/
namespace Leanto.Backend.TypeParams
open Lean Meta Leanto.Frontend Leanto.Backend.Go

/-! ## What a parameter stands for -/

/-- What of a parameter `α` a type's declaration mentions: `α` itself, and what an `Option α` holds, where that is another type. -/
structure Way where
  whole : Bool := true
  held : Bool := false
  deriving Inhabited, BEq
/-- By type, the parameters (of those that are types) of the ones that have another way than most. -/
abbrev Ways := List (Name × List Way)

/-- What the printers go by: `Ways`; the names of the file's types, which no new name of a parameter may hide; and of the type that is
being declared, what its parameters stand for, and which of them no field mentions. -/
structure Now where
  ways : Ways := []
  types : List String := []
  here : List Way := []
  idle : List Bool := []
  /-- The names of other files' types, which are written over those here: no type parameter has one. -/
  apart : List String := []
  /-- Types of other files whose names are also another type's here: what they are called till the text names those files. -/
  called : List (Name × Name) := []
  deriving Inhabited
initialize now : EnvExtension Now ← registerEnvExtension (pure {})

/-- The name that a type is written by in the file that is printed: the last part of its own, but for `called`. -/
def calledAs : MetaM (Name → Name) := do
  let s := now.getState (← getEnv)
  return fun c => (s.called.lookup c).getD c

/-- A field's type, as far as it matters here. -/
inductive Sh where
  | par (i : Nat) | opt (of : Sh) | user (c : Name) (args : List Sh) | some (parts : List Sh)

partial def shOf (ps : List FVarId) (t : Expr) : MetaM Sh := do
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do return .some ((← shOf ps b) :: (← xs.toList.mapM fun x => do shOf ps (← inferType x)))
  if let .fvar x := t then return match ps.idxOf? x with | .some i => .par i | none => .some []
  let as ← (← typeArgs t).mapM (shOf ps)
  match t.getAppFn.constName?, as with
  | .some ``Option, [a] => return .opt a
  | .some c, _ => return if [``List, ``Array, ``Prod, ``Map, ``Set].contains c then .some as else .user c as
  | none, _ => return .some as

/-- The fields' types of `c`, in terms of its parameters. -/
def fieldsOf (c : Name) : MetaM (List Sh) := do
  let .some (.inductInfo iv) := (← getEnv).find? c | return []
  return (← iv.ctors.mapM fun cn => do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ps ← (ys.toList.take iv.numParams).filterM fun x => return (← inferType x).isSort
      (← dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do shOf (ps.map (·.fvarId!)) (← inferType y)).flatten

/-- Whether the type mentions the parameter `i` itself, or with `held`, what an option of it holds; `of`: what other types' parameters stand
for. `inside`: it is what an option holds. -/
partial def Sh.has (of : Name → Nat → Way) (held : Bool) (i : Nat) (inside : Bool := false) : Sh → Bool
  | .par j => held == inside && i == j
  | .opt t => t.has of held i true
  | .some ts => ts.any (·.has of held i)
  | .user c as => as.zipIdx.any fun (a, j) => ((of c j).whole && a.has of held i) || ((of c j).held && a.has of held i true)

/-- The `Ways` of a file that uses the types `types`. `twins`: types with their forms for the host, which print under one name and so have
the same. `theirs`: what the files of the models that it uses have, which counts for the types that those declare, `others`, and not
for one that is in no model, which each file declares for itself. -/
partial def waysOf (types : List Expr) (twins : List (Name × Name)) (theirs : Ways) (others : List Name) : MetaM Ways := do
  let first (c : Name) : Name := ((twins.find? (·.2 == c)).map (·.1)).getD c
  let theirs := theirs.filter fun (c, _) => others.contains (first c)
  let uses ← types.filterMapM fun t => do
    let .some c := t.getAppFn.constName? | return none
    let as ← typeArgs t
    if as.isEmpty || [``List, ``Array, ``Prod, ``Map, ``Set, ``Option].contains c then return none
    return .some (c, ← as.mapM (nullable ·))
  -- (most files have no such use)
  if uses.all fun (_, ns) => !ns.contains true then return theirs
  let cs := (uses.map (·.1)).eraseDups
  let fields ← cs.mapM fun c => return (c, ← fieldsOf c)
  let own := (cs.map first).eraseDups.filter fun c => !others.contains c
  let count (c : Name) : Nat := (uses.filter fun u => first u.1 == c).foldl (fun n u => max n u.2.length) 0
  let of (w : Ways) (c : Name) (i : Nat) : Way := ((w.lookup (first c)).bind (·[i]?)).getD {}
  let any (w : Ways) (held : Bool) (c : Name) (i : Nat) : Bool := fields.any fun (d, fs) => first d == c && fs.any (·.has (of w) held i)
  let rec settle (step : Ways → Ways) (w : Ways) : Ways := let w' := step w; if w' == w then w else settle step w'
  -- which parameters could stand for what an option holds, and of those the ones that a use has at a type with null in it
  let could := settle (fun w => own.map fun c => (c, (List.range (count c)).map fun i => ⟨true, any (w ++ theirs) true c i⟩)) (own.map (·, []))
  let split (c : Name) (i : Nat) : Bool := (of could c i).held && uses.any fun (d, ns) => first d == c && ns[i]?.getD false
  let mine := settle (fun w => own.map fun c => (c, (List.range (count c)).map fun i => if split c i then ⟨any (w ++ theirs) false c i, true⟩ else {}))
    (own.map fun c => (c, (List.range (count c)).map fun i => if split c i then ⟨false, true⟩ else {}))
  let mine := mine.filter (·.2.any (·.held))
  -- a type of another file is declared there as that file's uses have it. Where only options of the parameter are in it, the same text says
  -- what this file needs; else it doesn't
  let mut mine := mine
  for c in (cs.map first).eraseDups.filter others.contains do
    let known := of theirs c
    let new := (List.range (count c)).map fun i =>
      if !(known i).held && any (theirs ++ mine) true c i && uses.any (fun (d, ns) => first d == c && ns[i]?.getD false) then ⟨any (theirs ++ mine) false c i, true⟩ else known i
    if new == (List.range (count c)).map known then continue
    if let some i := (List.range (count c)).find? fun i => let w := new[i]?.getD {}; w != known i && w.whole then
      let p := (((← getEnv).find? c).bind fun k => (List.range (count c)).zip (k.type.getForallBinderNames) |>.lookup i).getD `α
      throwError "{c} is used here with an option, a list or a map for {p}, and it has both {p} and Option {p} in it; its own model never uses it so, and its file says the two as one: have an exported function of its model mention it with such a type too"
    mine := (c, new) :: mine
  return mine ++ theirs ++ twins.filterMap fun (c, tw) => (mine.lookup c).map (tw, ·)

/-- What the printers go by from here on, in a file with these types, of which those in `others` are in other files, as are those in
`taken`, which the file may not name. `called`: see `Now`. -/
def use (w : Ways) (types : List Expr) (others : List Name := []) (taken : List Name := []) (called : List (Name × Name) := []) : MetaM Unit := do
  let env ← getEnv
  let here := (types.filterMap (·.getAppFn.constName?)).eraseDups
  let names (cs : List Name) := cs.flatMap fun c =>
    let n := exported ((called.lookup c).getD c).getString!
    let ctors := match env.find? c with | some (.inductInfo iv) => iv.ctors.map fun k => exported k.getString! | _ => []
    [n, n ++ "Core"] ++ ctors ++ ctors.map (n ++ ·)
  modifyEnv (now.setState · { ways := w, called, types := names here, apart := names (here.filter others.contains ++ taken).eraseDups })
partial def Sh.mentions (i : Nat) : Sh → Bool
  | .par j => i == j
  | .opt t => t.mentions i
  | .some ts | .user _ ts => ts.any (·.mentions i)
/-- The declaration of `c` comes, which has `n` parameters, and `one` constructor or not (Go's union has a method that mentions them all). -/
def declare (c : Name) (n : Nat) (one : Bool) : MetaM Unit := do
  let fs ← fieldsOf c
  modifyEnv (now.modifyState · fun s => { s with here := (s.ways.lookup c).getD [], idle := (List.range n).map fun i => one && !fs.any (·.mentions i) })

/-! ## Names -/

def letters : List (String × String) :=
  [("α", "A"), ("β", "B"), ("γ", "C"), ("δ", "D"), ("ε", "E"), ("ι", "I"), ("κ", "K"), ("π", "P"), ("ρ", "R"), ("σ", "S"), ("τ", "T")]
/-- Letters that were `_` before they had a name here; where a language takes that for a name, one alone is still. -/
def more : List (String × String) :=
  [("ζ", "Z"), ("η", "H"), ("θ", "Q"), ("μ", "M"), ("ν", "N"), ("ξ", "X"), ("ο", "O"), ("υ", "U"), ("φ", "F"), ("χ", "J"), ("ψ", "Y"), ("ω", "W")]
/-- What a language has for a type parameter's name: `_` too, once (TypeScript, Python); `_` where nothing mentions it (Go); neither (Java,
Rust); only what starts with a capital (Ruby's signatures). -/
inductive Style where | blank | unused | plain | capital
  deriving BEq
/-- The names of a type's parameters, no two the same; a Greek letter gets a Latin one. `idle`: which of them no field mentions. -/
def names (style : Style) (s : Now) (ps : List Name) : List String := ps.zipIdx.foldl (init := []) fun out (p, i) =>
  let l := p.eraseMacroScopes.toString
  let n := (letters.lookup l).getD (clean p)
  if n == "_" && style == .unused && s.idle[i]?.getD false then out ++ [n] else
  let n := if n == "_" && !(style == .blank && !out.contains n) then free (fun x => s.types.contains x.toString) ((more.lookup l).getD "T") else n
  let n := if s.apart.contains n then free (fun x => s.types.contains x.toString) n else n
  let n := if style != .capital then n else if n.startsWith "_" then "T" ++ n else n.capitalize
  out ++ [free (fun x => out.contains x.toString) n]
/-- The parameters of the declaration that `declare` said: of `names`, and what an option of them holds. -/
def withHeld (ns : List String) (s : Now) : List (Option String × Option String) := ns.zipIdx.map fun (n, i) =>
  match s.here[i]?.getD {} with
  | ⟨true, true⟩ => (some n, some (free (fun x => (ns ++ s.types).contains x.toString) (n ++ "Held")))
  | ⟨false, true⟩ => (none, some n)
  | _ => (some n, none)

/-- The type parameters in scope, in their order. -/
def inScope : MetaM (List (FVarId × Name)) := do
  let mut out := []
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← instantiateMVars d.type).isSort then out := out ++ [(d.fvarId, d.userName)]
  return out
/-- The name of the parameter `x`; with `held`, of what an option of it holds. -/
def name (style : Style) (x : FVarId) (held : Bool := false) : MetaM String := do
  let ps ← inScope
  let s := now.getState (← getEnv)
  let all := withHeld (names style s (ps.map (·.2))) s
  let (whole, inside) := (all[(ps.map (·.1)).idxOf x]?).getD (none, none)
  return ((if held then inside.or whole else whole.or inside)).getD (clean (← x.getUserName))
/-- The parameters of the type `c`, as its declaration has them. -/
def params (style : Style) (c : Name) (iv : InductiveVal) : MetaM (List String) := do
  forallBoundedTelescope iv.type iv.numParams fun xs _ => do
    let ps ← (← xs.toList.filterM fun x => return (← inferType x).isSort).mapM fun x => x.fvarId!.getUserName
    declare c ps.length (iv.ctors.length == 1)
    let s := now.getState (← getEnv)
    return (withHeld (names style s ps) s).flatMap fun (a, b) => a.toList ++ b.toList

/-- What an option of `t` holds: `ty` writes a type, `var` a parameter, `box` says one in a box, `null` is whether a type has null itself. -/
def contentOf (style : Style) (var : String → α) (ty : Expr → MetaM α) (box : α → α) (t : Expr) (null : Expr → MetaM Bool := nullable) : MetaM α := do
  if let .fvar x ← whnfR (noId t) then return var (← name style x (held := true))
  let s ← ty t
  return if ← null t then box s else s
/-- The arguments of a user's type `t`, for the parameters that its declaration has. -/
def argsOf (style : Style) (var : String → α) (ty : Expr → MetaM α) (box : α → α) (t : Expr) (null : Expr → MetaM Bool := nullable) : MetaM (List α) := do
  let w := ((now.getState (← getEnv)).ways.lookup (t.getAppFn.constName?.getD .anonymous)).getD []
  return (← (← typeArgs t).zipIdx.mapM fun (a, i) => do
    let w := w[i]?.getD {}
    let mut out := []
    if w.whole then out := out ++ [← ty a]
    if w.held then out := out ++ [← contentOf style var ty box a null]
    return out).flatten
/-- Both, of a printer whose types are text. -/
def content (style : Style) (ty : Expr → MetaM String) (box : String → String) (t : Expr) (null : Expr → MetaM Bool := nullable) : MetaM String := contentOf style id ty box t null
def args (style : Style) (ty : Expr → MetaM String) (box : String → String) (t : Expr) (null : Expr → MetaM Bool := nullable) : MetaM (List String) := argsOf style id ty box t null
/-- Whether the host, for whom a list is an array, has null as a value of the type `t`. -/
def hostNull (t : Expr) : MetaM Bool := do let t ← whnf t; return t.isAppOf ``Option || t.isAppOf ``Map

end Leanto.Backend.TypeParams
