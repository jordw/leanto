import Leanto.Frontend.Translate
/-!
# The type parameters of users' types, as the languages have them

Their names, and what each stands for. TypeScript, Python, Java and Ruby hold an option as the value or null, and an option of what is null
itself (an option, a list, a map) in a box: so a field `Option α` holds an `α` at `Nat`, and a box at `Option Nat`, and one declaration in
terms of `α` can't say both. Where a file uses a type at both kinds, its parameter stands for what an option of `α` *holds*:
`Cell<A> { v: A | null }` is used as `Cell<bigint>` and as `Cell<Some<…>>`. If it has fields of `α` itself too, it gets a second parameter.
That is only for type checkers and compilers; no value is another.
-/
namespace Leanto.Backend.TypeParams
open Lean Meta Leanto.Frontend

/-! ## What a parameter stands for -/

/-- What of a parameter `α` a type's declaration mentions: `α` itself, and what an `Option α` holds, where that is another type. -/
structure Way where
  whole : Bool := true
  held : Bool := false
  deriving Inhabited, BEq
/-- By type, the parameters (of those that are types) of the ones that have another way than most. -/
abbrev Ways := List (Name × List Way)

/-- `Ways`, for the printers, and those of the type that is being declared. -/
initialize ways : EnvExtension (Ways × List Way) ← registerEnvExtension (pure ([], []))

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
the same. `theirs`: of the types that other models' files declare. -/
partial def waysOf (types : List Expr) (twins : List (Name × Name)) (theirs : Ways) (others : List Name) : MetaM Ways := do
  let first (c : Name) : Name := ((twins.find? (·.2 == c)).map (·.1)).getD c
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
  return theirs ++ mine ++ twins.filterMap fun (c, tw) => (mine.lookup c).map (tw, ·)

/-- What the printers go by from here on. -/
def use (w : Ways) : MetaM Unit := modifyEnv fun e => ways.setState e (w, [])
/-- The declaration of `c` comes. -/
def declare (c : Name) : MetaM Unit := modifyEnv fun e => let (w, _) := ways.getState e; ways.setState e (w, (w.lookup c).getD [])

/-! ## Names -/

def letters : List (String × String) :=
  [("α", "A"), ("β", "B"), ("γ", "C"), ("δ", "D"), ("ε", "E"), ("ι", "I"), ("κ", "K"), ("π", "P"), ("ρ", "R"), ("σ", "S"), ("τ", "T")]
/-- Letters that were `_` before they had a name here; where a language takes that for a name, one alone is still. -/
def more : List (String × String) :=
  [("ζ", "Z"), ("η", "H"), ("θ", "Q"), ("μ", "M"), ("ν", "N"), ("ξ", "X"), ("ο", "O"), ("υ", "U"), ("φ", "F"), ("χ", "J"), ("ψ", "Y"), ("ω", "W")]
/-- The names of a type's parameters, no two the same; a Greek letter gets a Latin one. `blank`: `_` is a name. -/
def names (blank : Bool) (ps : List Name) : List String := ps.foldl (init := []) fun out p =>
  let s := p.eraseMacroScopes.toString
  let n := (letters.lookup s).getD (clean p)
  let n := if n == "_" && !(blank && !out.contains n) then (more.lookup s).getD "T" else n
  out ++ [free (fun x => out.contains x.toString) n]
/-- The parameters of the declaration that `declare` said: of `names`, and what an option of them holds. -/
def withHeld (ns : List String) (w : List Way) : List (Option String × Option String) := ns.zipIdx.map fun (n, i) =>
  match w[i]?.getD {} with
  | ⟨true, true⟩ => (some n, some (free (fun x => ns.contains x.toString) (n ++ "Held")))
  | ⟨false, true⟩ => (none, some n)
  | _ => (some n, none)

/-- The type parameters in scope, in their order. -/
def inScope : MetaM (List (FVarId × Name)) := do
  let mut out := []
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← instantiateMVars d.type).isSort then out := out ++ [(d.fvarId, d.userName)]
  return out
/-- The name of the parameter `x`; with `held`, of what an option of it holds. -/
def name (blank : Bool) (x : FVarId) (held : Bool := false) : MetaM String := do
  let ps ← inScope
  let all := withHeld (names blank (ps.map (·.2))) (ways.getState (← getEnv)).2
  let (whole, inside) := (all[(ps.map (·.1)).idxOf x]?).getD (none, none)
  return ((if held then inside.or whole else whole.or inside)).getD (clean (← x.getUserName))
/-- The parameters of the type `c`, as its declaration has them. -/
def params (blank : Bool) (c : Name) (iv : InductiveVal) : MetaM (List String) := do
  declare c
  forallBoundedTelescope iv.type iv.numParams fun xs _ => do
    let ps ← (← xs.toList.filterM fun x => return (← inferType x).isSort).mapM fun x => x.fvarId!.getUserName
    return (withHeld (names blank ps) (ways.getState (← getEnv)).2).flatMap fun (a, b) => a.toList ++ b.toList

/-- What an option of `t` holds: `ty` prints a type, `box` says one in a box, `null` is whether a type has null itself. -/
def content (blank : Bool) (ty : Expr → MetaM String) (box : String → String) (t : Expr) (null : Expr → MetaM Bool := nullable) : MetaM String := do
  if let .fvar x ← whnfR (noId t) then return ← name blank x (held := true)
  let s ← ty t
  return if ← null t then box s else s
/-- The arguments of a user's type `t`, for the parameters that its declaration has. -/
def args (blank : Bool) (ty : Expr → MetaM String) (box : String → String) (t : Expr) (null : Expr → MetaM Bool := nullable) : MetaM (List String) := do
  let w := ((ways.getState (← getEnv)).1.lookup (t.getAppFn.constName?.getD .anonymous)).getD []
  return (← (← typeArgs t).zipIdx.mapM fun (a, i) => do
    let w := w[i]?.getD {}
    let mut out := []
    if w.whole then out := out ++ [← ty a]
    if w.held then out := out ++ [← content blank ty box a null]
    return out).flatten
/-- Whether the host, for whom a list is an array, has null as a value of the type `t`. -/
def hostNull (t : Expr) : MetaM Bool := do let t ← whnf t; return t.isAppOf ``Option || t.isAppOf ``Map

end Leanto.Backend.TypeParams
