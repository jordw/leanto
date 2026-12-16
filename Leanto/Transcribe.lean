import Lean
import Leanto.IR
import Leanto.Lower.Prims
import Leanto.Lower.Basic

/-!
# Typed transcription (`leanto dump-ir --lean`, proofs-0.8 M0)

For each `@[leanto]` function of a module, print a Lean definition `<f>_ir`
with f's signature, whose body is f's plain IR (`dump-ir --plain`, before
the self tail call loop of Leanto/TailLoop.lean), each primitive replaced by the Lean function `Lower/Prims.lean`
maps it to. Correctness/Validate proves `f = f_ir` (see
proposals/proofs-0.8.md, B.1: typed transcription, not a value relation).

Refusing is the default. A function is printed only if
* every primitive has a Lean function in `Lower.primTable` (or
  `Lower.constructorPrims`, or the map tables `mapPrims` and `orderedPrims`) taking as many explicit arguments as the IR gives
  it. These are read from the tables at run time, so the printer and lowering
  cannot disagree. A comparison (`…_lt`, `…_le`, `…_eq`) whose table entry is a
  `Decidable` instance prints as the proposition it decides; the five Nat
  operations print as their notation (the same functions);
* every form is one the printer knows: `let`, `return`, `if`, a `declare`
  followed by an `if` or `match` each of whose paths ends by assigning it
  (printed as a `let` of that value), a `match` on a
  `List`, an `Option` or a user inductive or structure, a field access, a
  constructor application (its fields by name, all of them, so a proof field
  the IR erases refuses it), a lambda, an application of a local function
  value, a call of another printed function, a literal of Nat, Bool, String
  or unit, a variable;
* its Lean signature has the IR's parameters: as many explicit arguments as
  the IR has parameters (erased arguments are refused), and each type
  parameter an implicit binder of its name (such a function is printed as
  `def f_ir : type_of% @f := fun {a} [_] (x : T) … => body`, the k-th
  implicit type binder named as the IR's k-th type parameter);
* it is not in a mutual recursion, and every call goes to a function that is
  printed too (a callee that is refused refuses its callers).
`panic`, `panic_unless` and `enum_eq`, which have no Lean function, are
printed as what the evaluator computes (`primText`).
Anything else is refused with a reason (`-- refused f: <category>: <detail>`),
and nothing approximate is printed. The printed file is checked by Lean (the
build of `Correctness`); a printed definition Lean rejects is a printer bug.

The user types a function mentions (a constructor's or a `match`'s type, a
`named` type with arguments) are read from the Lean environment (`userType?`):
the constructor's Lean name, its fields in order, and which of them are proofs.
-/

namespace Leanto.Transcribe

open Lean Meta

/-- A binder of a Lean signature: an implicit one whose type is a universe (a
type parameter), any other implicit one, an instance, or an explicit one (an
IR parameter, in order). -/
inductive Binder where
  | typeParam
  | implicit
  | inst
  | explicit
  /-- an explicit binder of a proposition (`hsz : xs.size = ys.size`): erased
  in the IR, given at a call by `(by first | assumption | omega)`
  (`binderKindsP`) -/
  | proof
  deriving Inhabited, BEq

/-- The binders of a Lean type (its syntactic `∀`s), in order. -/
def binderKinds : Expr → List Binder
  | .forallE _ d b bi =>
    (if bi.isExplicit then .explicit else if bi.isInstImplicit then .inst
     else if d.isSort then .typeParam else .implicit) :: binderKinds b
  | _ => []

/-- Whether a binder's type is a proposition, read from its head: an equation,
an order, a membership or a connective (the proofs lowering erases from a
library function's signature, `Array.isEqvAux`'s `hsz` and `h`). -/
def isPropHead (d : Expr) : Bool :=
  match d.getAppFn with
  | .const c _ => [``Eq, ``Ne, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Not, ``And, ``Or, ``Iff,
      ``Membership.mem, ``True, ``False].contains c
  | _ => false

/-- `binderKinds`, with an explicit binder of a proposition a `.proof`: for a
function's signature (`Sig`), whose IR has no parameter for it. -/
def binderKindsP : Expr → List Binder
  | .forallE _ d b bi =>
    (if bi.isExplicit then (if isPropHead d then .proof else .explicit)
     else if bi.isInstImplicit then .inst
     else if d.isSort then .typeParam else .implicit) :: binderKindsP b
  | _ => []

/-- A Lean function a primitive is transcribed to: from `Lower/Prims.lean`. -/
structure PrimFn where
  fn : Name
  /-- its explicit arguments -/
  arity : Nat
  /-- whether its result is a `Decidable` instance (then it is used as a proposition) -/
  decidable : Bool
  /-- the head constant of each explicit argument's type (`→` for a function, `?` for
  a type variable): which container a primitive's variable argument is, picks one of
  the functions a primitive stands for (`list_map` is `List.map` and `Array.map`) -/
  heads : List String := []
  /-- its binders (`binderKinds`): a primitive the IR gives an instance's
  dictionary as an argument (`list_get_bang inst xs i`) is printed with `@` -/
  binders : List Binder := []
  /-- the head constant of its result type: the container it builds, which
  picks a function where the arguments do not (`list_range n` at an `Array`) -/
  ret : String := "?"
  /-- whether Lean deprecates it, or it is an implementation (`String.toListImpl`):
  another function of the primitive is printed when there is one, so the
  transcription reads as the source does (`String.toList`, `String.ofList`) -/
  avoid : Bool := false

/-- The head constant of a type: its name, `→` for a function type, `?` for a
type variable or anything else. -/
def headName (e : Expr) : String :=
  -- `@&` (a borrowed argument, `ByteArray.size`) is metadata around the type
  match e.consumeMData.getAppFn with
  | .const n _ => toString n
  | .forallE .. => "→"
  | _ => "?"

/-- Every primitive's Lean functions, read from `Lower/Prims.lean`'s tables
(`primTable`, `constructorPrims`) in this environment. -/
def primFns : MetaM (Std.HashMap String (Array PrimFn)) := do
  let mut m : Std.HashMap String (Array PrimFn) := {}
  -- a transcribe-only entry whose name lowering maps is the table's entry, read once
  let transcribeOnly := Leanto.Lower.transcribeOnlyPrims.filter fun e =>
    !(Leanto.Lower.primTable.any (·.1 == e.1))
  -- the map tables: `Std.HashMap` and `Std.TreeMap`'s operations (not a set's,
  -- which appends the unit value lowering gives a set's element)
  let maps := Leanto.Lower.mapPrims ++
    (Leanto.Lower.orderedPrims.filterMap fun (n, op, unit) => if unit then none else some (n, op)) ++
    (Leanto.Lower.setPrims.filterMap fun (n, op, unit) => if unit then none else some (n, op))
  for (n, p) in Leanto.Lower.primTable ++ Leanto.Lower.constructorPrims ++ transcribeOnly ++ maps do
    let some ci := (← getEnv).find? n | continue
    let (arity, decidable, heads, ret) ← forallTelescopeReducing ci.type fun xs body => do
      let mut k := 0
      let mut hs : List String := []
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isExplicit then
          k := k + 1
          hs := hs ++ [headName d.type]
      pure (k, body.getAppFn.isConstOf ``Decidable, hs, headName body)
    let avoid := Lean.Linter.isDeprecated (← getEnv) n ||
      (match n with | .str _ s => s.endsWith "Impl" | _ => false)
    m := m.insert p.name ((m.getD p.name #[]).push
      { fn := n, arity, decidable, heads, binders := binderKinds ci.type, ret, avoid })
  return m

/-- One constructor of a user type, as Lean declares it: its Lean name, and its
fields in order (Lean's name, and whether it is a proof, which the IR erases). -/
structure CtorShape where
  lean : Name
  fields : List (String × Bool)
  /-- the head constant of each field's type (`headName`), by field name -/
  heads : List (String × String) := []

/-- A user inductive or structure: its number of type parameters, and its
constructors by the IR's name (`Lower.sanitizeField` of the Lean name). -/
structure UserType where
  numParams : Nat
  ctors : List (String × CtorShape)

/-- The user inductive `tn` as Lean declares it, if it is one. -/
def userType? (tn : Name) : MetaM (Option UserType) := do
  let some (.inductInfo iv) := (← getEnv).find? tn | return none
  let mut ctors : List (String × CtorShape) := []
  for c in iv.ctors do
    let some (.ctorInfo cv) := (← getEnv).find? c | return none
    let fields ← forallTelescopeReducing cv.type fun xs _ => do
      let mut out : List (String × Bool × String) := []
      for x in xs.extract cv.numParams xs.size do
        let d ← x.fvarId!.getDecl
        out := out ++ [(toString d.userName, ← isProp d.type, headName (← whnfR d.type))]
      pure out
    ctors := ctors ++ [(Leanto.Lower.sanitizeField c,
      { lean := c, fields := fields.map (fun (n, p, _) => (n, p)),
        heads := fields.map (fun (n, _, h) => (Leanto.Lower.sanitizeField (.mkSimple n), h)) })]
  return some { numParams := iv.numParams, ctors }

/-- The Lean signature of a function with type parameters: its binders, and
whether the IR has a parameter for each instance binder (lowering passes a
type class's dictionary as an argument, `inst : BEq a`) or for none. -/
structure Sig where
  binders : List Binder
  instArgs : Bool
  deriving Inhabited

/-- The signature of `f` against its IR parameters, or why they do not match:
the IR's parameters are the Lean signature's explicit binders, or its instance
and explicit binders, in order; its type parameters are the implicit binders
whose type is a universe, in order. -/
def sigOf (f : IR.FnDecl) (type : Expr) : Except String Sig := do
  let bs := binderKindsP type
  let tps := (bs.filter (· == .typeParam)).length
  unless tps == f.typeParams.length do
    throw s!"signature: {f.typeParams.length} type parameters in the IR, {tps} implicit type binders in Lean"
  let expl := (bs.filter (· == .explicit)).length
  let insts := (bs.filter (· == .inst)).length
  if f.params.length == expl then return { binders := bs, instArgs := false }
  if f.params.length == expl + insts then return { binders := bs, instArgs := true }
  throw s!"signature: {expl} explicit and {insts} instance Lean arguments, {f.params.length} in the IR (erased arguments are not transcribed)"

/-- What a transcription reads: the primitives' functions, the user types, and
the functions printed in this run (a call of any other function is refused). -/
structure Env where
  prims : Std.HashMap String (Array PrimFn)
  /-- the user inductives and structures the functions mention -/
  types : Std.HashMap Name UserType
  /-- the IR type of each local of the function being printed (`none`: bound at two
  types, or not a parameter or `let`): a primitive's variable argument has one -/
  vars : Std.HashMap String (Option IR.Ty) := {}
  /-- the functions printed in this run -/
  names : Std.HashMap Name Unit
  /-- every function the module lowered: a call of one that is not printed
  is a callee refused, a call of any other is a helper outside the set -/
  known : Std.HashMap Name Unit
  /-- the signature of each function with type parameters (`Sig`) -/
  sigs : Std.HashMap Name Sig := {}
  /-- each lowered function's IR result type (the container a call returns) -/
  rets : Std.HashMap Name IR.Ty := {}
  /-- each lowered function's IR parameter types (the containers a call's arguments are) -/
  paramTys : Std.HashMap Name (List IR.Ty) := {}
  /-- the result type of the function or lambda being printed: the container a
  `return` builds -/
  ret : Option IR.Ty := none
  /-- the head of the type of each local a `match` arm binds to a field of a
  user type (`CtorShape.heads`; dropped when bound at two) -/
  armHeads : Std.HashMap String String := {}
  /-- for each function whose Lean signature has a `ByteArray` (the IR types
  one as an array of `UInt8`, which it cannot tell from an `Array UInt8`):
  which of its explicit parameters are, and whether its result is (`byteSig`) -/
  byteSigs : Std.HashMap Name (List Bool × Bool) := {}
  /-- the locals of the function being printed that are `ByteArray`s -/
  bytes : Std.HashSet String := {}
  /-- inside a loop printed as a recursive definition (`loopText`): the start
  of its call, `(f.loopv1_ir fv…`, and the loop's variables, which a
  `continue` passes and an assignment rebinds -/
  loop : Option (String × List String) := none

/-- The containers a primitive's Lean functions are told apart by. -/
def containerNames : List String :=
  ["Array", "List", "Option", "String", "ByteArray", "Std.HashMap", "Std.HashSet"]

/-- The container an IR type is, if it is one (`array` is `Array`: an IR array
is never a `ByteArray` here, so a `ByteArray` function is not chosen for one). -/
def containerHead? : IR.Ty → Option String
  | .array _ => some "Array"
  | .list _ => some "List"
  | .option _ => some "Option"
  | .string => some "String"
  -- a `Std.HashSet α` is lowered as a map to `Unit` (Lower/Prims.lean, `setPrims`)
  | .map _ .unit => some "Std.HashSet"
  | .map _ _ => some "Std.HashMap"
  | _ => none

mutual

/-- The container an argument of a primitive is, if the printer knows it: a
variable's or a call's IR type, a primitive's (its chosen function's result), or a field's Lean type when every user type
with a field of that name agrees on it. -/
partial def argContainer? (env : Env) (e : IR.Expr) (want : Option String := none) : Option String :=
  match e with
  | .var n => if env.bytes.contains n then some "ByteArray" else
    match (env.vars.getD n none).bind containerHead? with
    | some c => some c
    | none => env.armHeads[n]?.bind fun h => if containerNames.contains h then some h else none
  | .call f _ => if (env.byteSigs[f]?.map (·.2)).getD false then some "ByteArray" else
    env.rets[f]?.bind containerHead?
  | .field e fld =>
    -- the field of a value whose user type is known: that type's field
    let owner : Option Name := match e with
      | .var n => match env.vars.getD n none with
        | some (.named t _) => some t
        | _ => none
      | .call f _ => match env.rets[f]? with
        | some (.named t _) => some t
        | _ => none
      | _ => none
    let exact := owner.bind fun t => env.types[t]?.bind fun ut =>
      (ut.ctors.filterMap fun (_, cs) => cs.heads.lookup fld).head?
    if let some h := exact then
      if containerNames.contains h then some h else none
    else
    let hs := env.types.toList.flatMap fun (_, ut) =>
      ut.ctors.filterMap fun (_, cs) => cs.heads.lookup fld
    match hs.eraseDups with
    | [h] => if containerNames.contains h then some h else none
    | _ => none
  -- a primitive's: the container of the Lean function the printer chooses
  | .prim op args => (choosePrim env op.name args want).bind fun c =>
    if containerNames.contains c.ret then some c.ret else none
  | _ => none

/-- The Lean function the printer chooses for a primitive with Lean functions of
as many explicit arguments as the IR gives it: the ones its arguments'
containers fit (a container-less candidate fits any), the plain name over a
`…TR` one, those whose result is the container the context wants if any are,
then the first in the table's order (what lowering maps the primitive to by
default; a wrong one is not proved). -/
partial def choosePrim (env : Env) (name : String) (args : List IR.Expr) (want : Option String) :
    Option PrimFn :=
  let fns := (env.prims.getD name #[]).filter (!·.decidable)
  let sized := fns.filter (·.arity == args.length)
  -- by position: an argument of a known container fits a parameter of that
  -- container, or one of no container (a type variable: `List.cons`'s head)
  let argCs : List (Option String) := args.map (argContainer? env · none)
  let fits := sized.filter fun c => (argCs.zip c.heads).all fun
    | (some h, ph) => ph == h || !containerNames.contains ph
    | (none, _) => true
  -- none fits: every candidate, each argument converted between a list and
  -- an array where they differ (`valText`); any other difference does not elaborate
  let fits := if fits.isEmpty then sized else fits
  -- a known `Std.HashMap` or `Std.HashSet` argument: its own type's function
  -- (`HashSet.size`, not `DHashMap.size`, whose parameter is no container here)
  let mapArg := argCs.any fun c => c == some "Std.HashMap" || c == some "Std.HashSet"
  let exact := fits.filter fun c => (argCs.zip c.heads).all fun
    | (some h, ph) => ph == h || (h != "Std.HashMap" && h != "Std.HashSet")
    | (none, _) => true
  let fits := if mapArg && !exact.isEmpty then exact else fits
  let fits := if fits.size > 1 then fits.filter (fun c => !((toString c.fn).endsWith "TR")) else fits
  let fits := if fits.any (!·.avoid) then fits.filter (!·.avoid) else fits
  let fits := match want with
    | some w => if fits.any (fun (c : PrimFn) => c.ret == w) then fits.filter (fun (c : PrimFn) => c.ret == w) else fits
    | none => fits
  fits[0]?

end

/-- Add a local of type `t` named `n`: a name bound at two types is `none`. -/
def addLocal (m : Std.HashMap String (Option IR.Ty)) (n : String) (t : IR.Ty) :
    Std.HashMap String (Option IR.Ty) :=
  match m[n]? with
  | some (some t') => if t' == t then m else m.insert n none
  | some none => m
  | none => m.insert n (some t)

/-- The `let`, `var` and `declare` locals of a statement list, at any depth. -/
partial def stmtLocals (m : Std.HashMap String (Option IR.Ty)) (ss : List IR.Stmt) :
    Std.HashMap String (Option IR.Ty) :=
  ss.foldl stmtLocal m
where
  stmtLocal (m : Std.HashMap String (Option IR.Ty)) : IR.Stmt → Std.HashMap String (Option IR.Ty)
    | .let_ n t _ | .var_ n t _ => addLocal m n t
    | .declare n t => addLocal m n t
    | .if_ _ t e => stmtLocals (stmtLocals m t) e
    | .match_ _ _ arms d =>
      let m := arms.foldl (fun m a => match a with | .mk _ _ b => stmtLocals m b) m
      match d with
      | some b => stmtLocals m b
      | none => m
    | .loop b => stmtLocals m b
    | _ => m

/-- Words Lean reserves; a variable with one of them is written `«name»`. -/
def keywords : List String := [
  "fun", "let", "have", "show", "if", "then", "else", "match", "with", "do", "return",
  "for", "in", "by", "from", "at", "where", "end", "open", "namespace", "section", "def",
  "theorem", "example", "unless", "mut", "calc", "suffices", "try", "catch", "finally",
  "instance", "class", "structure", "inductive", "universe", "variable", "deriving",
  "partial", "private", "protected", "noncomputable", "unsafe", "macro", "syntax", "notation"]

/-- A local name as Lean reads it. -/
def ident (s : String) : String :=
  let plain := !s.isEmpty && !s.front.isDigit && s.all (fun c => c.isAlphanum || c == '_' || c == '\'')
    && !keywords.contains s
  if plain then s else "«" ++ s ++ "»"

/-- The name of the printed definition of `f`: `f_ir`. A private declaration
(`_private.M.0.f`) has a numeric component Lean does not let a file name. -/
def irName : Name → Except String Name
  | f@(.str p s) =>
    if f.hasNum then throw s!"name {f}: a private declaration (not printed)"
    else pure (.str p (s ++ "_ir"))
  | f => throw s!"name {f}: not a plain name"

/-- A Lean constant, written from the root: the printed definition is in the
namespace of its source name, and a local name there could shadow `Int8`, `Nat`… -/
def root (n : String) : String := "_root_." ++ n

/-- The Lean spelling of an IR type; a type with none is refused, by its constructor. -/
def tyText (env : Env) : IR.Ty → Except String String
  | .nat => pure (root "Nat")
  | .int => pure (root "Int")
  | .bool => pure (root "Bool")
  | .string => pure (root "String")
  | .unit => pure (root "Unit")
  | .char => pure (root "Char")
  | .float => pure (root "Float")
  | .uint 8 => pure (root "UInt8")
  | .uint 16 => pure (root "UInt16")
  | .uint 32 => pure (root "UInt32")
  | .uint 64 => pure (root "UInt64")
  | .named n [] => pure (root (toString n))
  | .named n args => do
    let some ut := env.types[n]? | throw s!"type {n}: not a Lean structure or inductive"
    unless ut.numParams == args.length do
      throw s!"type {n}: {args.length} type arguments, {ut.numParams} parameters"
    let mut s := root (toString n)
    for a in args do
      s := s ++ " " ++ (← tyText env a)
    pure s!"({s})"
  | .sint 8 => pure (root "Int8")
  | .sint 16 => pure (root "Int16")
  | .sint 32 => pure (root "Int32")
  | .sint 64 => pure (root "Int64")
  | .list t => do pure s!"({root "List"} {← tyText env t})"
  | .array t => do pure s!"({root "Array"} {← tyText env t})"
  | .option t => do pure s!"({root "Option"} {← tyText env t})"
  | .prod a b => do pure s!"({← tyText env a} × {← tyText env b})"
  | .except e a => do pure s!"({root "Except"} {← tyText env e} {← tyText env a})"
  -- `Leanto.Nat53` and `Leanto.Int53`: the bounded numbers the prims `n53_*` and `i53_*` are of
  | .bounded false => pure (root "Leanto.Nat53")
  | .bounded true => pure (root "Leanto.Int53")
  -- a loop's cursor (`cursorize`): a position, a natural number
  | .index => pure (root "Nat")
  -- a type parameter: the name of the implicit binder `defText` writes for it
  | .var n => pure (ident n)
  -- a map to `Unit` is a `Std.HashSet` (`setPrims`): the source has no
  -- `HashMap k Unit` the printer would mistake for one (a wrong guess would not
  -- elaborate, so it would be tested only, never proved)
  | .map k .unit => do pure s!"({root "Std.HashSet"} {← tyText env k})"
  | .map k v => do pure s!"({root "Std.HashMap"} {← tyText env k} {← tyText env v})"
  | .tmap k v => do pure s!"({root "Std.TreeMap"} {← tyText env k} {← tyText env v})"
  | .fn [] _ => throw "type fn: no argument types"
  | .fn args ret => do
    let as ← args.mapM (tyText env)
    pure s!"({" → ".intercalate as} → {← tyText env ret})"
  | t => throw s!"type {((repr t).pretty.takeWhile (fun c => c != ' ' && c != '\n'))} has no transcription yet"

def litText : IR.Lit → Except String String
  | .nat n => pure (toString n)
  | .str s => pure s.quote
  | .bool b => pure (if b then "true" else "false")
  | .unit => pure "()"
  -- a `Char` is its code point: `Char.ofNat` of it (the value the literal is)
  | .char c => pure s!"({root "Char.ofNat"} {c.toNat})"
  -- a signed literal as the source writes it: `(5 : Int64)`, `(-1 : Int8)`
  -- (`OfNat` and `Neg`, which wrap as `Int64.ofInt` does)
  | .sint 8 n => pure s!"({n} : {root "Int8"})"
  | .sint 16 n => pure s!"({n} : {root "Int16"})"
  | .sint 32 n => pure s!"({n} : {root "Int32"})"
  | .sint 64 n => pure s!"({n} : {root "Int64"})"
  | .sint _ _ => throw "literal sint of this width has no transcription yet"
  -- a `Float` by its IEEE-754 bits, through `Float.ofBits` (the lowering's own fold)
  | .float bits => pure s!"({root "Float.ofBits"} ({bits} : {root "UInt64"}))"

/-- The proposition a comparison primitive stands for, if it is one: a
primitive named `…_lt`, `…_le` or `…_eq` whose table entry is a `Decidable`
instance on two arguments (`Nat.decLt`, `UInt64.decEq`, `Float.decLt`, …). That
instance decides `a < b`, `a ≤ b` or `a = b`, so the proposition is printed and
the instance is not. A comparison whose table entry is Bool-valued (`Float.beq`:
NaN is not equal to itself) is not a proposition and is printed as a function. -/
def propForm? (env : Env) (op : String) : Option (Name × String) :=
  let sym? : Option String :=
    if op.endsWith "_lt" then some "<" else if op.endsWith "_le" then some "≤"
    else if op.endsWith "_eq" then some "=" else none
  match sym?, (env.prims.getD op #[]).find? (fun e => e.decidable && e.arity == 2) with
  | some sym, some e => some (e.fn, sym)
  | _, _ => none

/-- The Nat operations written as their notation (the same functions). -/
def infixNat : List (Name × String) := [
  (``Nat.add, "+"), (``Nat.sub, "-"), (``Nat.mul, "*"), (``Nat.div, "/"), (``Nat.mod, "%")]

/-- The `Int` and fixed-width operations written as their notation: each is
the function its notation's instance unfolds to (`Int.ediv` is `/`, `UInt32.land`
is `&&&`), checked by `rfl` for every entry (Correctness/Validate/Infix.lean),
so the printed term is the same function and reads as the source does. -/
def infixOps : List (Name × String) := Id.run do
  let mut out : List (Name × String) := [
    (``Int.add, "+"), (``Int.sub, "-"), (``Int.mul, "*"), (``Int.ediv, "/"), (``Int.emod, "%")]
  for t in [`UInt8, `UInt16, `UInt32, `UInt64, `Int8, `Int16, `Int32, `Int64] do
    for (f, sym) in [("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/"), ("mod", "%"),
        ("land", "&&&"), ("lor", "|||"), ("xor", "^^^"), ("shiftLeft", "<<<"), ("shiftRight", ">>>")] do
      out := out ++ [(.str t f, sym)]
  return out

/-- The negations written as `-x` (the same functions, Correctness/Validate/Infix.lean). -/
def prefixNeg : List Name :=
  [``Int.neg, ``Int8.neg, ``Int16.neg, ``Int32.neg, ``Int64.neg]

/-- The statement kinds the printer does not transcribe (for a reason). -/
def stmtKind : IR.Stmt → String
  | .let_ .. => "let"
  | .declare .. => "declare"
  | .var_ .. => "var"
  | .assign .. => "assign"
  | .match_ .. => "match"
  | .if_ .. => "if"
  | .loop .. => "loop"
  | .continue_ => "continue"
  | .return_ .. => "return"
  | .unreachable_ => "unreachable"

def exprKind : IR.Expr → String
  | .var .. => "var"
  | .lit .. => "lit"
  | .call .. => "call"
  | .prim .. => "prim"
  | .apply .. => "apply"
  | .field .. => "field"
  | .construct .. => "construct"
  | .lambda .. => "lambda"

mutual
/-- Every variable an expression reads (bound ones included: an over-approximation). -/
partial def exprVars : IR.Expr → List String
  | .var n => [n]
  | .call _ args | .prim _ args => args.flatMap exprVars
  | .apply f args => exprVars f ++ args.flatMap exprVars
  | .field e _ => exprVars e
  | .construct _ _ args => args.flatMap (fun a => exprVars a.2)
  | .lambda _ _ body => stmtsVars body
  | .lit _ => []

partial def stmtsVars (ss : List IR.Stmt) : List String := ss.flatMap fun
  | .let_ _ _ e | .var_ _ _ e | .return_ e => exprVars e
  | .assign ts => ts.flatMap (fun t => exprVars t.2)
  | .match_ sc _ arms d =>
    exprVars sc ++ arms.flatMap (fun a => match a with | .mk _ _ b => stmtsVars b) ++ (d.map stmtsVars).getD []
  | .if_ c t e => exprVars c ++ stmtsVars t ++ stmtsVars e
  | .loop b => stmtsVars b
  | _ => []
end

/-- Every name a block reads, binds or assigns, at any depth (an
over-approximation of what it does with a name). -/
partial def stmtsNames (ss : List IR.Stmt) : List String := stmtsVars ss ++ ss.flatMap fun
  | .let_ n _ _ | .declare n _ | .var_ n _ _ => [n]
  | .assign ts => ts.map (·.1)
  | .match_ _ _ arms d =>
    arms.flatMap (fun a => match a with | .mk _ bs b => bs.map (·.2) ++ stmtsNames b) ++ (d.map stmtsNames).getD []
  | .if_ _ t e => stmtsNames t ++ stmtsNames e
  | .loop b => stmtsNames b
  | _ => []

mutual

/-- A value, as a Lean term (parenthesised where it is compound). -/
partial def valText (env : Env) (e : IR.Expr) (want : Option String := none) : Except String String := do
  let t ← valTextRaw env e want
  -- a list where an array is wanted, or the other way: the evaluator's
  -- primitives take either, and it converts one to the other where a value is
  -- bound at a declared type (`Eval.coerce`); the Lean term converts here
  match want, argContainer? env e want with
  | some "Array", some "List" => pure s!"({root "List.toArray"} {t})"
  | some "List", some "Array" => pure s!"({root "Array.toList"} {t})"
  | _, _ => pure t

/-- `valText` at a known IR type `ty`, carried into a pair's components and a
list literal's elements: a list literal where an `Array` is wanted is printed
as one (`#[...]` lowers to `list_nil`/`list_cons`; the evaluator converts it
where it is bound, `Eval.coerce`, so a value inside a pair or an argument
needs the type here). -/
partial def valTextTy (env : Env) (e : IR.Expr) (ty : Option IR.Ty) : Except String String := do
  match ty, e with
  | some (.prod a b), .prim .prod_mk [x, y] =>
    return s!"({root "Prod.mk"} ({← valTextTy env x (some a)}) ({← valTextTy env y (some b)}))"
  | some (.array _), .prim .list_nil [] => return s!"({root "List.toArray"} ({root "List.nil"}))"
  | some (.array t), .prim .list_cons [h, tl] =>
    return s!"({root "List.toArray"} ({root "List.cons"} ({← valTextTy env h (some t)}) ({← valTextTy env tl (some (.list t))})))"
  | some (.list t), .prim .list_cons [h, tl] =>
    return s!"({root "List.cons"} ({← valTextTy env h (some t)}) ({← valTextTy env tl (some (.list t))}))"
  | _, _ => valText env e (ty.bind containerHead?)

/-- The IR type of a variable or a call, when the printer knows it. -/
partial def exprTy? (env : Env) : IR.Expr → Option IR.Ty
  | .var n => env.vars.getD n none
  | .call f _ => env.rets[f]?
  | .prim .array_push (a :: _) | .prim .array_set (a :: _) => exprTy? env a
  | _ => none

/-- Whether an IR type mentions a user type (which may have no `Inhabited`). -/
partial def mentionsNamed : IR.Ty → Bool
  | .named .. | .var _ => true
  | .list t | .array t | .option t => mentionsNamed t
  | .prod a b | .map a b | .tmap a b | .except a b => mentionsNamed a || mentionsNamed b
  | _ => false

/-- Whether an expression is a list or pair literal (`valTextTy` types its parts). -/
partial def isLiteralTerm : IR.Expr → Bool
  | .prim .list_nil [] | .prim .list_cons _ | .prim .prod_mk _ => true
  | _ => false

partial def valTextRaw (env : Env) (e : IR.Expr) (want : Option String := none) : Except String String :=
  match e with
  | .var n => pure (ident n)
  | .lit l => litText l
  | .call f args => do
    unless env.names.contains f do
      if env.known.contains f then throw s!"callee refused: {f}"
      throw s!"call helper: {f} (not @[leanto]; not printed)"
    let g ← irName f
    match env.sigs[f]? with
    | none =>
      let tys := env.paramTys.getD f []
      let bs := (env.byteSigs[f]?.map (·.1)).getD []
      let mut s := s!"({g}"
      let mut i := 0
      for a in args do
        if bs.getD i false then s := s ++ s!" ({← valText env a (some "ByteArray")})"
        else s := s ++ s!" ({← valTextTy env a tys[i]?})"
        i := i + 1
      pure (s ++ ")")
    | some sig =>
      -- every binder explicit: `_` for the implicit ones (and for the
      -- instances when the IR passes none), the IR's arguments in order
      let mut s := s!"(@{g}"
      let mut rest := args
      let mut wants := (env.paramTys.getD f []).map containerHead?
      for b in sig.binders do
        match b with
        | .typeParam | .implicit => s := s ++ " _"
        | .inst =>
          if sig.instArgs then
            let a :: r := rest | throw s!"call {f}: fewer arguments than its signature"
            rest := r
            wants := wants.drop 1
            s := s ++ s!" ({← valText env a})"
          else s := s ++ " _"
        | .explicit =>
          let a :: r := rest | throw s!"call {f}: fewer arguments than its signature"
          rest := r
          s := s ++ s!" ({← valText env a (wants.head?.getD none)})"
          wants := wants.drop 1
        -- an erased proof: from the context (an `if`'s hypothesis, a
        -- parameter) or by arithmetic, else the definition does not elaborate
        | .proof => s := s ++ " (by first | assumption | omega)"
      unless rest.isEmpty do throw s!"call {f}: more arguments than its signature"
      pure (s ++ ")")
  | .prim op args => primText env op.name args want
  | .field e f => do pure s!"(({← valText env e}).{ident f})"
  | .construct tn ctor args => do
    let some ut := env.types[tn]? | throw s!"construct {tn}: not a Lean structure or inductive"
    let some cs := ut.ctors.lookup ctor | throw s!"construct {tn}: no constructor {ctor}"
    -- every field by name, once: the IR has no proof field (erased), so one the
    -- constructor takes refuses the value
    let want := cs.fields.map (·.1)
    let got := args.map (·.1)
    unless want.length == got.length && want.all (got.contains ·) && got.eraseDups.length == got.length do
      throw s!"construct {tn}.{ctor}: its fields are not the constructor's (a proof field is erased)"
    let mut s := root (toString cs.lean)
    for (f, e) in args do
      s := s ++ s!" ({ident f} := {← valText env e (cs.heads.lookup f)})"
    pure s!"({s})"
  | .lambda ps ret body => do
    if ps.isEmpty then throw "form lambda: no parameters"
    let mut binders := ""
    for (p, t) in ps do
      binders := binders ++ s!" ({ident p} : {← tyText env t})"
    let vars := ps.foldl (fun m (p, t) => m.insert p (some t)) env.vars
    pure s!"(fun{binders} => (({← blockText { env with ret := some ret, vars } 0 body}) : {← tyText env ret}))"
  | .apply f args => do
    if args.isEmpty then throw "form apply: no arguments"
    pure s!"({← valText env f}{← argsText env args})"

partial def primText (env : Env) (name : String) (args : List IR.Expr) (want : Option String := none) :
    Except String String := do
  -- the primitives with no Lean function, printed as what the evaluator
  -- computes (Leanto/IR/EvalPrim.lean): `panic msg d` is `d`, `panic_unless ok
  -- msg e` is `e` (Lean carries on with the same value), `enum_eq a b` is
  -- whether `a` and `b` are the same constructor of an enum
  match name, args with
  | "panic", [_, d] => return (← valText env d)
  | "panic_unless", [_, _, e] => return (← valText env e)
  -- an empty map: `∅`, at the type of the `let` lowering binds it with
  | "map_empty", [] => return "(∅)"
  -- an ordered map: the literal argument names the key comparison for the
  -- backends (`Ty.orderedKind?`); in Lean it is the default `compare`
  | "tmap_empty", [_] => return "(∅)"
  | "tmap_of_list", [_, xs] => return s!"({root "Std.TreeMap.ofList"} {← valText env xs (some "List")})"
  -- a loop's cursor (Leanto/IR/EvalPrim.lean): `index_zero` is 0, `index_add`
  -- adds, `list_done xs i` is whether `i` is past `xs`, `list_at xs i` is its
  -- `i`-th element (the evaluator faults past the end: `[i]!` there)
  -- an array's new element given as a list or pair literal: at the array's
  -- element type (`valTextTy`)
  | "array_push", [a, x] =>
    if let (some (.array t), true) := (exprTy? env a, isLiteralTerm x) then
      return s!"({root "Array.push"} ({← valText env a (some "Array")}) ({← valTextTy env x (some t)}))"
  | "array_set", [a, i, x] =>
    if let (some (.array t), true) := (exprTy? env a, isLiteralTerm x) then
      return s!"({root "Array.set!"} ({← valText env a (some "Array")}) ({← valText env i}) ({← valTextTy env x (some t)}))"
  | "array_get_d", [a, i, x] =>
    if let (some (.array t), true) := (exprTy? env a, isLiteralTerm x) then
      return s!"({root "Array.getD"} ({← valText env a (some "Array")}) ({← valText env i}) ({← valTextTy env x (some t)}))"
  -- a fold's initial value: at the lambda's accumulator type (a list
  -- literal, or a List, where it is an Array)
  | "list_foldl", [f@(.lambda ((_, t) :: _) _ _), init, xs] =>
    if argContainer? env xs == some "List" &&
        (isLiteralTerm init || (containerHead? t == some "Array" && argContainer? env init == some "List")) then
      return s!"({root "List.foldl"} ({← valText env f}) ({← valTextTy env init (some t)}) ({← valText env xs (some "List")}))"
  | "option_get_d", [o, d] =>
    if let (some (.option t), true) := (exprTy? env o, isLiteralTerm d) then
      return s!"({root "Option.getD"} ({← valText env o (some "Option")}) ({← valTextTy env d (some t)}))"
  -- `xs[i]` on an Array, its bound proved in Lean and erased in the IR: the
  -- evaluator faults past the end, so `xs[i]!` (Lean's `Vector.get`, the
  -- only two-argument function of `array_get`, takes a `Vector`)
  | "array_get", [xs, i] =>
    if argContainer? env xs == some "Array" then
      -- an element type that mentions a user type may have no `Inhabited`
      -- instance: the bound, which lowering tests first (`if h : i < xs.size`),
      -- is in scope there
      match exprTy? env xs with
      | some (.array t) =>
        if mentionsNamed t then
          return s!"(({← valText env xs})[{← valText env i}]'(by first | assumption | omega))"
        else return s!"(({← valText env xs})[{← valText env i}]!)"
      | _ => return s!"(({← valText env xs})[{← valText env i}]'(by first | assumption | omega))"
  -- a set's insert: the IR appends the unit value a set's element maps to
  | "map_insert", [m, k, _] =>
    if argContainer? env m == some "Std.HashSet" then
      return s!"({root "Std.HashSet.insert"} ({← valText env m}) ({← valText env k}))"
  | "index_zero", [] => return "0"
  | "index_add", [i, k] => return s!"({← valText env i} + {← valText env k})"
  | "index_lt", [i, k] => return s!"(decide ({← valText env i} < {← valText env k}))"
  | "list_done", [xs, i] => return s!"(decide ({← seqLen env xs} ≤ {← valText env i}))"
  | "list_at", [xs, i] => return s!"(({← valText env xs})[{← valText env i}]!)"
  | "enum_eq", [a, b] =>
    return s!"(decide (({← valText env a}).ctorIdx = ({← valText env b}).ctorIdx))"
  | _, _ => pure ()
  if let some (_, sym) := propForm? env name then
    let [a, b] := args | throw s!"prim {name}: expects 2 arguments"
    return s!"(decide ({← valText env a} {sym} {← valText env b}))"
  let fns := (env.prims.getD name #[]).filter (!·.decidable)
  let sized := fns.filter (·.arity == args.length)
  -- the IR gives each instance's dictionary too: every binder explicit, `_`
  -- for the implicit ones, the IR's arguments in order for the rest
  let withInst := fns.filter fun c =>
    c.arity < args.length && c.arity + (c.binders.filter (· == .inst)).length == args.length
  if sized.isEmpty && !withInst.isEmpty then
    let argContainers : List String := args.filterMap (argContainer? env)
    let fits := withInst.filter fun c => argContainers.all fun h =>
      c.heads.contains h || !(c.heads.any containerNames.contains)
    let some c := fits[0]? |
      throw s!"prim {name}: no Lean function takes these arguments (containers {argContainers})"
    let mut out := s!"(@{root (toString c.fn)}"
    let mut rest := args
    for b in c.binders do
      match b with
      | .typeParam | .implicit => out := out ++ " _"
      | .inst | .explicit | .proof =>
        let a :: r := rest | throw s!"prim {name}: fewer arguments than its Lean function"
        rest := r
        out := out ++ s!" ({← valText env a})"
    return out ++ ")"
  if sized.isEmpty then
    if fns.isEmpty then throw s!"prim {name}: no Lean function in Lower/Prims.lean"
    throw s!"prim {name}: no Lean function of {args.length} arguments in Lower/Prims.lean"
  let some f := choosePrim env name args want |
    throw s!"prim {name}: no Lean function takes these arguments (containers {args.filterMap (argContainer? env · none)})"
  -- each argument at the container the function takes there
  let wants : List (Option String) := f.heads.map fun h => if containerNames.contains h then some h else none
  let argText (i : Nat) (a : IR.Expr) : Except String String := valText env a (wants.getD i none)
  -- the Nat operations, as their notation: the same functions (`instHAdd`,
  -- `instDivNat`, …), and the form `omega` proves termination with
  if let [a, b] := args then
    if let some (_, sym) := infixNat.find? (·.1 == f.fn) then
      return s!"({← argText 0 a} {sym} {← argText 1 b})"
    -- `Int` and fixed-width: the type written out when both are literals
    -- (`(65 - 97 : UInt32)`), which nothing else would fix
    if let some (_, sym) := infixOps.find? (·.1 == f.fn) then
      let lit : IR.Expr → Bool := fun | .lit _ => true | _ => false
      if lit a && lit b then
        return s!"({← argText 0 a} {sym} {← argText 1 b} : {root (toString f.fn.getPrefix)})"
      return s!"({← argText 0 a} {sym} {← argText 1 b})"
  if let [a] := args then
    if prefixNeg.contains f.fn then
      return s!"(-{← argText 0 a})"
  let mut out := s!"({root (toString f.fn)}"
  let mut i := 0
  for a in args do
    out := out ++ s!" ({← argText i a})"
    i := i + 1
  return out ++ ")"

/-- The length of a list or an array (`list_done`). -/
partial def seqLen (env : Env) (xs : IR.Expr) : Except String String := do
  match argContainer? env xs with
  | some "Array" => pure s!"({← valText env xs}).size"
  | some "List" => pure s!"({← valText env xs}).length"
  | _ => throw "prim list_done: of a sequence the printer does not know to be a list or an array"

partial def argsText (env : Env) (args : List IR.Expr) : Except String String := do
  let mut s := ""
  for a in args do
    s := s ++ " (" ++ (← valText env a) ++ ")"
  return s

/-- A Bool condition, as a proposition. -/
partial def condText (env : Env) (c : IR.Expr) : Except String String := do
  if let .prim .list_done [xs, i] := c then
    return s!"{← seqLen env xs} ≤ {← valText env i}"
  if let .prim .index_lt [i, k] := c then
    return s!"{← valText env i} < {← valText env k}"
  if let .prim op [a, b] := c then
    if let some (_, sym) := propForm? env op.name then
      return s!"{← valText env a} {sym} {← valText env b}"
  pure s!"({← valText env c}) = true"

/-- A block of statements, as one Lean term. A block ends in a `return`, or in
an `if` or `match` whose arms do. -/
partial def blockText (env : Env) (depth : Nat) : List IR.Stmt → Except String String
  | [] => throw "block: no return at its end"
  | [.return_ e] => valTextTy env e env.ret
  | [.if_ c t e] => do
    let tb ← blockText env (depth + 1) t
    let eb ← blockText env (depth + 1) e
    pure s!"(if h{depth} : {← condText env c} then ({tb}) else ({eb}))"
  | [.match_ s ty arms dflt] => matchText env depth s ty arms dflt
  -- in a loop: `continue` is the next iteration, with the variables' values
  | [.continue_] => do
    let some (call, vs) := env.loop | throw "form continue: not in a loop"
    pure s!"{call} {" ".intercalate (vs.map ident)})"
  -- in a loop: an assignment of one of its variables rebinds it
  | .assign [(v, e)] :: rest => do
    let some (_, vs) := env.loop | throw "form assign: not in a loop (a statement before the end of a block)"
    unless vs.contains v do throw s!"form assign: of {v}, not a variable of the loop"
    let some t := env.vars.getD v none | throw s!"form assign: {v} is bound at two types"
    pure s!"(let {ident v} : {← tyText env t} := {← valTextTy env e (some t)}; {← blockText env depth rest})"
  -- an `if` whose `then` branch leaves the block (it ends in a `return` or
  -- a `continue` on every path: `blockText` refuses one that falls through)
  -- and whose `else` branch is empty: the rest of the block is the `else`
  | .if_ c t [] :: rest@(_ :: _) => do
    let tb ← blockText env (depth + 1) t
    let eb ← blockText env (depth + 1) rest
    pure s!"(if h{depth} : {← condText env c} then ({tb}) else ({eb}))"
  | .let_ n ty e :: rest => do
    -- a `ByteArray` (an array of `UInt8` in the IR) bound by name
    if ty == .array (.uint 8) && argContainer? env e == some "ByteArray" then
      let env' := { env with bytes := env.bytes.insert n }
      return s!"(let {ident n} : {root "ByteArray"} := {← valText env e (some "ByteArray")}; {← blockText env' depth rest})"
    let rhs ← valTextTy env e (some ty)
    -- the rest of the block knows `n`'s type, even where the function binds
    -- the name at another type elsewhere (`Env.vars` then has none)
    let env' := { env with vars := env.vars.insert n (some ty) }
    pure s!"(let {ident n} : {← tyText env ty} := {rhs}; {← blockText env' depth rest})"
  -- `declare n` and an `if` or `match` each of whose paths ends by assigning
  -- `n` (and only `n`): lowering's form of a `let` whose value branches
  | .declare n ty :: s@(.if_ ..) :: rest | .declare n ty :: s@(.match_ ..) :: rest => do
    if rest.isEmpty then throw "form declare: no statement after the branch that assigns it"
    let rhs ← valBlockText env (depth + 1) n [s]
    pure s!"(let {ident n} : {← tyText env ty} := {rhs}; {← blockText env depth rest})"
  -- `declare n`, then `let`s that do not read `n`, then the branch: the lets
  -- first (they come before the branch either way)
  | .declare n ty :: (l@(.let_ m _ e) :: rest) => do
    if m == n || (exprVars e).contains n then
      throw s!"form declare: a let after it reads or rebinds {n}"
    blockText env depth (l :: .declare n ty :: rest)
  -- `declare n`, statements that do not mention `n`, then the statement that
  -- gives it its value: `n := e` (read as `let n := e` there, as nothing read
  -- `n` before), or a branch that assigns it (the `declare` moves down to it)
  | .declare n ty :: rest => do
    let some i := rest.findIdx? (fun s => (stmtsNames [s]).contains n)
      | throw "form declare: never assigned"
    match rest[i]? with
    | some (.assign [(m, e)]) =>
      if m == n && !(exprVars e).contains n then
        blockText env depth (rest.take i ++ .let_ n ty e :: rest.drop (i + 1))
      else throw s!"form declare: the first statement that mentions {n} reads it"
    | some (.if_ ..) | some (.match_ ..) =>
      if i == 0 then throw s!"form declare: the branch after it is not the last statement"
      blockText env depth (rest.take i ++ .declare n ty :: rest.drop i)
    | _ => throw s!"form declare: the first statement that mentions {n} does not assign it"
  | s :: _ => throw s!"form {stmtKind s}: not transcribed here (a statement before the end of a block)"

/-- A block that ends by assigning `n` (and nothing else) instead of returning,
as the term of `n`'s value: `blockText` with `n := e` in place of `return e`. -/
partial def valBlockText (env : Env) (depth : Nat) (n : String) : List IR.Stmt → Except String String
  | [.assign [(m, e)]] => do
    unless m == n do throw s!"form assign: of {m}, not of the declared {n}"
    valText env e ((env.vars.getD n none).bind containerHead?)
  | [.if_ c t e] => do
    let tb ← valBlockText env (depth + 1) n t
    let eb ← valBlockText env (depth + 1) n e
    pure s!"(if h{depth} : {← condText env c} then ({tb}) else ({eb}))"
  | [.match_ s ty arms dflt] => do
    let scrut ← valText env s
    let mut alts : List String := []
    for arm in arms do
      match arm with
      | .mk ctor binds body =>
        let pat ← armPattern env ty ctor binds
        let rhs ← valBlockText env (depth + 1) n body
        alts := alts ++ [s!"{pat} => ({rhs})"]
    if let some d := dflt then
      alts := alts ++ [s!"_ => ({← valBlockText env (depth + 1) n d})"]
    pure s!"(match {scrut} with | {" | ".intercalate alts})"
  | .let_ m ty e :: rest => do
    if m == n then throw s!"form let: rebinds the declared {n}"
    let rhs ← valTextTy env e (some ty)
    pure s!"(let {ident m} : {← tyText env ty} := {rhs}; {← valBlockText env depth n rest})"
  | s :: _ => throw s!"form {stmtKind s}: not transcribed here (in a branch that assigns {n})"
  | [] => throw s!"form declare: a branch does not assign {n}"

/-- The pattern of an arm of a `match` on `ty`: a list, an option, or a user
type's constructor applied to every field (`_` for a field the arm does not bind). -/
partial def armPattern (env : Env) (ty : IR.Ty) (ctor : String) (binds : List (String × String)) :
    Except String String := do
  let local? (fld : String) : String := ((binds.find? (·.1 == fld)).map (ident ·.2)).getD "_"
  match ty, ctor with
  | .list _, "nil" => pure "[]"
  | .list _, "cons" => pure s!"({local? "head"} :: {local? "tail"})"
  | .option _, "none" => pure "none"
  | .option _, "some" => pure s!"(some {((binds.head?).map (ident ·.2)).getD "_"})"
  | .named n _, _ => do
    let some ut := env.types[n]? | throw s!"form match: {n} is not a Lean structure or inductive"
    let some cs := ut.ctors.lookup ctor | throw s!"form match: arm {ctor} is not a constructor of {n}"
    unless binds.all (fun b => cs.fields.any (·.1 == b.1)) do
      throw s!"form match: arm {ctor} binds a field {n} does not have"
    let mut s := root (toString cs.lean)
    for (f, _) in cs.fields do
      s := s ++ s!" {local? f}"
    pure s!"({s})"
  | _, _ => throw s!"form match: arm {ctor} is not transcribed here"

partial def matchText (env : Env) (depth : Nat) (s : IR.Expr) (ty : IR.Ty)
    (arms : List IR.Arm) (dflt : Option (List IR.Stmt)) : Except String String := do
  let scrut ← valText env s
  let mut alts : List String := []
  for arm in arms do
    match arm with
    | .mk ctor binds body =>
      let pat ← armPattern env ty ctor binds
      let rhs ← blockText env (depth + 1) body
      alts := alts ++ [s!"{pat} => ({rhs})"]
  if let some d := dflt then
    alts := alts ++ [s!"_ => ({← blockText env (depth + 1) d})"]
  pure s!"(match {scrut} with | {" | ".intercalate alts})"

end

mutual

/-- The functions an expression calls, directly. -/
partial def callsE : IR.Expr → List Name
  | .call f args => f :: args.flatMap callsE
  | .prim _ args => args.flatMap callsE
  | .apply f args => callsE f ++ args.flatMap callsE
  | .field e _ => callsE e
  | .construct _ _ args => args.flatMap (fun a => callsE a.2)
  | .lambda _ _ body => callsS body
  | _ => []

partial def callsS (ss : List IR.Stmt) : List Name := ss.flatMap callsStmt

partial def callsStmt : IR.Stmt → List Name
  | .let_ _ _ e | .var_ _ _ e | .return_ e => callsE e
  | .assign ts => ts.flatMap (fun t => callsE t.2)
  | .match_ s _ arms d =>
    callsE s ++ arms.flatMap (fun a => match a with | .mk _ _ b => callsS b) ++ (d.map callsS).getD []
  | .if_ c t e => callsE c ++ callsS t ++ callsS e
  | .loop b => callsS b
  | _ => []

end

/-- The user types a type mentions. -/
partial def tyRefs : IR.Ty → List Name
  | .named n args => n :: args.flatMap tyRefs
  | .list t | .array t | .option t => tyRefs t
  | .except a b | .prod a b | .map a b | .tmap a b => tyRefs a ++ tyRefs b
  | .fn args r => args.flatMap tyRefs ++ tyRefs r
  | _ => []

mutual

/-- The user types an expression mentions (its constructors, its lambdas' types). -/
partial def typeRefsE : IR.Expr → List Name
  | .call _ args | .prim _ args => args.flatMap typeRefsE
  | .apply f args => typeRefsE f ++ args.flatMap typeRefsE
  | .field e _ => typeRefsE e
  | .construct tn _ args => tn :: args.flatMap (fun a => typeRefsE a.2)
  | .lambda ps ret body => ps.flatMap (fun p => tyRefs p.2) ++ tyRefs ret ++ typeRefsS body
  | _ => []

partial def typeRefsS (ss : List IR.Stmt) : List Name := ss.flatMap typeRefsStmt

partial def typeRefsStmt : IR.Stmt → List Name
  | .let_ _ ty e | .var_ _ ty e => tyRefs ty ++ typeRefsE e
  | .declare _ ty => tyRefs ty
  | .assign ts => ts.flatMap (fun t => typeRefsE t.2)
  | .match_ s ty arms d =>
    typeRefsE s ++ tyRefs ty ++ arms.flatMap (fun a => match a with | .mk _ _ b => typeRefsS b)
      ++ (d.map typeRefsS).getD []
  | .if_ c t e => typeRefsE c ++ typeRefsS t ++ typeRefsS e
  | .loop b => typeRefsS b
  | .return_ e => typeRefsE e
  | _ => []

end

/-- The user inductive `n`, if it is one (`userType?`), by name. -/
def userTypes (names : List Name) : MetaM (Std.HashMap Name UserType) := do
  let mut m : Std.HashMap Name UserType := {}
  for n in names.eraseDups do
    match ← userType? n with
    | some ut => m := m.insert n ut
    | none => pure ()
  return m

/-- The explicit arguments of a Lean type (its syntactic `→` binders). -/
def explicitArity : Expr → Nat
  | .forallE _ _ b bi => (if bi.isExplicit then 1 else 0) + explicitArity b
  | _ => 0

/-- The functions of `fns` that are in a recursion of two or more (mutual):
each one calls another from which it is reached again. -/
def mutualRecursion (fns : Array IR.FnDecl) : Std.HashMap Name Name := Id.run do
  let calls : Std.HashMap Name (List Name) :=
    fns.foldl (fun m f => m.insert f.name ((callsS f.body).eraseDups)) {}
  -- the first function of `fns` reached from `g` that calls `f`, if `f` is reached from `g`
  let reaches (g f : Name) : Bool := Id.run do
    let mut seen : Std.HashMap Name Unit := {}
    let mut todo := [g]
    while !todo.isEmpty do
      let h := todo.head!
      todo := todo.tail!
      if h == f then return true
      if seen.contains h then continue
      seen := seen.insert h ()
      todo := (calls.getD h []) ++ todo
    return false
  let mut out : Std.HashMap Name Name := {}
  for f in fns do
    for g in calls.getD f.name [] do
      if g != f.name && reaches g f.name then
        out := out.insert f.name g
        break
  return out

/-- The functions of `fns` in a cycle with `f`: each reached from `f` and
reaching it again (`f` itself included). -/
def cycleOf (fns : Array IR.FnDecl) (f : Name) : List Name := Id.run do
  let calls : Std.HashMap Name (List Name) :=
    fns.foldl (fun m g => m.insert g.name ((callsS g.body).eraseDups)) {}
  let reach (a : Name) : List Name := Id.run do
    let mut seen : Std.HashMap Name Unit := {}
    let mut todo := [a]
    while !todo.isEmpty do
      let h := todo.head!
      todo := todo.tail!
      if seen.contains h then continue
      seen := seen.insert h ()
      todo := (calls.getD h []) ++ todo
    return seen.toList.map (·.1)
  return (reach f).filter fun g => (reach g).contains f

/-- A function lowering made, with no Lean declaration: a loop's helper
(`f.loop1`, the last component `loop` and a number), with no type parameters. -/
def isLoweringHelper (f : IR.FnDecl) : Bool :=
  f.typeParams.isEmpty && match f.name with
    | .str _ s => s.startsWith "loop" && (s.drop 4).all Char.isDigit && s.length > 4
    | _ => false

/-- Why the Lean signature of `f` is not the IR's, if it is not. -/
def signatureWhy (f : IR.FnDecl) : CoreM (Option String) := do
  let some ci := (← getEnv).find? f.name
    | -- a helper lowering made (a `for` loop's `loop1`): printed from its IR
      -- signature; there is no Lean function to prove it equal to
      if isLoweringHelper f then return none
      return some s!"signature: {f.name} is not in the environment"
  let k := explicitArity ci.type
  -- with type parameters, the signature `sigOf` reads (the `fun` `defText`
  -- writes binds the k-th implicit type binder by the IR's k-th type parameter)
  unless f.typeParams.isEmpty do
    if let .error why := sigOf f ci.type then return some why
  if f.typeParams.isEmpty && k != f.params.length then
    return some s!"signature: {k} explicit Lean arguments, {f.params.length} in the IR (erased arguments are not transcribed)"
  -- `USize` and `UInt64` are one IR type (`uint 64`, Lower/Basic.lean): a
  -- signature with a `USize` would print as a `UInt64` one, and not typecheck
  if (ci.type.find? (·.isConstOf ``USize)).isSome then
    return some "signature: USize is lowered as uint 64, which the printer does not tell from UInt64"
  return none

/-- The `list_done xs i` a statement list tests first, at any depth. -/
partial def firstDone : List IR.Stmt → Option (IR.Expr × String)
  | [] => none
  | s :: rest => (match s with
    | .if_ (.prim .list_done [xs, .var i]) _ _ => some (xs, i)
    | .if_ _ t e => (firstDone t).orElse fun _ => firstDone e
    | .let_ _ _ _ => none
    | _ => none).orElse fun _ => firstDone rest

/-- The measure a loop helper decreases: the length of the sequence its cursor
(a parameter of type `index`) runs over, less the cursor. -/
def loopMeasure (env : Env) (f : IR.FnDecl) : Option String := do
  let (xs, i) ← firstDone f.body
  guard (f.params.any fun (p, t) => p == i && t == .index)
  let len ← (seqLen env xs).toOption
  return s!"{len} - {ident i}"

/-- The heads of the fields a `match` on a user type binds, by the local
bound (`Env.armHeads`); a local bound at two heads is dropped. -/
partial def armLocalHeads (types : Std.HashMap Name UserType) (ss : List IR.Stmt) :
    Std.HashMap String (Option String) :=
  ss.foldl go {}
where
  add (m : Std.HashMap String (Option String)) (n h : String) : Std.HashMap String (Option String) :=
    match m[n]? with
    | some (some h') => if h' == h then m else m.insert n none
    | some none => m
    | none => m.insert n (some h)
  merge (a b : Std.HashMap String (Option String)) : Std.HashMap String (Option String) :=
    b.fold (fun m n h => match h with | some h => add m n h | none => m.insert n none) a
  go (m : Std.HashMap String (Option String)) : IR.Stmt → Std.HashMap String (Option String)
    | .if_ _ t e => merge (merge m (armLocalHeads types t)) (armLocalHeads types e)
    | .loop b => merge m (armLocalHeads types b)
    | .match_ _ ty arms d =>
      let m := match d with | some b => merge m (armLocalHeads types b) | none => m
      arms.foldl (fun m (.mk c binds b) =>
        let m := merge m (armLocalHeads types b)
        match ty with
        | .named t _ =>
          match (types[t]?.bind fun ut => ut.ctors.lookup c) with
          | some cs => binds.foldl (fun m (fld, l) =>
              match cs.heads.lookup fld with
              | some h => add m l h
              | none => m) m
          | none => m
        | _ => m) m
    | _ => m

/-- `env` for printing `f`: its locals' types, its result, its arm-bound locals' heads. -/
def fnEnv (env : Env) (f : IR.FnDecl) : Env :=
  let bs := (env.byteSigs[f.name]?.map (·.1)).getD []
  { env with vars := stmtLocals (f.params.foldl (fun m (p, t) => addLocal m p t) {}) f.body,
             ret := some f.ret,
             bytes := (f.params.zip (List.range f.params.length)).foldl
               (fun s ((p, _), i) => if bs.getD i false then s.insert p else s) {},
             armHeads := (armLocalHeads env.types f.body).fold
               (fun m n h => match h with | some h => m.insert n h | none => m) {} }

/-- The body of a function whose result is a `ByteArray`: one `return`, or
`let`s then one, its value printed at `ByteArray` (any other form is refused). -/
partial def valBlockReturn (env : Env) : List IR.Stmt → Except String String
  | [.return_ e] => valText env e (some "ByteArray")
  | .let_ n ty e :: rest => do
    let rhs ← valTextTy env e (some ty)
    let env' := { env with vars := env.vars.insert n (some ty) }
    pure s!"(let {ident n} : {← tyText env ty} := {rhs}; {← valBlockReturn env' rest})"
  | _ => throw "signature: a ByteArray result from a body other than lets and one return"

/-- Which explicit parameters of the Lean type `type` are `ByteArray`s, and
whether its result is; `none` when none is (`Env.byteSigs`). -/
def byteSig (type : Expr) : Option (List Bool × Bool) := Id.run do
  let mut ps : List Bool := []
  let mut t := type
  repeat
    match t with
    | .forallE _ d b bi =>
      if bi.isExplicit then ps := ps ++ [d.consumeMData.isConstOf ``ByteArray]
      t := b
    | _ => break
  let r := t.consumeMData.isConstOf ``ByteArray
  if r || ps.any id then some (ps, r) else none

/-- A function body that ends in `var`s and a `loop` (a `for` loop lowering
kept in place, `Examples.Raft.mergeEntries`): the loop as a recursive
definition of its own, `f.loopv1_ir`, printed before `f_ir`, whose parameters
are the outer locals the loop reads and the loop's variables; the body calls
it with their initial values. The loop must first test `stop ≤ i` and return:
`stop - i` is its measure (Lean checks that it decreases, or the definition
does not elaborate). Gives the loop's definition and the body with the call in
place of the loop, and `env` with the loop's definition among the callees. -/
def loopText (env : Env) (f : IR.FnDecl) : Except String (Option (String × List IR.Stmt × Env)) := do
  let some k := f.body.findIdx? (fun | .var_ .. => true | _ => false) | return none
  let pre := f.body.take k
  let tail := f.body.drop k
  let vars := tail.takeWhile (fun | .var_ .. => true | _ => false)
  let [.loop b] := tail.drop vars.length | return none
  let vs : List (String × IR.Ty × IR.Expr) := vars.filterMap fun
    | .var_ n t e => some (n, t, e)
    | _ => none
  let names := vs.map (·.1)
  if vs.any (fun (_, _, e) => (exprVars e).any names.contains) then
    throw "form var: an initial value reads a variable of the loop"
  -- a `let` before the loop of parameters only (`stop := entries.size`) is
  -- written in place in the loop, so the bound an index needs (`k <
  -- entries.size`) follows from the loop's test there
  let params := f.params.map (·.1)
  let inlined : List (String × IR.Expr) := pre.filterMap fun
    | .let_ n _ e => if (exprVars e).all params.contains && !names.contains n then some (n, e) else none
    | _ => none
  let inlined := inlined.filter fun (n, _) =>
    !(b.any fun | .let_ m _ _ => m == n | .assign ts => ts.any (·.1 == n) | _ => false)
  let sub : Std.HashMap String IR.Expr := inlined.foldl (fun m (n, e) => m.insert n e) {}
  let b := IR.substBlock {} sub b
  -- the measure, from the test that ends the loop
  let measure ← match b.head? with
    | some (.if_ (.prim .nat_le [x, .var i]) [.return_ _] []) =>
      if names.contains i then pure s!"{← valText env x} - {ident i}"
      else throw "form loop: its first test is not `stop ≤ i` on a variable of the loop"
    | _ => throw "form loop: it does not begin by testing its end"
  -- the outer locals it reads: parameters and the lets before it
  let outer := f.params.map (·.1) ++ pre.filterMap (fun | .let_ n _ _ => some n | _ => none)
  let read := stmtsNames b
  let fvs := (outer.filter read.contains).eraseDups.filter (!names.contains ·)
  let mut fvTys : List IR.Ty := []
  for v in fvs do
    let some t := env.vars.getD v none | throw s!"form loop: {v} is bound at two types"
    fvTys := fvTys ++ [t]
  let auxName := f.name.str "loopv1"
  let auxIr ← irName auxName
  let mut binders := ""
  for (v, t) in fvs.zip fvTys ++ vs.map (fun (n, t, _) => (n, t)) do
    binders := binders ++ s!" ({ident v} : {← tyText env t})"
  let call := s!"({auxIr}" ++ String.join (fvs.map (" " ++ ident ·))
  let body ← blockText { env with loop := some (call, names) } 0 b
  let text := s!"def {auxIr}{binders} : {← tyText env f.ret} :=\n  {body}\ntermination_by {measure}\n\n"
  let env' := { env with names := env.names.insert auxName (),
                         paramTys := env.paramTys.insert auxName (fvTys ++ vs.map (·.2.1)),
                         rets := env.rets.insert auxName f.ret }
  return some (text, pre ++ [.return_ (.call auxName (fvs.map .var ++ vs.map (·.2.2)))], env')

/-- The definition of `f_ir`, with the names of `env`. -/
def defText (env : Env) (f : IR.FnDecl) : Except String String := do
  let env := fnEnv env f
  -- a loop kept in place at the end of the body: a definition of its own first
  let (loopDef, f, env) ← match ← loopText env f with
    | some (t, body, env') => pure (t, { f with body }, env')
    | none => pure ("", f, env)
  let g ← irName f.name
  let byteRet := (env.byteSigs[f.name]?.map (·.2)).getD false
  let ret ← if byteRet then pure (root "ByteArray") else tyText env f.ret
  let body ← if byteRet then valBlockReturn env f.body else blockText env 0 f.body
  if let some sig := env.sigs[f.name]? then
    -- type parameters: f's own Lean type (`type_of%`, universes and
    -- instances included), its binders introduced in order: the k-th
    -- implicit type binder named as the IR's k-th type parameter (the IR's
    -- type variables), any other implicit one and an instance anonymously,
    -- an explicit one as the IR's parameter
    let mut binders := ""
    let mut ps := f.params
    let mut tps := f.typeParams
    let mut proofs := 0
    for b in sig.binders do
      match b with
      | .typeParam =>
        let t :: rest := tps | throw "signature: more implicit type binders than type parameters"
        tps := rest
        binders := binders ++ s!" \{{ident t}}"
      | .implicit => binders := binders ++ " {_}"
      | .inst =>
        if sig.instArgs then
          let (p, t) :: rest := ps | throw "signature: more instance binders than IR parameters"
          ps := rest
          binders := binders ++ s!" [{ident p} : {← tyText env t}]"
        else binders := binders ++ " [_]"
      | .explicit =>
        let (p, t) :: rest := ps | throw "signature: more explicit binders than IR parameters"
        ps := rest
        binders := binders ++ s!" ({ident p} : {← tyText env t})"
      -- a proof the IR erased: named, so the calls in the body find it
      | .proof =>
        binders := binders ++ s!" hp{proofs}"
        proofs := proofs + 1
    return loopDef ++ s!"def {g} : type_of% @{f.name} := fun{binders} =>\n  (({body}) : {ret})"
  let mut binders := ""
  for (p, t) in f.params do
    let ty ← if env.bytes.contains p then pure (root "ByteArray") else tyText env t
    binders := binders ++ s!" ({ident p} : {ty})"
  -- a loop over a cursor: it ends because the cursor approaches the length
  let term := match loopMeasure env f with
    | some m => s!"\ntermination_by {m}"
    | none => ""
  pure s!"{loopDef}def {g}{binders} : {ret} :=\n  {body}{term}"


/-- The fold a loop's helper computes, as a theorem with its proof, when the
helper has the plain shape lowering gives a `for` loop with no `break`: its
parameters the sequence `xs`, the cursor `i` and the state `s`; if `list_done
xs i` it returns `s`, else it binds the element `list_at xs i`, the next cursor
`i + 1` and other values of the element and the state, and calls itself on `xs`,
the next cursor and a new state `E`. Then it is the fold of `E` over the rest
of `xs`: `g xs i s = List.foldl (fun s x => E) s (xs.drop i)` (of `xs.toList` for
an array), proved by its functional induction. Callers' proofs rewrite with it. -/
def foldLemma (env : Env) (f : IR.FnDecl) : Option String := do
  let env := fnEnv env f
  let [(xs, xsTy), (i, .index), (st, stTy)] := f.params | none
  let [.if_ (.prim .list_done [.var xs', .var i']) [.return_ (.var st')] els] := f.body | none
  guard (xs' == xs && i' == i && st' == st)
  let some (.return_ (.call g [.var xs'', .var iN, e])) := els.getLast? | none
  guard (g == f.name && xs'' == xs)
  let lets := els.dropLast
  -- the element and the next cursor, and the other lets (which may not read `i`)
  let mut elem : Option (String × IR.Ty) := none
  let mut nextOk := false
  let mut others : List (String × IR.Ty × IR.Expr) := []
  for l in lets do
    match l with
    | .let_ n t (.prim .list_at [.var a, .var b]) =>
      if a == xs && b == i && elem.isNone then elem := some (n, t) else others := others ++ [(n, t, .prim .list_at [.var a, .var b])]
    | .let_ n _ (.prim .index_add [.var a, .lit (.nat 1)]) =>
      if a == i && n == iN then nextOk := true else none
    | .let_ n t v => others := others ++ [(n, t, v)]
    | _ => none
  let some (x, xTy) := elem | none
  guard nextOk
  guard (!(others.any fun (_, _, v) => (exprVars v).contains i) && !((exprVars e).contains i))
  let isArray := xsTy matches .array _
  let xsT ← (tyText env xsTy).toOption
  let stT ← (tyText env stTy).toOption
  let xT ← (tyText env xTy).toOption
  let mut lam := ""
  for (n, t, v) in others do
    lam := lam ++ s!"let {ident n} : {← (tyText env t).toOption} := {← (valText env v (containerHead? t)).toOption}; "
  lam := lam ++ (← (valText env e (containerHead? stTy)).toOption)
  let gName ← (irName f.name).toOption
  let seq := if isArray then s!"({ident xs}).toList" else ident xs
  let len := if isArray then s!"({ident xs}).size" else s!"({ident xs}).length"
  let letNames := " ".intercalate ((List.range lets.length).map (s!"l{·}"))
  let simps := ", ".intercalate ((List.range lets.length).map (s!"l{·}") ++ [s!"getElem!_pos {ident xs} i hb"])
  some (s!"theorem {gName}_fold ({ident xs} : {xsT}) ({ident i} : _root_.Nat) ({ident st} : {stT}) :\n" ++
    s!"    {gName} {ident xs} {ident i} {ident st} = _root_.List.foldl (fun ({ident st} : {stT}) ({ident x} : {xT}) => ({lam})) {ident st} (({seq}).drop {ident i}) := by\n" ++
    s!"  fun_induction {gName} {ident xs} {ident i} {ident st} with\n" ++
    s!"  | case1 i s h => rw [_root_.List.drop_eq_nil_of_le (by first | omega | (simp; omega) | simp_all)]; rfl\n" ++
    s!"  | case2 i s h {letNames} ih =>\n" ++
    s!"    have hb : i < {len} := by omega\n" ++
    s!"    rw [ih]\n" ++
    s!"    conv => rhs; rw [_root_.List.drop_eq_getElem_cons (by simpa using hb)]\n" ++
    -- the step at once: `simp` alone would fold `xs[i] :: xs.drop (i+1)`
    -- back into `xs.drop i` (`List.getElem_cons_drop`)
    s!"    rw [_root_.List.foldl_cons]\n" ++
    s!"    first\n" ++
    s!"      | (simp only [{simps}]; done)\n" ++
    s!"      | simp [{simps}]\n")

/-- Each function of `fns`, in order, with its printed definition or the reason
it is refused. Refused functions are dropped from the names other functions
may call, until every call goes to one that is printed. -/
def transcribeAll (fns : Array IR.FnDecl) :
    CoreM (Array (IR.FnDecl × Except String String) × Std.HashMap Name String) := do
  let prims ← primFns.run'
  let refs := fns.foldl (fun acc f =>
    acc ++ f.params.flatMap (fun p => tyRefs p.2) ++ tyRefs f.ret ++ typeRefsS f.body) ([] : List Name)
  let types ← (userTypes refs).run'
  let known : Std.HashMap Name Unit := fns.foldl (fun m f => m.insert f.name ()) {}
  let mut sigs : Std.HashMap Name Sig := {}
  for f in fns do
    unless f.typeParams.isEmpty do
      if let some ci := (← getEnv).find? f.name then
        if let .ok sig := sigOf f ci.type then sigs := sigs.insert f.name sig
  let rets : Std.HashMap Name IR.Ty := fns.foldl (fun m f => m.insert f.name f.ret) {}
  let paramTys : Std.HashMap Name (List IR.Ty) := fns.foldl (fun m f => m.insert f.name (f.params.map (·.2))) {}
  let mut byteSigs : Std.HashMap Name (List Bool × Bool) := {}
  for f in fns do
    if let some ci := (← getEnv).find? f.name then
      if let some b := byteSig ci.type then byteSigs := byteSigs.insert f.name b
  let mkEnv (live : Array IR.FnDecl) : Env :=
    { prims, types, vars := {}, names := live.foldl (fun m f => m.insert f.name ()) {}, known, sigs, rets,
      paramTys, byteSigs }
  let mut refused : Std.HashMap Name String := {}
  let mut live : Array IR.FnDecl := #[]
  let cyclic := mutualRecursion fns
  -- a mutual recursion is printed as a `mutual` block when its cycle in the
  -- IR is exactly a Lean mutual group (no helper lowering made in it), so
  -- that the group's `mutual_induct` proves the equations together
  let mut groups : Std.HashMap Name (List Name) := {}
  for f in fns do
    if let some g := cyclic[f.name]? then
      let cyc := cycleOf fns f.name
      let all := match (← getEnv).find? f.name with
        | some (.defnInfo d) => d.all
        | _ => []
      if !all.isEmpty && all.all cyc.contains && cyc.all all.contains && f.typeParams.isEmpty then
        groups := groups.insert f.name all
        match ← signatureWhy f with
        | some why => refused := refused.insert f.name why
        | none => live := live.push f
      else
        refused := refused.insert f.name s!"recursion mutual: {f.name} and {g} call each other, through a function that is not in their Lean mutual block"
    else
      match ← signatureWhy f with
      | some why => refused := refused.insert f.name why
      | none => live := live.push f
  let mut changed := true
  while changed do
    changed := false
    let env := mkEnv live
    let mut next : Array IR.FnDecl := #[]
    for f in live do
      match defText env f with
      | .ok _ => next := next.push f
      | .error why =>
        refused := refused.insert f.name why
        changed := true
    -- a mutual group is printed whole or not at all
    let liveNames := next.map (·.name)
    let mut kept : Array IR.FnDecl := #[]
    for f in next do
      match groups[f.name]? with
      | some all =>
        match all.find? (!liveNames.contains ·) with
        | some h =>
          refused := refused.insert f.name s!"recursion mutual: {h}, of its mutual block, is refused"
          changed := true
        | none => kept := kept.push f
      | none => kept := kept.push f
    live := kept
  let env := mkEnv live
  let mut texts : Std.HashMap Name String := {}
  let mut lemmas : Std.HashMap Name String := {}
  for f in live do
    if let .ok t := defText env f then texts := texts.insert f.name t
    if isLoweringHelper f then
      if let some l := foldLemma env f then lemmas := lemmas.insert f.name l
  -- callees before their callers (Lean reads a name only once it is defined);
  -- otherwise in the order of `fns`
  let byName : Std.HashMap Name IR.FnDecl := fns.foldl (fun m f => m.insert f.name f) {}
  let mut order : Array IR.FnDecl := #[]
  let mut placed : Std.HashMap Name Unit := {}
  for f in fns do
    -- a depth-first walk, callees first; a function on the path is not entered again
    let mut stack : List (IR.FnDecl × List Name) := [(f, (callsS f.body).eraseDups)]
    let mut onPath : Std.HashMap Name Unit := ({} : Std.HashMap Name Unit).insert f.name ()
    if placed.contains f.name then continue
    while !stack.isEmpty do
      match stack with
      | (g, c :: cs) :: up =>
        stack := (g, cs) :: up
        if let some h := byName[c]? then
          unless placed.contains c || onPath.contains c do
            onPath := onPath.insert c ()
            stack := (h, (callsS h.body).eraseDups) :: stack
      | (g, []) :: up =>
        stack := up
        onPath := onPath.erase g.name
        unless placed.contains g.name do
          placed := placed.insert g.name ()
          order := order.push g
      | [] => pure ()
  -- a mutual group: its block at its first function, a comment at the others
  let mut done : Std.HashMap Name Unit := {}
  for f in order do
    if let some all := groups[f.name]? then
      if done.contains f.name then
        texts := texts.insert f.name s!"-- {f.name}: in the mutual block above\n"
      else
        let defs := all.filterMap (texts[·]?)
        texts := texts.insert f.name ("mutual\n" ++ "\n".intercalate defs ++ "\nend\n")
        for h in all do done := done.insert h ()
  let parts := order.map fun f =>
    match texts[f.name]? with
    | some t => (f, .ok t)
    | none => (f, .error (refused.getD f.name "not transcribed"))
  pure (parts, lemmas)

/-- Each function of `fns`, in order, with its printed definition or the reason
it is refused (`transcribeAll`). -/
def transcribeParts (fns : Array IR.FnDecl) : CoreM (Array (IR.FnDecl × Except String String)) :=
  return (← transcribeAll fns).1

/-- The printed file for `mod`'s functions, from `transcribeParts`: each one's
definition, or a refusal line. A refusal's reason is one line: a comment that
wraps would leave code behind. -/
def renderModule (mod : Name) (parts : Array (IR.FnDecl × Except String String)) : String := Id.run do
  let live := parts.filter (·.2.isOk) |>.size
  let mut body := ""
  for (f, r) in parts do
    match r with
    | .ok t => body := body ++ t ++ "\n\n"
    | .error why =>
      let why := why.map (fun c => if c == '\n' then ' ' else c)
      body := body ++ s!"-- refused {f.name}: {why}\n"
  let head := s!"-- Typed transcription of {mod}'s plain IR (leanto dump-ir --lean {mod}).\n" ++
    "-- Generated: do not edit. Each `_ir` has its function's Lean signature; a refused\n" ++
    "-- function has no definition, and the line above it says why.\n" ++
    s!"-- transcribed: {live}, refused: {parts.size - live}\n" ++
    s!"import {mod}\n\n" ++
    "-- The printer names every `if` hypothesis and match variable, used or not.\n" ++
    "set_option linter.unusedVariables false\n\n"
  pure (head ++ body)

/-- The printed file for the functions `fns` of `mod`: each one transcribed,
or refused with its reason (`renderModule` of `transcribeParts`). -/
def transcribeModule (mod : Name) (fns : Array IR.FnDecl) : CoreM String := do
  let (parts, lemmas) ← transcribeAll fns
  -- after the definitions, the fold each loop helper computes (`foldLemma`)
  let folds := parts.filterMap fun (f, r) => if r.isOk then lemmas[f.name]? else none
  pure (renderModule mod parts ++ String.join (folds.toList.map (· ++ "\n")))

end Leanto.Transcribe
