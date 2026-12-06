import Leanto.Lower.Fn
import Leanto.Lower.PrimTable

/-!
# Lowering: constants

A call of a constant (`lowerConst`): string and position functions,
`applyConst`, the typed primitives and hash tables (`tablePrim`), `Pos`
arithmetic and the `!` operations. Part of `Leanto.Lower` (Leanto/Lower.lean).
-/

namespace Leanto.Lower

open Lean Compiler LCNF
open Leanto.IR (Ty Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc Refine Invariant)

/-- A string function taking a pattern (`String.dropWhile s pat`,
`String.Slice.contains s pat`, …): the operation's name in `Leanto.Impl`
and the positions of the string, the pattern and (for `replace`) the
replacement among its arguments. The pattern's type is argument 0. -/
def stringPatternFn? (n : Name) : Option (String × Nat × Nat × Option Nat) :=
  if n.getPrefix != `String && n.getPrefix != ``String.Slice then none else
  match n with
  | .str _ x =>
    let base : Option String := match x with
      | "takeWhile" => some "TakeWhile" | "dropWhile" => some "DropWhile"
      | "takeEndWhile" => some "TakeEndWhile" | "dropEndWhile" => some "DropEndWhile"
      | "dropPrefix?" => some "DropPrefix?" | "dropSuffix?" => some "DropSuffix?"
      | "dropPrefix" => some "DropPrefix" | "dropSuffix" => some "DropSuffix"
      | "startsWith" => some "StartsWith" | "endsWith" => some "EndsWith"
      | "contains" | "any" => some "Contains" | "all" => some "All"
      | "replace" => some "Replace"
      | _ => none
    base.map fun b => match b with
      -- `{ρ σ} [Iterator] [IteratorLoop] s pat [ToForwardSearcher]`
      | "Contains" => (b, 4, 5, none)
      -- `… {α} [ToSlice α] s pat [ToForwardSearcher] r`
      | "Replace" => (b, 6, 7, some 9)
      -- `{ρ} s pat [ForwardPattern]`
      | _ => (b, 1, 2, none)
  | _ => none

/-- A string function without a pattern, on a `String` or a `String.Slice`
(a slice is its contents): its definition in `Leanto.Impl`, or `none` for
the identity (`copy`, `toString`, `toSlice`). -/
def stringPlainFn? (n : Name) : Option (Option Name) :=
  let both (x : String) : Bool := n == Name.mkStr `String x || n == Name.mkStr ``String.Slice x
  if both "take" then some (some ``Leanto.Impl.stringTake)
  else if both "drop" then some (some ``Leanto.Impl.stringDrop)
  else if both "takeEnd" then some (some ``Leanto.Impl.stringTakeEnd)
  else if both "dropEnd" then some (some ``Leanto.Impl.stringDropEnd)
  else if both "trimAscii" then some (some ``Leanto.Impl.stringTrimAscii)
  else if both "trimAsciiStart" then some (some ``Leanto.Impl.stringTrimAsciiStart)
  else if both "trimAsciiEnd" then some (some ``Leanto.Impl.stringTrimAsciiEnd)
  else if n == ``String.Slice.copy || n == ``String.Slice.toString || n == ``String.toSlice then some none
  else none

/-- What a function on string positions lowers to (a position is its byte
offset, `Leanto.Impl`, "Positions"): a primitive, a definition in
`Leanto.Impl`, or one of its value arguments. -/
inductive PosFn where
  | prim (op : String)
  | impl (f : Name)
  /-- the `i`th value argument from the end (`0`: the last) -/
  | arg (i : Nat)
  /-- `p = endPos`: `nat_eq p (string_utf8_size s)` on `[s, p]` -/
  | atEnd
  /-- `nat_eq` on the last two value arguments (after the string) -/
  | eq
  /-- `Pos.Raw.next` on `[s, p]`: `p` plus the size of the character at `p`
  (written out, so that no function receives the string: in Rust that
  would clone it) -/
  | next
  /-- `Pos.Raw.atEnd` on `[s, p]`: `p ≥ utf8ByteSize s` -/
  | atEndRaw
  | zero

/-- The functions on string positions, on a `String` or a `String.Slice`
(whose positions count from its start, so that the same definitions
apply to its contents). Proof arguments are erased; the string comes
first, then the positions. -/
def posFns : List (Name × PosFn) := [
  -- sizes and bounds
  (``String.utf8ByteSize, .prim "string_utf8_size"), (``String.Slice.utf8ByteSize, .prim "string_utf8_size"),
  (``String.rawEndPos, .prim "string_utf8_size"), (``String.Slice.rawEndPos, .prim "string_utf8_size"),
  (``String.endPos, .prim "string_utf8_size"), (``String.Slice.endPos, .prim "string_utf8_size"),
  (``String.startPos, .zero), (``String.Slice.startPos, .zero),
  -- the primitives
  (``String.Pos.Raw.get, .prim "string_get"), (``String.get, .prim "string_get"),
  (``String.Pos.Raw.get', .prim "string_get"), (``String.get', .prim "string_get"),
  (``String.decodeChar, .prim "string_get"),
  (``String.Pos.get, .prim "string_get"), (``String.Slice.Pos.get, .prim "string_get"),
  (``String.Pos.Raw.isValid, .prim "string_is_valid"), (``String.Pos.Raw.isValidForSlice, .prim "string_is_valid"),
  (``String.Pos.Raw.prev, .prim "string_prev"), (``String.prev, .prim "string_prev"),
  (``String.Pos.Raw.extract, .prim "string_extract"), (``String.extract, .prim "string_extract"),
  -- raw positions
  (``String.Pos.Raw.get?, .impl ``Leanto.Impl.rawGet?), (``String.get?, .impl ``Leanto.Impl.rawGet?),
  (``String.Pos.Raw.get!, .impl ``Leanto.Impl.rawGetBang), (``String.get!, .impl ``Leanto.Impl.rawGetBang),
  (``String.Pos.Raw.next, .next), (``String.next, .next),
  (``String.Pos.Raw.next', .next), (``String.next', .next),
  (``String.Pos.Raw.atEnd, .atEndRaw), (``String.atEnd, .atEndRaw),
  -- valid positions, of a string or of a slice
  (``String.Pos.next, .next), (``String.Slice.Pos.next, .next), (``String.Slice.Pos.nextFast, .next),
  (``String.Pos.get?, .impl ``Leanto.Impl.posGet?), (``String.Slice.Pos.get?, .impl ``Leanto.Impl.posGet?),
  (``String.Pos.get!, .impl ``Leanto.Impl.posGetBang), (``String.Slice.Pos.get!, .impl ``Leanto.Impl.posGetBang),
  (``String.Pos.next?, .impl ``Leanto.Impl.posNext?), (``String.Slice.Pos.next?, .impl ``Leanto.Impl.posNext?),
  (``String.Pos.next!, .impl ``Leanto.Impl.posNextBang), (``String.Slice.Pos.next!, .impl ``Leanto.Impl.posNextBang),
  (``String.Pos.prev, .prim "string_prev"), (``String.Slice.Pos.prev, .prim "string_prev"),
  (``String.Pos.prev?, .impl ``Leanto.Impl.posPrev?), (``String.Slice.Pos.prev?, .impl ``Leanto.Impl.posPrev?),
  (``String.Pos.prev!, .impl ``Leanto.Impl.posPrevBang), (``String.Slice.Pos.prev!, .impl ``Leanto.Impl.posPrevBang),
  (``String.pos?, .impl ``Leanto.Impl.pos?), (``String.Slice.pos?, .impl ``Leanto.Impl.pos?),
  (``String.pos!, .impl ``Leanto.Impl.posBang), (``String.Slice.pos!, .impl ``Leanto.Impl.posBang),
  (``String.pos, .arg 0), (``String.Slice.pos, .arg 0),
  (``String.Pos.toSlice, .arg 0), (``String.Pos.ofToSlice, .arg 0),
  (``String.instDecidableEqPos, .eq), (``String.Slice.instDecidableEqPos, .eq),
  (``instDecidableEqRaw, .eq),
  (``String.instDecidableIsAtEnd, .atEnd), (``String.instDecidableIsAtEnd_1, .atEnd),
  -- slices between positions (a slice is its contents)
  (``String.sliceFrom, .impl ``Leanto.Impl.sliceFrom), (``String.Slice.sliceFrom, .impl ``Leanto.Impl.sliceFrom),
  (``String.sliceTo, .impl ``Leanto.Impl.sliceTo), (``String.Slice.sliceTo, .impl ``Leanto.Impl.sliceTo),
  (``String.slice, .prim "string_extract"), (``String.Slice.slice, .prim "string_extract"),
  -- a slice built from its string and bounds is the contents between them
  (``String.Slice.mk, .prim "string_extract"),
  (``String.slice?, .impl ``Leanto.Impl.slice?), (``String.Slice.slice?, .impl ``Leanto.Impl.slice?),
  (``String.slice!, .impl ``Leanto.Impl.sliceBang), (``String.Slice.slice!, .impl ``Leanto.Impl.sliceBang)]

/-- A search or split with a pattern that takes positions or gives them
(`String.find? s pat`, `String.Pos.find p pat`, `String.split s pat`): the
operation (a split's name in `Leanto.Impl` is `{op}{kind}`; the searches
are runtime primitives), the index of the pattern's type and those of the
value arguments (the string, the position if any, the pattern). -/
def stringSearchFn? (n : Name) : Option (String × Nat × List Nat) :=
  match n with
  | ``String.find? | ``String.Slice.find? => some ("stringFind?", 0, [4, 5])
  | ``String.find | ``String.Slice.find => some ("stringFind", 0, [4, 5])
  | ``String.revFind? => some ("stringRevFind?", 0, [4, 5])
  | ``String.Slice.revFind? => some ("stringRevFind?", 3, [4, 5])
  | ``String.Pos.find | ``String.Slice.Pos.find => some ("posFind", 0, [4, 5, 6])
  | ``String.Pos.revFind? | ``String.Slice.Pos.revFind? => some ("posRevFind?", 0, [4, 5, 6])
  | ``String.split | ``String.Slice.split => some ("stringSplit", 0, [3, 4])
  | ``String.splitInclusive | ``String.Slice.splitInclusive => some ("stringSplitInclusive", 0, [2, 3])
  | _ => none

/-- `Std.Iter.toList it` or `toArray` of the iterator of a `split`
(`isSplitIter`). -/
def splitIterOp? (n : Name) (args : Array (Arg .pure)) : Bool :=
  (n == ``Std.Iter.toList || n == ``Std.Iter.toArray) &&
    match args[0]? with | some (Arg.type α _) => isSplitIter α | _ => false

def ensureFn (n : Name) (usedBy : Option Name := none) : M Unit := do
  unless (← get).fnSeen.contains n || (← get).skip n do
    modify fun s => { s with fnSeen := s.fnSeen.insert n, fnQueue := s.fnQueue.push n,
                             usedBy := match usedBy with | some u => s.usedBy.insert n u | none => s.usedBy }

def typeInfo (n : Name) : FnM TypeInfo := do
  -- a slice is its contents: its fields (and a `match` on them) are rejected
  if n == ``String.Slice then throwError slicePositionsError
  lowerTy.ensureType n
  match (← getThe State).types[n]? with
  | some i => return i
  | none => throwError "internal: no type info for `{n}`"

/-- The value arguments of a call to a function of LCNF type `lcnfType`, as
`valueArgs`, with each function value curried to the parameters the callee
applies. Function types are uncurried (`Nat → Nat → Nat` is `.fn [Nat, Nat]
Nat`), and Lean merges `fun n => fun k => n + k` into one lambda of two
parameters; passed as `List.map`'s `f : α → β` (at `β := Nat → Nat`), the
callee applies it to one argument and expects a function back. Only the
callee's declared parameter type says how many it applies: there, such a
value becomes `fun a => fun b => g a b`. -/
def curryArgs (lcnfType : Expr) (args : Array (Arg .pure)) : FnM (List IR.Expr) := do
  let mut out := #[]
  let mut t := lcnfType
  for a in args do
    let d? := match t with | .forallE _ d _ _ => some d | _ => none
    t := match t with | .forallE _ _ b _ => b | t => t
    let some e := (← valueArgs #[a]).head? | continue
    let .fvar id := a | out := out.push e; continue
    let applied := d?.map (·.getForallBinderNames.length) |>.getD 0
    match (← get).tys[id]? with
    | some (.fn ps r) =>
      if applied > 0 && ps.length > applied then
        let mut first := #[]
        for pt in ps.take applied do first := first.push (← fresh `a, pt)
        let mut rest := #[]
        for pt in ps.drop applied do rest := rest.push (← fresh `b, pt)
        let call := IR.Expr.apply e ((first ++ rest).toList.map (.var ·.1))
        out := out.push (.lambda first.toList (.fn (ps.drop applied) r)
          [.return_ (.lambda rest.toList r [.return_ call])])
      else out := out.push e
    | _ => out := out.push e
  return out.toList

/-- Apply `n` (of LCNF type `lcnfType`) to `args`, building the full
application with `mk`. Fewer arguments than parameters give a lambda over the
rest (eta expansion); more give an application of the result. -/
def applyConst (n : Name) (args : Array (Arg .pure)) (mk : List IR.Expr → IR.Expr)
    (lcnfType? : Option Expr := none) : FnM IR.Expr := do
  let lcnfType ← match lcnfType? with
    | some t => pure t
    | none =>
      let some ci := (← getEnv).find? n | throwError "`{n}` not found"
      Meta.MetaM.run' (toLCNFType ci.type)
  let arity := lcnfType.getForallBinderNames.length
  if args.size == arity then return mk (← curryArgs lcnfType args)
  if args.size > arity then
    let first ← curryArgs lcnfType (args.extract 0 arity)
    return .apply (mk first) (← valueArgs (args.extract arity args.size))
  let mut rest ← LCNF.instantiateForall lcnfType (args.map (·.toExpr))
  let mut ps := #[]
  while true do
    match rest with
    | .forallE b d body _ =>
      if !d.isErased then
        ps := ps.push (← fresh b, ← ty d)
      rest := body
    | _ => break
  let ret ← ty rest
  return .lambda ps.toList ret [.return_ (mk ((← curryArgs lcnfType args) ++ ps.toList.map (.var ·.1)))]

/-- A typed primitive or hash table operation `n args` as the primitive `op`.
Instance arguments are dropped, even when a `let` shared with other calls
keeps them alive; a partial application (`probe.map s.contains`) becomes a
lambda; `withUnit` appends the `Unit` value of a set's map. -/
def tablePrim (n : Name) (args : Array (Arg .pure)) (op : String) (withUnit := false) :
    FnM IR.Expr := do
  if let some t := badCollection? n args then
    throwError "`{n}` from a `{t}` is not supported: only a `List` or an `Array` (inserting another table's elements depends on its order)"
  let some ci := (← getEnv).find? n | return .prim op (← valueArgs args)
  let mut insts := #[]
  let mut ty := ci.type
  for a in args do
    match ty with
    | .forallE _ d b bi =>
      -- (`Std.HashMap.insert` takes its `BEq`/`Hashable` as plain implicit
      -- arguments: an instance a `let` shares with `!=` is a value there)
      if bi.isInstImplicit || d.isAppOf ``BEq || d.isAppOf ``Hashable then insts := insts.push a
      -- the `BEq` instance the operation is given (a local one too, as a
      -- `let`; one that is not a closed term is rejected unless it comes
      -- from `deriving DecidableEq`)
      if d.isAppOf ``BEq && !op.startsWith "list_" then
        if let (Arg.fvar i, some (Arg.type k _)) := (a, args[0]?) then
          if let some v := (← get).beqVals[i]? then
            -- (a projection out of a bigger instance, e.g. of `Int`'s order
            -- package, is left to the check on the map's type)
            if !k.hasFVar && v.getAppFn.isConst then
              if let some m ← Meta.MetaM.run' (keyBEqError? s!"`{n}`" k v) then throwError m
      ty := b
    | _ => pure ()
  let instVs := (← valueArgs insts).filterMap fun | .var x => some x | _ => none
  applyConst n args fun vs =>
    let vs := vs.filter fun | .var x => !instVs.contains x | _ => true
    let vs := if arrayArgOps.contains op then listOfCollection n args vs else vs
    .prim op (if withUnit then vs ++ [.lit .unit] else vs)

/-- Is `e` an error of `keyBEqError?`? Such an error is final: `lowerFn` does
not retry the function from its stored LCNF, where the table operations are
specialisations with the instance built in (`Raw₀.insert._at_.f.spec_0`) and
no instance argument is left to check. -/
def isKeyBEqError (e : Exception) : CoreM Bool := do
  return ((← e.toMessageData.toString).splitOn "is not equality by value").length > 1

/-- The hash table (`Std.HashMap`, `HashSet`, `DHashMap` and their internals)
that constant `c` works on, for messages, and how well that names what the
user wrote: 3 for an operation (`HashSet.insert`), 2 for a constructor
(`HashSet.mk`, from `∅`), 0 for an internal Lean inlined (`DHashMap.mk`,
`Raw₀.insert`). -/
def hashTableOf? (c : Name) : Option (String × Nat) :=
  if c == ``Std.HashSet.mk then some ("`Std.HashSet`", 2)
  else if c == ``Std.HashMap.mk then some ("`Std.HashMap`", 2)
  else if (`Std.HashSet).isPrefixOf c || (`Std.HashMap).isPrefixOf c then some (s!"`{c}`", 3)
  else if (`Std.DHashMap).isPrefixOf c then some ("`Std.HashMap`", 0)
  else none

/-- Check the keys of every hash table in `code` (W1, audit/java/REPORT.md):
each `Std.HashMap`/`HashSet` operation, constructor and internal that takes a
`BEq` instance, whatever the instance is (a constant such as `instBEqCI`, an
application such as `instBEqProd …`, a local `let`; `beqVals` holds their
values), and each table type. A table that only lives in a local (built from
`∅` or `emptyWithCapacity`, never in a signature) reaches no other check:
its operations' instances are built into specialisations in the stored LCNF.
The first error that best names what the user wrote (`hashTableOf?`; a
table type: 1) is thrown. -/
partial def checkTableKeys (code : Code .pure) : FnM Unit := do
  let errs ← (go code).run #[]
  let best := errs.2.foldl (init := none) fun acc (p, m) =>
    match acc with
    | some (q, _) => if p > q then some (p, m) else acc
    | none => some (p, m)
  if let some (_, m) := best then throwError m
where
  check (what : String) (rank : Nat) (k : Expr) (inst? : Option Expr) :
      StateT (Array (Nat × MessageData)) FnM Unit := do
    let k ← substTy k
    if k.hasFVar || k.hasLooseBVars || !isValueKey (← getEnv) k then return
    if let some m ← Meta.MetaM.run' (keyBEqError? what k inst?) then
      modify (·.push (rank, m))
  /-- A table type in `t` (a `let`'s or a parameter's): its key with the
  type's own instance. -/
  checkTy (t : Expr) : StateT (Array (Nat × MessageData)) FnM Unit := do
    let found := t.find? fun e => match e.getAppFn.constName? with
      | some n => n == ``Std.HashMap || n == ``Std.HashSet || n == ``Std.DHashMap ||
          n == ``Std.DHashMap.Raw
      | none => false
    let some e := found | return
    let some k := e.getAppArgs[0]? | return
    let what := if e.isAppOf ``Std.HashSet then "`Std.HashSet`" else "`Std.HashMap`"
    check what (if e.isAppOf ``Std.HashSet || e.isAppOf ``Std.HashMap then 1 else 0) k none
  go (code : Code .pure) : StateT (Array (Nat × MessageData)) FnM Unit := do
    match code with
    | .let decl k =>
      checkTy decl.type
      if let .const c _ args _ := decl.value then
        if let some (what, rank) := hashTableOf? c then
          if let some ci := (← getEnv).find? c then
            let mut ty := ci.type
            for a in args do
              let .forallE _ d b _ := ty | break
              if d.isAppOf ``BEq then
                if let some k := d.getAppArgs[0]? then
                  -- the instance's value, if a `let` gives it; otherwise (a
                  -- parameter) the key type's own instance
                  let vals := (← getThe FnState).beqVals
                  let inst? := match a with
                    | .fvar i => vals[i]?
                    | _ => none
                  check what rank k inst?
              ty := b.instantiate1 a.toExpr
      go k
    | .fun decl k | .jp decl k =>
      for p in decl.params do checkTy p.type
      go decl.value; go k
    | .cases cs => for alt in cs.alts do go alt.getCode
    | _ => pure ()

/-- `T.ctorIdx a`, or `getObjTagNat a` with `a : T`, for a user inductive `T`:
`(T, a)`. -/
def ctorIdxOf? (env : Environment) (c : Name) (args : Array (Arg .pure)) : Option (Name × FVarId) :=
  match c, args with
  | ``getObjTagNat, #[.type (.const tn _) _, .fvar a] =>
    if (env.find? tn).any (· matches .inductInfo _) then some (tn, a) else none
  | .str tn "ctorIdx", #[.fvar a] =>
    if (env.find? tn).any (· matches .inductInfo _) then some (tn, a) else none
  | _, _ => none

/-- An inductive whose constructors take no arguments (and no parameters):
an enum in every backend. `Bool` is the host's own boolean. -/
def isEnumLike (env : Environment) (tn : Name) : Bool :=
  tn != ``Bool && match env.find? tn with
  | some (.inductInfo iv) =>
    iv.numParams == 0 && iv.numIndices == 0 && iv.ctors.all fun c =>
      match env.find? c with
      | some (.ctorInfo cv) => cv.numFields == 0
      | _ => false
  | _ => false

/-- `T` if `ty` is `DecidableEq T`, or `(a b : T) → Decidable (a = b)`. -/
def decEqOf? (ty : Expr) : Option Expr :=
  match ty with
  | .app (.const ``DecidableEq _) t => some t
  | .forallE _ t (.forallE _ t' (.app (.const ``Decidable _)
      (.app (.app (.app (.const ``Eq _) _) (.bvar 1)) (.bvar 0))) _) _ =>
    if t == t' then some t else none
  | _ => none

/-- `x = y` on the constructor indices of two values of an enum-like
inductive, or of one and a literal: the values compared directly. -/
def enumEq? (args : Array (Arg .pure)) : FnM (Option IR.Expr) := do
  let #[.fvar x, .fvar y] := args.filter (· matches .fvar _) | return none
  let st ← get
  let some (tn, a) := st.enumIdx[x]? | return none
  unless isEnumLike (← getEnv) tn do return none
  let info ← typeInfo tn
  match st.enumIdx[y]?, st.natLits[y]? with
  | some (tn', b), _ =>
    if tn' != tn then return none
    return some (.prim "enum_eq" [← varOf a, ← varOf b])
  | none, some k =>
    let some (c, _) := info.ctors[k]? | return none
    return some (.prim "enum_eq" [← varOf a, .construct tn (localBase (Name.mkSimple c.getString!)) []])
  | none, none => return none

/-- The message Lean prints when `n` (a `!` accessor) panics: its own
`panic!` (`PANIC at List.get!Internal Init.GetElem:333:18: invalid index`,
read from its definition, so it follows the Lean version), or for the
`@[extern]` array operations the C runtime's `Error: index out of bounds`. -/
def bangMessage (n : Name) : CoreM String := do
  let env ← getEnv
  let some v := (env.find? n).bind (·.value?) | return "Error: index out of bounds"
  let lit? (e : Expr) : Option String := match e with | .lit (.strVal s) => some s | _ => none
  let isMsg (e : Expr) := e.isAppOfArity ``panicWithPosWithDecl 7 &&
    (e.getAppArgs.extract 2 7).all fun a => (lit? a).isSome || a.nat?.isSome
  -- in the definition, or in its auxiliary ones (`List.get!Internal._f`, the
  -- body of its structural recursion)
  let aux := v.getUsedConstants.filterMap fun c => if n.isPrefixOf c then (env.find? c).bind (·.value?) else none
  let found := (#[v] ++ aux).findSome? (·.find? isMsg)
  match found with
  | some e =>
    let as := e.getAppArgs
    let str (i : Nat) := (lit? as[i]!).getD ""
    let num (i : Nat) := as[i]!.nat?.getD 0
    return s!"PANIC at {str 3} {str 2}:{num 4}:{num 5}: {str 6}"
  | none => return "Error: index out of bounds"

/-- A function on string positions (`posFns`), a search or split with a
pattern (`stringSearchFn?`), a position's constructor, the size of a slice
as Lean inlines it (`sliceBounds`), or the list of a split's pieces. -/
def lowerPosConst? (n : Name) (args : Array (Arg .pure)) : FnM (Option IR.Expr) := do
  -- `⟨n⟩ : Pos.Raw`, `⟨off, h⟩ : s.Pos`: the offset
  if n == ``String.Pos.Raw.mk || n == ``String.Pos.mk || n == ``String.Slice.Pos.mk then
    return some (← applyConst n args fun vs => vs.getLast?.getD (.lit (.nat 0)))
  if n == ``Nat.sub then
    if let #[.fvar a, .fvar b] := args then
      let sb := (← get).sliceBounds
      if let (some (sa, true), some (sb', false)) := (sb[a]?, sb[b]?) then
        if sa == sb' then return some (.prim "string_utf8_size" [← varOf sa])
  if let some f := posFns.lookup n then
    let r ← match f with
      | .prim op => applyConst n args (.prim op)
      | .impl g =>
        ensureFn g (← read).self
        applyConst n args (.call g)
      | .arg i => applyConst n args fun vs => vs.reverse[i]?.getD (.lit .unit)
      | .atEnd => applyConst n args fun vs => match vs with
        | [s, p] => .prim "nat_eq" [p, .prim "string_utf8_size" [s]]
        | vs => .prim "nat_eq" vs
      | .eq => applyConst n args fun vs => .prim "nat_eq" (vs.drop (vs.length - 2))
      | .zero => applyConst n args fun _ => .lit (.nat 0)
      | .next =>
        ensureFn ``Char.utf8Size (← read).self
        applyConst n args fun vs => match vs with
          | [s, p] => .prim "nat_add" [p, .call ``Char.utf8Size [.prim "string_get" [s, p]]]
          | vs => .prim "nat_add" vs
      | .atEndRaw => applyConst n args fun vs => match vs with
        | [s, p] => .prim "nat_le" [.prim "string_utf8_size" [s], p]
        | vs => .prim "nat_le" vs
    return some r
  if let some (op, ti, pos) := stringSearchFn? n then
    let some (Arg.type ρ _) := args[ti]? | throwError "partial application of `{n}` is not supported"
    let kind ← if ρ.isConstOf ``String || ρ.isConstOf ``String.Slice then pure "S"
      else if ρ.isConstOf ``Char then pure "C"
      else if ρ matches .forallE _ (.const ``Char _) (.const ``Bool _) _ then pure "P"
      else throwError "`{n}` is supported with a `String`, `Char` or `Char → Bool` pattern (not `{ρ}`)"
    unless pos.all (· < args.size) do throwError "partial application of `{n}` is not supported"
    let vs ← valueArgs (pos.toArray.map (args[·]!))
    -- searches: runtime primitives, which read the string where it is
    -- (`string_find` with a predicate, `string_find_str` with a string)
    if let (some s, some pat) := (vs.head?, vs.getLast?) then
      let q := if vs.length == 3 then vs[1]! else .lit (.nat 0)
      let pred ← if kind == "C" then do
          let x ← fresh `c
          pure (IR.Expr.lambda [(x, .char)] .bool [.return_ (.prim "char_eq" [.var x, pat])])
        else pure pat
      let size := IR.Expr.prim "string_utf8_size" [s]
      let fwd := if kind == "S" then IR.Expr.prim "string_find_str" [s, pat, q] else .prim "string_find" [s, pred, q]
      match op with
      | "stringFind?" => return some fwd
      | "stringFind" | "posFind" => return some (.prim "option_get_d" [fwd, size])
      | "stringRevFind?" | "posRevFind?" =>
        if kind == "S" then throwError "`{n}` with a `{ρ}` pattern is not supported"
        return some (.prim "string_rev_find" [s, pred, if vs.length == 3 then q else size])
      | _ => pure ()
    let impl := Name.mkStr `Leanto.Impl s!"{op}{kind}"
    unless (← getEnv).contains impl do
      throwError "`{n}` with a `{ρ}` pattern is not supported"
    ensureFn impl (← read).self
    return some (.call impl vs)
  if splitIterOp? n args then
    let some (Arg.fvar it) := args[3]? | throwError "partial application of `{n}` is not supported"
    let x ← varOf it
    return some (if n == ``Std.Iter.toList then x else .prim "array_to_list" [x])
  return none

/-- `!` accessors out of range: like Lean, print its message, then go on with
the value the primitive gives (`default`, the array unchanged or empty):
`panic_unless ok msg value`. Every part is a value already bound (LCNF
arguments are variables), so repeating `xs` and `i` costs nothing. -/
def bangOps : List (Name × String × Bool) := [(``List.get!Internal, "list_get_bang", false),
  (``Array.get!Internal, "list_get_bang", true), (``Array.eraseIdx!, "array_erase_idx_bang", true),
  (``Array.set!, "array_set", true)]

/-- Specialisations of the library's `unsafe` fast paths that stand for a safe
definition (`implemented_by`) and that leanto translates as written: the loop
`for x in arr` compiles to (`Array.forIn'Unsafe.loop`, which reads the array
by a `USize` index, a `Nat` here). -/
def trustedUnsafe (n : Name) : Bool :=
  match specBase? n with
  | some b => (privateToUserName? b).getD b == `Array.forIn'Unsafe.loop
  | none => false

/-- `USize` operations on a `for` loop's index or size (`FnState.natIdx`),
which are `Nat`s: the operations of `Array.forIn'Unsafe.loop`. -/
def loopIndexOps : List (Name × String) :=
  [(``USize.add, "nat_add"), (``USize.decLt, "nat_lt"), (``USize.decLe, "nat_le"),
   (``USize.decEq, "nat_eq"), (``instDecidableEqUSize, "nat_eq")]

/-- A `USize` literal or `xs.usize` that the user's code shares with a `for`
loop (a `UInt64`, not in `FnState.natIdx`), where the loop wants a `Nat`:
the literal as a `Nat`, `xs`'s size. -/
def loopIndexArg? (id : FVarId) : FnM (Option IR.Expr) := do
  let st ← get
  if st.natIdx.contains id then return none
  if let some v := st.usizeLits[id]? then return some (.lit (.nat v))
  if let some xs := st.usizeArrs[id]? then return some (.prim "array_size" [← varOf xs])
  return none

/-- The value arguments of an operation on a `for` loop's index: a `USize`
literal is a `Nat` literal there (`FnState.usizeLits`). -/
def loopIndexArgs (args : Array (Arg .pure)) : FnM (List IR.Expr) := do
  let mut out := #[]
  for a in args do
    if let .fvar id := a then
      if let some e ← loopIndexArg? id then out := out.push e; continue
    out := out ++ (← valueArgs #[a])
  return out.toList

/-- `xs.uget i` and the `USize` operations on a `for` loop's index (a `Nat`,
`FnState.natIdx`); `none` for the others, which `uintPrims` maps as
`UInt64`'s. -/
def lowerUSize? (n : Name) (args : Array (Arg .pure)) : FnM (Option IR.Expr) := do
  let idx := (← get).natIdx
  let onIdx := args.any fun | .fvar id => idx.contains id | _ => false
  if n == ``Array.uget then
    if onIdx then return some (.prim "array_get" (← loopIndexArgs args))
    return some (← applyConst n args fun
      | [xs, i] => .prim "array_get" [xs, .prim "uint64_to_nat" [i]]
      | vs => .prim "array_get" vs)
  unless onIdx do return none
  if n == ``USize.toNat then
    if let [x] ← loopIndexArgs args then return some x
  if let some op := loopIndexOps.lookup n then
    let vs ← loopIndexArgs args
    if vs.length == 2 then return some (.prim op vs)
  if n.getRoot == `USize then
    throwError "internal: `{n}` on the index of a `for` loop over an array"
  return none

/-- Lower a constant application `n args`. -/
def lowerConst (n : Name) (args : Array (Arg .pure)) : FnM IR.Expr := do
  -- string positions: byte offsets (`posFns`, `stringSearchFn?`)
  if let some r ← lowerPosConst? n args then return r
  -- string slicing and patterns (`Leanto.Impl`, "Slicing and patterns")
  if let some impl := stringPlainFn? n then
    match impl with
    | none => return ← applyConst n args fun | [x] => x | vs => vs.head!
    | some f =>
      ensureFn f (← read).self
      return ← applyConst n args (.call f)
  if let some (op, si, pi, ri) := stringPatternFn? n then
    let some (Arg.type ρ _) := args[0]? | throwError "partial application of `{n}` is not supported"
    let kind ← if ρ.isConstOf ``String || ρ.isConstOf ``String.Slice then pure "S"
      else if ρ.isConstOf ``Char then pure "C"
      else if ρ matches .forallE _ (.const ``Char _) (.const ``Bool _) _ then pure "P"
      else throwError "`{n}` is supported with a `String`, `Char` or `Char → Bool` pattern (not `{ρ}`)"
    if op == "Replace" then
      let some (Arg.type α _) := args[4]? | throwError "partial application of `{n}` is not supported"
      unless α.isConstOf ``String || α.isConstOf ``String.Slice do
        throwError "`{n}` is supported with a `String` replacement (not `{α}`)"
    let impl := match op, kind with
      | "StartsWith", "S" => ``Leanto.Impl.stringStartsWith
      | "StartsWith", "C" => ``Leanto.Impl.stringStartsWithChar
      | "EndsWith", "S" => ``Leanto.Impl.stringEndsWith
      | "EndsWith", "C" => ``Leanto.Impl.stringEndsWithChar
      | _, _ => Name.mkStr `Leanto.Impl s!"string{op}{kind}"
    let pos := [si, pi] ++ ri.toList
    unless pos.all (· < args.size) do throwError "partial application of `{n}` is not supported"
    -- substring search: each host's own, which is right on code points
    if kind == "S" && (op == "Contains" || op == "Replace") then
      return .prim (if op == "Contains" then "string_contains" else "string_replace")
        (← valueArgs (pos.toArray.map (args[·]!)))
    ensureFn impl (← read).self
    return .call impl (← valueArgs (pos.toArray.map (args[·]!)))
  let env ← getEnv
  -- equality on an enum-like inductive: the host's `==`
  if n == ``instDecidableEqNat || n == ``Nat.decEq || n == ``Nat.beq then
    if let some e ← enumEq? args then return e
  -- a `DecidableEq` instance of one (derived or not: it decides `a = b`,
  -- so it is equality whatever its body), applied to two values
  if let some (.const tn _) := (env.find? n).bind (decEqOf? ·.type) then
    if let #[.fvar a, .fvar b] := args then
      if isEnumLike env tn then
        return .prim "enum_eq" [← varOf a, ← varOf b]
  -- a constructor index Lean inlined: the type's own `ctorIdx`
  if n == ``getObjTagNat then
    if let some (tn, a) := ctorIdxOf? env n args then
      let f := tn.str "ctorIdx"
      ensureFn f (← read).self
      return .call f [← varOf a]
  let vargs ← valueArgs args
  match n with
  | ``Bool.true => return .lit (.bool true)
  | ``Bool.false => return .lit (.bool false)
  | ``Unit.unit | ``PUnit.unit => return .lit .unit
  | ``Nat.zero => return .lit (.nat 0)
  -- builtin constructors: through `applyConst`, so that a partial application
  -- (`xs.map (List.cons 0)`; LCNF eta-expands those, but nothing relies on
  -- it) becomes a lambda instead of a primitive with too few arguments
  | ``Nat.succ => applyConst n args fun vs => .prim "nat_add" (vs ++ [.lit (.nat 1)])
  | ``List.nil => applyConst n args (.prim "list_nil")
  | ``List.cons => applyConst n args (.prim "list_cons")
  | ``Option.none => applyConst n args (.prim "option_none")
  | ``Option.some =>
    let op ← match (args[0]? : Option (Arg .pure)) with
      | some (.type t _) => pure (if ← nullableArg t then "option_some_boxed" else "option_some")
      | _ => pure "option_some"
    applyConst n args (.prim op)
  | ``Prod.mk => applyConst n args (.prim "prod_mk")
  -- `⟨v, h⟩ : Fin n` is `v`; `⟨a, h⟩ : Vector α n` is `a`
  | ``Fin.mk | ``Vector.mk =>
    -- the bound `n` (a value) comes first, the proof is erased
    match vargs with
    | [_, v] => return v
    | _ => throwError "partial application of `{n}` is not supported"
  -- a subtype is its value; `attach` pairs each element with a proof, erased
  | ``Subtype.mk | ``Subtype.val | ``List.attach | ``List.attachWith | ``List.unattach
  | ``Array.attach | ``Array.attachWith | ``Array.unattach =>
    match vargs.getLast? with
    | some v => return v
    | none => throwError "partial application of `{n}` is not supported yet"
  | ``Except.ok => applyConst n args (.prim "except_ok")
  | ``Except.error => applyConst n args (.prim "except_error")
  | ``Array.mk => applyConst n args (.prim "array_to_list")
  | ``Char.mk => applyConst n args fun vs => .prim "char_of_nat" [.prim "uint32_to_nat" vs]
  -- `@[extern]` string functions whose Lean bodies work on UTF-8 bytes
  -- (`applyConst` always gives `mk` every value argument)
  | ``String.decLE => applyConst n args fun vs => .prim "bool_not" [.prim "string_lt" vs.reverse]
  | ``String.isEmpty => applyConst n args fun vs => .prim "string_eq" (vs ++ [.lit (.str "")])
  | ``String.splitOnAux =>
    let st ← get
    match args with
    | #[.fvar str, .fvar sep, .fvar b, .fvar i, .fvar j, .fvar acc] =>
      unless [b, i, j].all st.zeroPos.contains && st.nils.contains acc do
        throwError "`String.splitOnAux` from a position other than the start is not supported (it works on UTF-8 byte positions)"
      return .prim "string_split_on" [← varOf str, ← varOf sep]
    | _ => throwError "`String.splitOnAux` is only supported as the start of `String.splitOn`"
  | ``String.compare =>
    ensureFn ``Leanto.Impl.stringCompare (← read).self
    applyConst ``Leanto.Impl.stringCompare args (.call ``Leanto.Impl.stringCompare)
  | ``String.isPrefixOf =>
    -- `p.isPrefixOf s` is `s.startsWith p`
    ensureFn ``Leanto.Impl.stringStartsWith (← read).self
    applyConst n args fun
      | [p, s] => .call ``Leanto.Impl.stringStartsWith [s, p]
      | vs => .call ``Leanto.Impl.stringStartsWith vs.reverse
  | ``String.Slice.isEmpty => applyConst n args fun vs => .prim "string_eq" (vs ++ [.lit (.str "")])
  -- written over `Id` monads (`findSomeM?`, `findRevM?`) in the library:
  -- redirected to plain loops with the same meaning (Leanto/Impl.lean)
  | ``Array.findSome? | ``Array.findRev? | ``Array.findSomeRev? =>
    let impl := match n with
      | ``Array.findSome? => ``Leanto.Impl.arrayFindSome?
      | ``Array.findRev? => ``Leanto.Impl.arrayFindRev?
      | _ => ``Leanto.Impl.arrayFindSomeRev?
    -- (the same type parameters, in the same order: at an `Option`, a copy)
    let target := (← instCall? impl args).getD impl
    ensureFn target (← read).self
    applyConst impl args (.call target)
  -- `xs[i]?` on a list: the library walks it, an index into the array that
  -- holds it is O(1) (Leanto/Impl.lean)
  | ``List.get?Internal =>
    let impl := ``Leanto.Impl.listGet?
    let target := (← instCall? impl args).getD impl
    ensureFn target (← read).self
    applyConst impl args (.call target)
  | ``String.isNat | ``String.toNat? | ``String.isInt | ``String.toInt? =>
    let impl := match n with
      | ``String.isNat => ``Leanto.Impl.stringIsNat
      | ``String.toNat? => ``Leanto.Impl.stringToNat?
      | ``String.isInt => ``Leanto.Impl.stringIsInt
      | _ => ``Leanto.Impl.stringToInt?
    ensureFn impl (← read).self
    applyConst impl args (.call impl)
  -- a hash table's wrappers are the table itself (`HashSet.mk m`,
  -- `HashMap.mk m` from inlined operations); a fresh table is the empty map
  | ``Std.DHashMap.Raw.mk => return .prim "map_empty" []
  | ``Std.HashMap.mk | ``Std.HashSet.mk =>
    let i := if n == ``Std.HashMap.mk then 4 else 3
    let some (Arg.fvar id) := args[i]? | throwError "partial application of `{n}` is not supported"
    varOf id
  -- `panic!`, `get!`, `xs[i]!`: Lean prints the message and goes on with
  -- `default` (docs/design.md §3.4)
  | ``panicCore =>
    let [inst, msg] := vargs | throwError "partial application of `panicCore` is not supported"
    return .prim "panic" [msg, .field inst "default"]
  -- `Decidable` is a `Bool` at run time (docs/design.md §3.2): never build the
  -- structure (`Decidable.intro b proof` is `b`)
  | ``Decidable.isTrue => return .lit (.bool true)
  | ``Decidable.isFalse => return .lit (.bool false)
  | ``Decidable.intro =>
    let some b := vargs.head? | throwError "partial application of `Decidable.intro` is not supported"
    return b
  | _ => do
  if let some (_, op, isArray) := bangOps.find? (·.1 == n) then
    let msg ← bangMessage n
    return ← applyConst n args fun vs =>
      -- the list or array and the index: after the instance, if any
      let (xs, i) := match op, vs with
        | "list_get_bang", [_, xs, i] | _, xs :: i :: _ => (xs, i)
        | _, _ => (.lit .unit, .lit .unit)
      let size := .prim (if isArray then "array_size" else "list_length") [xs]
      .prim "panic_unless" [.prim "nat_lt" [i, size], .lit (.str msg), .prim op vs]
  if let some e ← lowerUSize? n args then return e
  if let some op := typedPrimOf? env n args then
    return ← tablePrim n args (← boxedOp n args op)
  if let some i := casts.lookup n then
    return ← applyConst n args fun vs => vs[i]?.getD (.lit .unit)
  -- `UInt8.toUInt32` and the other width conversions: through `Nat`
  -- (widening keeps the value, narrowing wraps)
  if let some (a, b) := uintConv? n then
    return ← applyConst n args fun vs => .prim s!"uint{b}_of_nat" [.prim s!"uint{a}_to_nat" vs]
  if let some op := primOf? n then
    return ← applyConst n args (.prim (← boxedOp n args op))
  if let some (_, op, withUnit) := setPrims.find? (·.1 == n) then
    let key := args[0]?.bind fun | .type t _ => some t | _ => none
    if let some k := key then
      unless isValueKey (← getEnv) k do
        throwError "`{n}` on elements of type `{k}` is not supported yet: generated sets compare elements by value, so they must be `Nat`, `Int`, `String`, `Char`, `Bool`, `UIntN`, or pairs, structures and enums of those"
    -- the value arguments after the instances: the set, then the element
    -- (`emptyWithCapacity`'s capacity is dropped)
    if op == "map_empty" then return .prim op []
    return ← tablePrim n args op withUnit
  if (`Std.HashSet).isPrefixOf n then
    if setOrdered.contains n then
      throwError "`{n}` is not supported: its result depends on the order of the set's elements, which comes from Lean's hash table layout. Keep a list of the elements alongside the set instead, or only use the list in ways that ignore its order (`HashSet.ofList (s.toList.map f)`, `length`, `any`, `all`, `contains`)"
    throwError "`{n}` has no native mapping yet; supported on `Std.HashSet`: `insert`, `contains`/`∈`, `erase`, `size`, `isEmpty`, `emptyWithCapacity`/`\{}`, `∪`, `∩`, `\\`, `filter`, `all`, `any`, `==`, `ofList`, `ofArray`, `insertMany`"
  -- a compiler specialisation of a mapped map operation (`Raw₀.contains._at_
  -- ….spec_2`, in the stored LCNF of do-blocks): the instances are fixed, and
  -- the map's type was checked where it was lowered
  if let some base := specBase? n then
    if let some op := mapPrims.lookup base then return .prim op vargs
    -- `alter`/`modify` specialised to their function (in a loop's stored
    -- LCNF): the function is inlined, even partly evaluated, into the
    -- specialisation's bucket code, and no argument is left to pass
    if let .str p op := base then
      if (op == "alter" || op == "modify") &&
          (p == `Std.DHashMap.Internal.Raw₀.Const || p == `Std.DHashMap.Internal.Raw₀) then
        throwError "`HashMap.{op}` in a `for` loop (or another `do` block) is not supported yet: there Lean specialises `{op}` to the function it is given (`{n}`), which inlines the function into Lean's own hash table code and leaves none to translate. Outside a `do` block it is supported: fold instead of looping (`xs.foldl (fun m x => m.{op} x f) m`), or use `getD`/`get?` with `insert` and `erase`"
  if (`Std.HashMap).isPrefixOf n || (`Std.DHashMap).isPrefixOf n then
    let key := args[0]?.bind fun | .type t _ => some t | _ => none
    if let some k := key then
      unless isValueKey (← getEnv) k do
        throwError "`{n}` on keys of type `{k}` is not supported yet: generated maps compare keys by value, so keys must be `Nat`, `Int`, `String`, `Char`, `Bool`, `UIntN`, or pairs, structures and enums of those"
    if mapOrdered.contains n then
      throwError "`{n}` is not supported: its result depends on the order of the map's entries, which comes from Lean's hash table layout. Iterate over a list of the keys instead (e.g. `peers.map (m.getD · d)`), or only use the list in ways that ignore its order (`HashSet.ofList (m.keys.map f)`, `length`, `any`, `all`, `contains`)"
    throwError "`{n}` has no native mapping yet; supported on `Std.HashMap`: `insert`, `get?`/`m[k]?`, `getD`, `contains`/`∈`, `erase`, `size`, `isEmpty`, `insertIfNew`, `alter` and `modify` (outside `do` blocks), `∪`, `∩`, `\\`, `filter`, `all`, `any`, `ofList`, `ofArray`, `insertMany`"
  if isExtern env n then
    throwError "`{n}` is implemented natively in Lean (`@[extern]`) and has no leanto primitive yet"
  match env.find? n with
  | some (.ctorInfo cv) =>
    let info ← typeInfo cv.induct
    let some (_, fields) := info.ctors.find? (·.1 == n) | throwError "internal: ctor `{n}`"
    -- positional args after the type's parameters, matched with field names
    let fieldArgs := args.toList.drop cv.numParams
    unless fieldArgs.length == fields.length do
      throwError "partial application of constructor `{n}` is not supported yet"
    let mut named := #[]
    for (a, f) in fieldArgs.zip fields do
      if let some f := f then
        match a with
        | .fvar id => named := named.push (f, ← varOf id)
        | _ => throwError "internal: constructor argument"
    -- a copy of the type at nullable arguments (`lowerTy.namedTy`) is a type of its own
    let mut tn := cv.induct
    if cv.numParams > 0 then
      let tyArgs := args.toList.take cv.numParams |>.map fun
        | .type t _ => t
        | .fvar id => .fvar id
        | _ => .const ``lcErased []
      try
        if let .named m _ ← ty (mkAppN (.const cv.induct []) tyArgs.toArray) then tn := m
      catch _ => pure ()
    return .construct tn (localBase (Name.mkSimple n.getString!)) named.toList
  | some (.defnInfo _) | some (.opaqueInfo _) =>
    let target := (← instCall? n args).getD n
    ensureFn target (← read).self
    applyConst n args (.call target)
  | some (.inductInfo _) => throwError "types as values are not supported: `{n}`"
  | none =>
    -- a compiler specialisation, only in the stored LCNF (do-blocks)
    let some d := getDeclCore? env baseExt n | throwError "`{n}` is not supported"
    ensureFn n (← read).self
    applyConst n args (.call n) (some d.type)
  | _ => throwError "`{n}` is not supported"

end Leanto.Lower
