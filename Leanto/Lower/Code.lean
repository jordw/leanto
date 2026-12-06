import Leanto.Lower.Const

/-!
# Lowering: code

LCNF code to IR statements: `lowerCode`, `lowerLetValue`, `lowerCases`.
Part of `Leanto.Lower` (Leanto/Lower.lean).
-/

namespace Leanto.Lower

open Lean Compiler LCNF
open Leanto.IR (Ty Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc Refine Invariant)

/-- A function value applied to arguments, `f a₁ … aₙ`, against the arity of
its type: with fewer arguments than it takes (`xs.filter (f k)`, Lean's own
`List.eraseDups`), a lambda over the missing ones, as `applyConst` does for
constants; with more (its result is a function), a call of the call. -/
def applyVar (f : FVarId) (args : Array (Arg .pure)) : FnM IR.Expr := do
  let fv ← varOf f
  let vs ← valueArgs args
  match (← get).tys[f]? with
  | some (.fn ps r) =>
    if vs.length == ps.length then return .apply fv vs
    if vs.length > ps.length then
      return .apply (.apply fv (vs.take ps.length)) (vs.drop ps.length)
    let mut xs := #[]
    for t in ps.drop vs.length do
      xs := xs.push (← fresh `a, t)
    return .lambda xs.toList r [.return_ (.apply fv (vs ++ xs.toList.map (.var ·.1)))]
  | _ => return .apply fv vs

mutual

partial def lowerCode (c : Code .pure) : FnM (List Stmt) := do
  match c with
  | .let decl k =>
    -- self tail call: `let r := self args; return r`
    if let .const f _ args _ := decl.value then
      if let .return r := k then
        let ctx ← read
        -- in an instance (`instCall?`), a call of its function at the same types
        let f ← match (← getThe State).insts.find? ctx.self with
          | some (base, _) => if f == base then pure ((← instCall? f args).getD f) else pure f
          | none => pure f
        if f == ctx.self && r == decl.fvarId && !ctx.inLambda && !ctx.noLoop then
          let vargs ← valueArgs args
          if vargs.length == ctx.selfParams.length then
            modify fun s => { s with loops := true }
            let targets := (ctx.selfParams.zip vargs).filter fun (p, e) =>
              match e with | .var v => v != p | _ => true
            return [.assign targets, .continue_]
    if (← get).erased.contains decl.fvarId then return (← lowerCode k)
    if let some op := nativeBEq? decl.type then
      if ofOrderPackage decl.value then
        let t ← ty decl.type
        let .app _ elemTy := decl.type | unreachable!
        let et ← ty elemTy
        let n ← bind decl.fvarId decl.binderName t
        let lam := IR.Expr.lambda [("a", et), ("b", et)] .bool [.return_ (.prim op [.var "a", .var "b"])]
        return .let_ n t (.construct ``BEq "mk" [("beq", lam)]) :: (← lowerCode k)
    match decl.value with
    | .lit (.nat k) =>
      modify fun s => { s with natLits := s.natLits.insert decl.fvarId k,
                               zeros := if k == 0 then s.zeros.insert decl.fvarId else s.zeros }
    | .lit (.usize v) => modify fun s => { s with usizeLits := s.usizeLits.insert decl.fvarId v.toNat }
    | .const ``Array.usize _ #[_, .fvar xs] _ =>
      modify fun s => { s with usizeArrs := s.usizeArrs.insert decl.fvarId xs }
    | .const ``List.nil _ _ _ => modify fun s => { s with nils := s.nils.insert decl.fvarId }
    | .const c _ args _ =>
      if let some (tn, a) := ctorIdxOf? (← getEnv) c args then
        modify fun s => { s with enumIdx := s.enumIdx.insert decl.fvarId (tn, a) }
      -- iteration whose order cannot matter: the host's order will do
      if let some op := iterOps.lookup c then
        if (← get).orderFree.contains decl.fvarId then
          let some (.fvar m) := args.toList.reverse.head? | throwError "partial application of `{c}`"
          let t ← ty decl.type
          let n ← bind decl.fvarId decl.binderName t
          return .let_ n t (.prim op [← varOf m]) :: (← lowerCode k)
      if c == ``String.Pos.Raw.mk then
        if let #[.fvar z] := args then
          if (← get).zeros.contains z then
            -- an argument of `splitOnAux` (which drops it), or a position
            -- like any other: the literal `0` where it is used (`varOf`)
            modify fun s => { s with zeroPos := s.zeroPos.insert decl.fvarId,
                                     tys := s.tys.insert decl.fvarId .nat }
            return (← lowerCode k)
    | _ => pure ()
    -- a slice's bounds, in `endExclusive - startInclusive` (`sliceBounds`)
    match decl.value with
    | .proj ``String.Slice i s _ =>
      if i == 1 || i == 2 then
        modify fun st => { st with sliceBounds := st.sliceBounds.insert decl.fvarId (s, i == 2) }
        return (← lowerCode k)
    | .proj tn 0 s _ =>
      if tn == ``String.Pos || tn == ``String.Pos.Raw then
        if let some b := (← get).sliceBounds[s]? then
          modify fun st => { st with sliceBounds := st.sliceBounds.insert decl.fvarId b }
          return (← lowerCode k)
    | _ => pure ()
    match decl.value with
    | .erased =>
      modify fun s => { s with erased := s.erased.insert decl.fvarId }
      lowerCode k
    | .proj ``Decidable _ s _ =>
      -- `Decidable` is a `Bool` at run time: `d # 0` is `d`
      let n ← nameOf s
      modify fun st => { st with names := st.names.insert decl.fvarId n,
                                 tys := st.tys.insert decl.fvarId .bool }
      lowerCode k
    | v =>
      -- the inside of a map (`m.inner`, `⟨m.inner.inner, _⟩`) is the map
      if isHashMapInternal decl.type then
        let at? (args : Array (Arg .pure)) (i : Nat) : Option FVarId :=
          match args[i]? with | some (.fvar id) => some id | _ => none
        let src? : Option FVarId := match v with
          | .proj _ 0 s _ => some s
          | .const ``Subtype.mk _ args _ => at? args 2
          | .const ``Std.DHashMap.mk _ args _ => at? args 4
          | _ => none
        if let some s := src? then
          if let some n := (← get).names[s]? then
            let t ← tyOf s
            modify fun st => { st with names := st.names.insert decl.fvarId n,
                                       tys := st.tys.insert decl.fvarId t }
            return (← lowerCode k)
        -- a fresh table, or the result of a (specialised) map operation on one
        if let some (kt, vt) := internalMapArgs? decl.type then
          let e ← lowerLetValue v
          let t := Ty.map (← ty kt) (← ty vt)
          let n ← bind decl.fvarId decl.binderName t
          if e matches .prim "map_empty" _ then
            modify fun s => { s with temps := s.temps.erase n }
          return .let_ n t e :: (← lowerCode k)
      if decl.type.isErased then
        modify fun s => { s with erased := s.erased.insert decl.fvarId }
        return (← lowerCode k)
      -- `HashMap.mk m`, `HashSet.mk m`: another name for the table `m`
      if let .const c _ args _ := v then
        if c == ``Std.HashMap.mk || c == ``Std.HashSet.mk then
          if let some (Arg.fvar s) := args[if c == ``Std.HashMap.mk then 4 else 3]? then
            if let some n := (← get).names[s]? then
              let t ← tyOf s
              modify fun st => { st with names := st.names.insert decl.fvarId n,
                                         tys := st.tys.insert decl.fvarId t }
              return (← lowerCode k)
      let mut e ← lowerLetValue v
      -- `xs.usize` other than a `for` loop's size: a `UInt64`
      if v matches .const ``Array.usize .. then
        unless (← get).natIdx.contains decl.fvarId do e := .prim "uint64_of_nat" [e]
      -- name the operation whose result has the unsupported type
      let t ← try varTy decl.fvarId decl.type catch err =>
        match v with
        | .const n .. => throwError "{err.toMessageData} (the result of `{n}`)"
        | _ => throw err
      let n ← bind decl.fvarId decl.binderName t
      -- an empty map has no element type of its own: keep the typed `let`
      if e matches .prim "map_empty" _ then
        modify fun s => { s with temps := s.temps.erase n }
      -- likewise a generic call with no value arguments (an instance such as
      -- `Array.instInhabited`): only the `let` says how it is instantiated
      if let .const _ _ args _ := v then
        if e matches .call _ [] && args.any (· matches .type ..) then
          modify fun s => { s with temps := s.temps.erase n }
      return .let_ n t e :: (← lowerCode k)
  | .fun decl k _ =>
    if (← get).erased.contains decl.fvarId then return (← lowerCode k)
    let t ← ty (← LCNF.instantiateForall decl.type (decl.params.map (mkFVar ·.fvarId)))
    let lam ← lowerLambda decl.params decl.value t
    let n ← bind decl.fvarId decl.binderName (.fn (lam.1.map (·.2)) t)
    return .let_ n (.fn (lam.1.map (·.2)) t) (.lambda lam.1 t lam.2) :: (← lowerCode k)
  | .jp decl k =>
    if jumpsPast decl.fvarId false k then
      -- a local function, called by each `goto`
      let t ← ty (← LCNF.instantiateForall decl.type (decl.params.map (mkFVar ·.fvarId)))
      let lam ← lowerLambda decl.params decl.value t
      let fnTy := Ty.fn (lam.1.map (·.2)) t
      let n ← bind decl.fvarId decl.binderName fnTy
      modify fun s => { s with jpFns := s.jpFns.insert decl.fvarId n }
      return .let_ n fnTy (.lambda lam.1 t lam.2) :: (← lowerCode k)
    -- A join point becomes variables assigned by each `goto` followed by its
    -- body: control falls through to it (docs/design.md §3.2).
    let mut declares := #[]
    let mut ps := #[]
    for p in decl.params do
      if p.type.isErased then
        modify fun s => { s with erased := s.erased.insert p.fvarId }
      else
        let t ← varTy p.fvarId p.type
        let n ← bind p.fvarId p.binderName t
        declares := declares.push (Stmt.declare n t)
        ps := ps.push n
    modify fun s => { s with jps := decl.fvarId :: s.jps, jpParams := s.jpParams.insert decl.fvarId ps.toList }
    let kStmts ← lowerCode k
    modify fun s => { s with jps := s.jps.drop 1 }
    let body ← lowerCode decl.value
    return declares.toList ++ kStmts ++ body
  | .jmp f args =>
    let st ← get
    if let some n := st.jpFns[f]? then
      return [.return_ (.apply (.var n) (← valueArgs args))]
    unless st.jps.head? == some f do
      throwError "unsupported join point: a jump past an enclosing join point"
    let ps := st.jpParams[f]?.getD []
    let vargs ← valueArgs args
    let targets := (ps.zip vargs).filter fun (p, e) => match e with | .var v => v != p | _ => true
    return if targets.isEmpty then [] else [.assign targets]
  | .cases cs => lowerCases cs
  | .return id =>
    if (← get).erased.contains id then return [.return_ (.lit .unit)]
    return [.return_ (← varOf id)]
  | .unreach _ => return [.unreachable_]
  | _ => throwError "internal: impure code"

partial def lowerLetValue (v : LetValue .pure) : FnM IR.Expr := do
  match v with
  | .lit (.nat n) => return .lit (.nat n)
  | .lit (.str s) => return .lit (.str s)
  | .lit (.uint8 v) => return .lit (.nat v.toNat)
  | .lit (.uint16 v) => return .lit (.nat v.toNat)
  | .lit (.uint32 v) => return .lit (.nat v.toNat)
  | .lit (.uint64 v) => return .lit (.nat v.toNat)
  | .lit (.usize v) => return .lit (.nat v.toNat)
  | .const n _ args _ =>
    let e ← lowerConst n args
    -- a `USize` literal passed as a `for` loop's size or index: a `Nat`
    if trustedUnsafe n then
      if let .call f vs := e then
        if vs.length == args.size then
          let mut out := #[]
          for ((v, a), k) in (vs.zip args.toList).zipIdx do
            let mut e := v
            if let .fvar id := a then
              if k + 3 == args.size || k + 2 == args.size then
                if let some x ← loopIndexArg? id then e := x
            out := out.push e
          return .call f out.toList
    return e
  | .fvar f args => applyVar f args
  | .proj tn i s _ =>
    if tn == ``String.Slice then throwError slicePositionsError
    let x ← varOf s
    if tn == ``Array || tn == ``Fin || tn == ``Vector then return x
    -- a position is its byte offset (`p.offset`, `p.byteIdx`)
    if tn == ``String.Pos || tn == ``String.Slice.Pos || tn == ``String.Pos.Raw then return x
    if tn == ``Subtype then return x
    if tn == ``Char then return .prim "char_val" [x]
    if tn == ``Leanto.Nat53 then return .prim "n53_to_nat" [x]
    if tn == ``Leanto.Int53 then return .prim "i53_to_int" [x]
    if tn == ``Std.HashSet then return x
    -- `m.size`, inlined to the size field of the raw table
    if tn == ``Std.DHashMap.Raw && i == 0 then return .prim "map_size" [x]
    if tn == ``Prod then
      return .prim (if i == 0 then "prod_fst" else "prod_snd") [x]
    let info ← typeInfo tn
    let some (_, fields) := info.ctors.head? | throwError "internal: projection of `{tn}`"
    let some (some f) := fields[i]? | throwError "internal: projection {i} of `{tn}`"
    return .field x f
  | .erased => throwError "internal: erased value"
  | _ => throwError "internal: impure value"

partial def lowerLambda (ps : Array (Param .pure)) (body : Code .pure) (_ret : Ty) :
    FnM (List (String × Ty) × List Stmt) := do
  let (tps, vps) ← lowerParams ps
  unless tps.isEmpty do throwError "polymorphic local functions are not supported"
  let saved := (← get).jps
  modify fun s => { s with jps := [] }
  let b ← withReader (fun c => { c with inLambda := true }) (lowerCode body)
  modify fun s => { s with jps := saved }
  return (vps, b)

/-- Bind an alternative's fields; returns `(field, local)` pairs. -/
partial def bindAltParams (params : Array (Param .pure)) (fields : List (Option String)) :
    FnM (List (String × String)) := do
  let mut out := #[]
  for (p, f) in params.toList.zip fields do
    match f with
    | none => modify fun s => { s with erased := s.erased.insert p.fvarId }
    | some f =>
      if p.type.isErased then
        modify fun s => { s with erased := s.erased.insert p.fvarId }
      else
        out := out.push (f, ← bind p.fvarId p.binderName (← ty p.type))
  return out.toList

partial def lowerCases (cs : Cases .pure) : FnM (List Stmt) := do
  let d ← varOf cs.discr
  let alts := cs.alts
  let findAlt (c : Name) : Option (Array (Param .pure) × Code .pure) :=
    alts.findSome? fun | .alt n ps k _ => if n == c then some (ps, k) else none | _ => none
  let default? : Option (Code .pure) :=
    alts.findSome? fun | .default k => some k | _ => none
  let branch (c : Name) : FnM (List Stmt) := do
    match findAlt c, default? with
    | some (ps, k), _ =>
      for p in ps do modify fun s => { s with erased := s.erased.insert p.fvarId }
      lowerCode k
    | none, some k => lowerCode k
    | none, none => return [.unreachable_]
  let fieldsOf (c : Name) (fields : List (Option String)) : FnM (List (String × String) × List Stmt) := do
    match findAlt c with
    | some (ps, k) => return (← bindAltParams ps fields, ← lowerCode k)
    | none => match default? with
      | some k => return ([], ← lowerCode k)
      | none => return ([], [.unreachable_])
  match cs.typeName with
  | ``Bool => return [.if_ d (← branch ``Bool.true) (← branch ``Bool.false)]
  | ``Decidable =>
    -- `Decidable` is a structure `⟨decide, proof⟩`, a `Bool` at run time:
    -- its `decide` field is the value itself
    match findAlt ``Decidable.intro with
    | some (ps, k) =>
      for p in ps do
        if p.type.isErased then
          modify fun s => { s with erased := s.erased.insert p.fvarId }
        else
          let n ← nameOf cs.discr
          modify fun s => { s with names := s.names.insert p.fvarId n,
                                   tys := s.tys.insert p.fvarId .bool }
      lowerCode k
    | none => branch ``Decidable.intro
  | ``Subtype =>
    -- `⟨val, property⟩`: the value itself, the proof erased
    match findAlt ``Subtype.mk with
    | some (ps, k) =>
      let t ← tyOf cs.discr
      for p in ps do
        if p.type.isErased then
          modify fun s => { s with erased := s.erased.insert p.fvarId }
        else
          let n ← nameOf cs.discr
          modify fun s => { s with names := s.names.insert p.fvarId n, tys := s.tys.insert p.fvarId t }
      lowerCode k
    | none => branch ``Subtype.mk
  | ``Unit | ``PUnit => branch ``PUnit.unit
  | ``Nat =>
    let zero ← branch ``Nat.zero
    let succ ← match findAlt ``Nat.succ with
      | some (ps, k) =>
        let p := ps[0]!
        let n ← bind p.fvarId p.binderName .nat
        pure (.let_ n .nat (.prim "nat_sub" [d, .lit (.nat 1)]) :: (← lowerCode k))
      | none => branch ``Nat.succ
    return [.if_ (.prim "nat_eq" [d, .lit (.nat 0)]) zero succ]
  | ``Int =>
    -- `Int.ofNat n` for `d ≥ 0`, `Int.negSucc n` (= -n-1) below zero
    let side (c : Name) (val : IR.Expr) : FnM (List Stmt) := do
      match findAlt c with
      | some (ps, k) =>
        let p := ps[0]!
        let n ← bind p.fvarId p.binderName .nat
        let body ← lowerCode k
        return if (IR.countBlock none {} body).contains n then .let_ n .nat val :: body else body
      | none => branch c
    -- the payload is a `Nat`: convert, so the IR stays well-typed
    let nonNeg ← side ``Int.ofNat (.prim "int_to_nat" [d])
    let neg ← side ``Int.negSucc (.prim "int_to_nat" [.prim "int_sub" [.prim "int_neg" [d], .lit (.nat 1)]])
    return [.if_ (.prim "int_le" [.lit (.nat 0), d]) nonNeg neg]
  | ``Fin | ``Vector | ``String.Pos.Raw | ``String.Pos | ``String.Slice.Pos =>
    -- `Fin n` is its value, `Vector α n` its array, a string position its
    -- byte offset; the proof is erased
    let c := if cs.typeName == ``Vector then ``Vector.mk else cs.typeName ++ `mk
    let some (ps, k) := findAlt c | return (← branch c)
    let p := ps[0]!
    for q in ps.toList.drop 1 do modify fun s => { s with erased := s.erased.insert q.fvarId }
    let t ← ty p.type
    return .let_ (← bind p.fvarId p.binderName t) t d :: (← lowerCode k)
  | ``Array =>
    -- an `Array` is its `List` at run time
    let some (ps, k) := findAlt ``Array.mk | return (← branch ``Array.mk)
    let p := ps[0]!
    let t ← ty p.type
    return .let_ (← bind p.fvarId p.binderName t) t d :: (← lowerCode k)
  | ``Prod =>
    let some (ps, k) := findAlt ``Prod.mk | return (← branch ``Prod.mk)
    let mut out := #[]
    for (p, op) in ps.toList.zip ["prod_fst", "prod_snd"] do
      let t ← ty p.type
      out := out.push (← bind p.fvarId p.binderName t, t, op)
    let body ← lowerCode k
    -- only the halves the body reads (`fun (k, _) => …` binds both;
    -- TypeScript's `noUnusedLocals` rejects the other, TS6133)
    let used := IR.countBlock none {} body
    return (out.toList.filter (used.contains ·.1)).map (fun (n, t, op) => Stmt.let_ n t (.prim op [d])) ++ body
  | ``List | ``Option | ``Except =>
    let ctors : List (Name × List (Option String)) := match cs.typeName with
      | ``List => [(``List.nil, []), (``List.cons, [some "head", some "tail"])]
      | ``Option => [(``Option.none, []), (``Option.some, [some "val"])]
      | _ => [(``Except.error, [some "error"]), (``Except.ok, [some "ok"])]
    let mut arms := #[]
    for (c, fs) in ctors do
      -- in the `[]` arm the compiler may use the discriminant for `[]`
      -- (the accumulator of an inlined `splitOn`)
      let isNil := c == ``List.nil && !(← get).nils.contains cs.discr
      if isNil then modify fun s => { s with nils := s.nils.insert cs.discr }
      let (binds, body) ← fieldsOf c fs
      if isNil then modify fun s => { s with nils := s.nils.erase cs.discr }
      arms := arms.push (Arm.mk (c.getString!) binds body)
    return [.match_ d (← tyOf cs.discr) arms.toList none]
  | tn =>
    let info ← typeInfo tn
    if info.isStruct then
      let (c, fields) := info.ctors.head!
      let some (ps, k) := findAlt c | return (← branch c)
      let mut out := #[]
      for (p, f) in ps.toList.zip fields do
        match f with
        | some f =>
          if p.type.isErased then
            modify fun s => { s with erased := s.erased.insert p.fvarId }
          else
            let t ← ty p.type
            out := out.push (Stmt.let_ (← bind p.fvarId p.binderName t) t (.field d f))
        | none => modify fun s => { s with erased := s.erased.insert p.fvarId }
      return out.toList ++ (← lowerCode k)
    let mut arms := #[]
    for (c, fs) in info.ctors do
      if (findAlt c).isSome then
        let (binds, body) ← fieldsOf c fs
        arms := arms.push (Arm.mk (localBase (Name.mkSimple c.getString!)) binds body)
    let dflt ← match default? with
      | some k => some <$> lowerCode k
      | none => pure none
    return [.match_ d (← tyOf cs.discr) arms.toList dflt]

end

end Leanto.Lower
