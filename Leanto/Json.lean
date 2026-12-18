import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap
import Std.Data.TreeSet

/-!
# The JSON encoding, in Lean (docs/design.md §3.5)

`Leanto.EncodeJson α` writes a value as JSON text, the encoding that the
generated codecs read and write (TS: `<Module>.codec.ts`), character for
character as `JSON.stringify` writes it: no whitespace, fields in
declaration order, strings escaped as `JSON.stringify` does.

```lean
deriving instance Leanto.EncodeJson for LineItem   -- or `deriving Leanto.EncodeJson`
#eval Leanto.encodeJson ({ sku := "a", unitCents := 250, qty := 3 } : LineItem)
-- {"sku":"a","unitCents":"250","qty":"3"}
```

- `Nat`/`Int`/`UIntN` are strings of decimal digits; `Bool` is a boolean;
  `String` and `Char` are strings; `Unit` is `null`.
- A structure is an object keyed by its field names; an enum-like inductive
  (no parameters, no constructor with a field) is its constructor's name;
  any other inductive is `{"tag": "<ctor>", <fields>}`. Proof fields are
  left out. A field named `tag` is written `tag_` (as in the generated TS).
- `Option α` is `null` or the value, boxed as `{"some": v}` when `α`'s own
  encoding can be `null` (`Unit`, `Option`).
- `Except ε α` is `{"ok": v}` / `{"error": e}`; `α × β` a 2-element array;
  `List`/`Array` arrays.
- `Fin n`, `Vector α n` and `{x // p x}` are their values: a `Nat`, an
  array, `x`. (Decoders reject what no such value encodes to: a `Fin n` not
  below `n`, a `Vector` of another size, a broken proof field.)
- `Std.HashMap` is an array of `[key, value]` pairs and `Std.HashSet` an
  array of elements, sorted by the JSON text of the key (code point order),
  so equal maps give equal text. (Generated code represents `HashSet α` and
  `HashMap α Unit` alike and encodes both as a set: in Lean, use `HashSet`.)

This is what the TS codecs are tested against (tests/vectors/Codecs.lean).
-/

namespace Leanto

class EncodeJson (α : Type u) where
  encodeJson : α → String
  /-- Whether the encoding can be `null`: an `Option` of `α` then boxes `some`. -/
  nullable : Bool := false

export EncodeJson (encodeJson)

namespace EncodeJson

def hex4 (n : Nat) : String :=
  let ds := Nat.toDigits 16 n
  String.ofList (List.replicate (4 - ds.length) '0' ++ ds)

/-- A JSON string literal, escaped as `JSON.stringify` escapes it. -/
def str (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    match c with
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
    | '\x08' => "\\b" | '\x0c' => "\\f"
    | c => if c.toNat < 0x20 then "\\u" ++ hex4 c.toNat else c.toString) ++ "\""

def arr (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

/-- `"key":value` pairs as an object. -/
def obj (kvs : List (String × String)) : String :=
  "{" ++ ",".intercalate (kvs.map fun (k, v) => str k ++ ":" ++ v) ++ "}"

def sorted (xs : List (String × String)) : List (String × String) :=
  (xs.toArray.qsort (fun a b => a.1 < b.1)).toList

/-- The IEEE-754 bits of `f` as a string of 16 lowercase hex digits. -/
def floatBitsHex (f : Float) : String :=
  let digit (n : Nat) : Char :=
    if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)
  let h := (List.range 16).reverse.map fun i => digit ((f.toBits.toNat >>> (4 * i)) % 16)
  String.ofList h

/-- `Float` as `"0x"` and the 16 hex digits of its IEEE-754 bits, so a
value round-trips exactly in every language (`-0`, `±Inf`, NaN's bits,
subnormals; docs/design.md §3.5, "Float"). The digits are the bits a `#{eval}`
host reads back with the `floatCodec`s. -/
instance : EncodeJson Float := ⟨fun f => str ("0x" ++ floatBitsHex f), false⟩

instance : EncodeJson Nat := ⟨fun n => str (toString n), false⟩
instance : EncodeJson Int := ⟨fun n => str (toString n), false⟩
instance : EncodeJson UInt8 := ⟨fun n => str (toString n.toNat), false⟩
instance : EncodeJson UInt16 := ⟨fun n => str (toString n.toNat), false⟩
instance : EncodeJson UInt32 := ⟨fun n => str (toString n.toNat), false⟩
instance : EncodeJson UInt64 := ⟨fun n => str (toString n.toNat), false⟩
instance : EncodeJson USize := ⟨fun n => str (toString n.toNat), false⟩
/-- `Int8`…`Int64`, `ISize`: a string of decimal digits, an optional `-`
(never `-0`), in `[-2^(bits-1), 2^(bits-1)-1]` (`docs/design.md §3.5`;
the decoders check the range, as for `UIntN`). The value is the signed one
(`IntN.toInt`; `IntN`'s structure over `UIntN` carries its twos-complement
bits, not the number a host would print). -/
instance : EncodeJson Int8 := ⟨fun n => str (toString n.toInt), false⟩
instance : EncodeJson Int16 := ⟨fun n => str (toString n.toInt), false⟩
instance : EncodeJson Int32 := ⟨fun n => str (toString n.toInt), false⟩
instance : EncodeJson Int64 := ⟨fun n => str (toString n.toInt), false⟩
instance : EncodeJson ISize := ⟨fun n => str (toString n.toInt), false⟩
instance : EncodeJson Bool := ⟨fun b => if b then "true" else "false", false⟩
instance : EncodeJson String := ⟨str, false⟩
instance : EncodeJson Char := ⟨fun c => str c.toString, false⟩
instance : EncodeJson Unit := ⟨fun _ => "null", true⟩

instance [EncodeJson α] : EncodeJson (List α) := ⟨fun xs => arr (xs.map encodeJson), false⟩
instance [EncodeJson α] : EncodeJson (Array α) := ⟨fun xs => arr (xs.toList.map encodeJson), false⟩
/-- `Fin n`, `Vector α n` and `{x // p x}` are encoded as their values
(their bounds are proofs); decoders check the bounds. -/
instance : EncodeJson (Fin n) := ⟨fun i => str (toString i.val), false⟩
instance [EncodeJson α] : EncodeJson (Vector α n) := ⟨fun xs => arr (xs.toList.map encodeJson), false⟩
instance {p : α → Prop} [inst : EncodeJson α] : EncodeJson (Subtype p) := ⟨fun x => encodeJson x.val, inst.nullable⟩

instance [inst : EncodeJson α] : EncodeJson (Option α) where
  encodeJson
    | none => "null"
    | some a => if inst.nullable then obj [("some", encodeJson a)] else encodeJson a
  nullable := true

instance [EncodeJson ε] [EncodeJson α] : EncodeJson (Except ε α) :=
  ⟨fun | .ok a => obj [("ok", encodeJson a)] | .error e => obj [("error", encodeJson e)], false⟩

instance [EncodeJson α] [EncodeJson β] : EncodeJson (α × β) :=
  ⟨fun (a, b) => arr [encodeJson a, encodeJson b], false⟩

instance [BEq κ] [Hashable κ] [EncodeJson κ] [EncodeJson ν] : EncodeJson (Std.HashMap κ ν) :=
  ⟨fun m => arr <| (sorted (m.toList.map fun (k, v) => (encodeJson k, encodeJson v))).map
    fun (k, v) => arr [k, v], false⟩

instance [BEq α] [Hashable α] [EncodeJson α] : EncodeJson (Std.HashSet α) :=
  ⟨fun s => arr <| (sorted (s.toList.map fun a => (encodeJson a, ""))).map (·.1), false⟩

/-- An ordered map: its pairs in key order (docs/design.md §3.3.1). -/
instance {cmp : κ → κ → Ordering} [EncodeJson κ] [EncodeJson ν] : EncodeJson (Std.TreeMap κ ν cmp) :=
  ⟨fun m => arr <| m.toList.map fun (k, v) => arr [encodeJson k, encodeJson v], false⟩

/-- An ordered set: its elements in key order. -/
instance {cmp : α → α → Ordering} [EncodeJson α] : EncodeJson (Std.TreeSet α cmp) :=
  ⟨fun s => arr <| s.toList.map encodeJson, false⟩

end EncodeJson

/-! ## The API encoding (docs/proposals/api-json.md)

`EncodeApiJson α` is `EncodeJson α` with three differences: `UInt8`,
`UInt16`, `UInt32` are JSON numbers; `Std.HashMap String ν` is an object
keyed by its strings, sorted by code point; everything else is the canonical
encoding, with the API encoding of its parts (so a `UInt8` field of a
structure is a number). `Nat53`/`Int53` are numbers in both (Bounded.lean).
Separate classes, not a flag: the canonical instances and their signatures
do not change. -/

class EncodeApiJson (α : Type u) where
  encodeApiJson : α → String
  /-- Whether the encoding can be `null`: an `Option` of `α` then boxes `some`. -/
  nullable : Bool := false

export EncodeApiJson (encodeApiJson)

namespace EncodeApiJson

open EncodeJson (arr obj sorted str)

-- the leaves whose encoding is the canonical one
instance : EncodeApiJson Nat := ⟨fun n => encodeJson n, false⟩
instance : EncodeApiJson Int := ⟨fun n => encodeJson n, false⟩
instance : EncodeApiJson UInt64 := ⟨fun n => encodeJson n, false⟩
instance : EncodeApiJson USize := ⟨fun n => encodeJson n, false⟩
instance : EncodeApiJson Int8 := ⟨fun n => encodeJson n, false⟩
instance : EncodeApiJson Int16 := ⟨fun n => encodeJson n, false⟩
instance : EncodeApiJson Int32 := ⟨fun n => encodeJson n, false⟩
instance : EncodeApiJson Int64 := ⟨fun n => encodeJson n, false⟩
instance : EncodeApiJson ISize := ⟨fun n => encodeJson n, false⟩
instance : EncodeApiJson Float := ⟨fun f => encodeJson f, false⟩
instance : EncodeApiJson Bool := ⟨fun b => encodeJson b, false⟩
instance : EncodeApiJson String := ⟨str, false⟩
instance : EncodeApiJson Char := ⟨fun c => encodeJson c, false⟩
instance : EncodeApiJson Unit := ⟨fun _ => "null", true⟩
instance : EncodeApiJson (Fin n) := ⟨fun i => encodeJson i, false⟩

-- the leaves that are JSON numbers
instance : EncodeApiJson UInt8 := ⟨fun n => toString n.toNat, false⟩
instance : EncodeApiJson UInt16 := ⟨fun n => toString n.toNat, false⟩
instance : EncodeApiJson UInt32 := ⟨fun n => toString n.toNat, false⟩

instance [EncodeApiJson α] : EncodeApiJson (List α) :=
  ⟨fun xs => arr (xs.map encodeApiJson), false⟩
instance [EncodeApiJson α] : EncodeApiJson (Array α) :=
  ⟨fun xs => arr (xs.toList.map encodeApiJson), false⟩
instance [EncodeApiJson α] : EncodeApiJson (Vector α n) :=
  ⟨fun xs => arr (xs.toList.map encodeApiJson), false⟩
instance {p : α → Prop} [inst : EncodeApiJson α] : EncodeApiJson (Subtype p) :=
  ⟨fun x => encodeApiJson x.val, inst.nullable⟩

instance [inst : EncodeApiJson α] : EncodeApiJson (Option α) where
  encodeApiJson
    | none => "null"
    | some a => if inst.nullable then obj [("some", encodeApiJson a)] else encodeApiJson a
  nullable := true

instance [EncodeApiJson ε] [EncodeApiJson α] : EncodeApiJson (Except ε α) :=
  ⟨fun | .ok a => obj [("ok", encodeApiJson a)] | .error e => obj [("error", encodeApiJson e)], false⟩

instance [EncodeApiJson α] [EncodeApiJson β] : EncodeApiJson (α × β) :=
  ⟨fun (a, b) => arr [encodeApiJson a, encodeApiJson b], false⟩

instance [BEq κ] [Hashable κ] [EncodeApiJson κ] [EncodeApiJson ν] : EncodeApiJson (Std.HashMap κ ν) :=
  ⟨fun m => arr <| (sorted (m.toList.map fun (k, v) => (encodeApiJson k, encodeApiJson v))).map
    fun (k, v) => arr [k, v], false⟩

/-- A string-keyed map is an object (declared after the general instance, so
it is the one chosen for `String` keys). Keys sort by code point. -/
instance [EncodeApiJson ν] : EncodeApiJson (Std.HashMap String ν) :=
  ⟨fun m => obj (sorted (m.toList.map fun (k, v) => (k, encodeApiJson v))), false⟩

instance [BEq α] [Hashable α] [EncodeApiJson α] : EncodeApiJson (Std.HashSet α) :=
  ⟨fun s => arr <| (sorted (s.toList.map fun a => (encodeApiJson a, ""))).map (·.1), false⟩

instance {cmp : κ → κ → Ordering} [EncodeApiJson κ] [EncodeApiJson ν] : EncodeApiJson (Std.TreeMap κ ν cmp) :=
  ⟨fun m => arr <| m.toList.map fun (k, v) => arr [encodeApiJson k, encodeApiJson v], false⟩

instance {cmp : α → α → Ordering} [EncodeApiJson α] : EncodeApiJson (Std.TreeSet α cmp) :=
  ⟨fun s => arr <| s.toList.map encodeApiJson, false⟩

end EncodeApiJson

/-! ## `deriving Leanto.EncodeJson` -/

namespace EncodeJson.Deriving

open Lean Elab Command Term Meta Deriving

/-- The JSON key of a field: its Lean name as written (`get?`, not escaped
as `«…»`); `tag` is `tag_` (the discriminant of unions). The generated
codecs use the same keys. -/
def key (n : Name) : String :=
  let s := n.eraseMacroScopes.toString (escape := false)
  if s == "tag" then "tag_" else s

/-- The class and its method, canonical or API (`api`). -/
def clsName (api : Bool) : Name := if api then ``EncodeApiJson else ``EncodeJson
def methName (api : Bool) : String := if api then "encodeApiJson" else "encodeJson"

/-- The instance `{ method := f }` of the class `api` selects. -/
def mkInst (api : Bool) (f : Term) : TermElabM Term :=
  if api then `({ encodeApiJson := $f }) else `({ encodeJson := $f })

def mkBody (api : Bool) (ctx : Deriving.Context) (header : Header) (indVal : InductiveVal) :
    TermElabM Term := do
  let isStruct := isStructure (← getEnv) indVal.name
  -- fields that are not proofs, per constructor
  let mut ctors : Array (Name × Array (Option (Ident × Name × Expr))) := #[]
  for ctorName in indVal.ctors do
    let ctorInfo ← getConstInfoCtor ctorName
    let fs ← forallTelescopeReducing ctorInfo.type fun xs _ => do
      let mut fs := #[]
      for i in *...ctorInfo.numFields do
        let x := xs[indVal.numParams + i]!
        let d ← x.fvarId!.getDecl
        if (← isProof x) || (← isType x) then fs := fs.push none
        else fs := fs.push (some (mkIdent (← mkFreshUserName `a), d.userName, d.type))
      return fs
    ctors := ctors.push (ctorName, fs)
  let isEnum := !isStruct && indVal.numParams == 0 && ctors.all (·.2.all (·.isNone))
  let mut alts := #[]
  for (ctorName, fs) in ctors do
    let ctorStr := ctorName.eraseMacroScopes.getString!
    let mut args := #[]
    for _ in *...indVal.numParams do args := args.push (← `(_))
    let mut parts : Array Term := #[]
    for f in fs do
      match f with
      | none => args := args.push (← `(_))
      | some (a, n, t) =>
        args := args.push a
        -- a field of a type of this block: its encoder directly; anything
        -- else (including `List T`, `Array T` of one) through the instances,
        -- which `mkAuxFunctions` makes local for the block's types
        let mine := ctx.typeInfos.zip ctx.auxFunNames |>.find? fun (iv, _) => t.isAppOf iv.name
        let v ← match mine with
          | some (_, f) => `($(mkIdent f) $a)
          | none => if api then `(Leanto.encodeApiJson $a) else `(Leanto.encodeJson $a)
        parts := parts.push (← `(($(quote (key n)), $v)))
    let rhs ← if isEnum then `(Leanto.EncodeJson.str $(quote ctorStr))
      else if isStruct then `(Leanto.EncodeJson.obj [$parts,*])
      else `(Leanto.EncodeJson.obj (("tag", Leanto.EncodeJson.str $(quote ctorStr)) :: [$parts,*]))
    let pat ← `(@$(mkIdent ctorName):ident $args:term*)
    let mut pats := #[]
    for _ in *...indVal.numIndices do pats := pats.push (← `(_))
    pats := pats.push pat
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $[$pats],* => $rhs:term))
  let discrs ← mkDiscrs header indVal
  let body ← `(match $[$discrs],* with $alts:matchAlt*)
  -- the encoders of the block's types as local instances (for a nested type,
  -- `List T` needs `EncodeJson T` while `T`'s is being defined); only for
  -- types without parameters
  let mut body := body
  for (iv, f) in ctx.typeInfos.zip ctx.auxFunNames do
    if iv.numParams == 0 then
      let inst ← mkInst api (mkIdent f)
      body ← `(letI : $(mkIdent (clsName api)) $(mkIdent iv.name) := $inst; $body)
  return body

open TSyntax.Compat in
/-- The encoders of every type in `declName`'s block (one type, a nested
one, or a `mutual` block), as one group of definitions, and the instances. -/
def mkAuxFunctions (api : Bool) (declName : Name) : TermElabM (Array Command) := do
  let ctx ← mkContext (clsName api) (methName api) declName
  let recursive := ctx.usePartial || ctx.typeInfos.size > 1 || ctx.typeInfos.any (fun iv => iv.isRec || iv.isNested)
  let mut fns := #[]
  let mut insts := #[]
  for i in *...ctx.typeInfos.size do
    let indVal := ctx.typeInfos[i]!
    let auxFun := mkIdent ctx.auxFunNames[i]!
    let header ← mkHeader (clsName api) 1 indVal
    let body ← mkBody api ctx header indVal
    let binders := header.binders
    fns := fns.push (← if recursive then
        `(partial def $auxFun:ident $binders:bracketedBinder* : String := $body:term)
      else `(def $auxFun:ident $binders:bracketedBinder* : String := $body:term))
    let argNames ← mkInductArgNames indVal
    let ibinders := (← mkImplicitBinders argNames) ++ (← mkInstImplicitBinders (clsName api) indVal argNames)
    let indType ← mkInductiveApp indVal argNames
    let instName := if i == 0 then ctx.instName else
      Name.mkSimple s!"instEncode{if api then "Api" else ""}Json{indVal.name.eraseMacroScopes.getString!}"
    insts := insts.push (← `(instance $(mkIdent instName):ident $ibinders:implicitBinder* :
      $(mkIdent (clsName api)) $indType := $(← mkInst api auxFun)))
  let group ← if fns.size == 1 then pure fns[0]! else `(mutual $fns:command* end)
  return #[group] ++ insts

def handler (api : Bool) (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size > 0 && (← declNames.allM isInductive) then
    -- one group per mutual block: `deriving … for A, B` of a block derives once
    let mut done : NameSet := {}
    for n in declNames do
      if done.contains n then continue
      let all ← liftTermElabM do
        let some (.inductInfo iv) := (← getEnv).find? n | return [n]
        return iv.all
      done := all.foldl (·.insert ·) done
      for cmd in ← liftTermElabM (mkAuxFunctions api n) do elabCommand cmd
    return true
  return false

initialize registerDerivingHandler ``EncodeJson (handler false)
initialize registerDerivingHandler ``EncodeApiJson (handler true)

end EncodeJson.Deriving

end Leanto
