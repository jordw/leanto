import Lean
import Leanto.IR

/-!
# `leanto vectors`: what can be generated, and the Lean program that generates it

`Plan.refusal` says why a function's signature cannot be drawn from (the
first reason found, with the parameter), or nothing. `Plan.program` writes
the Lean program that draws the vectors and prints them (Leanto/Vectors.lean
has the generators; Leanto/Cli.lean runs the program with `lean --run`).

Slices 1 and 2 (proposals/vectors.md, "Refusals"): `Nat`, `Int`, `Bool`,
`String`, `Char`, `UInt8`..`UInt64`, `Int8`..`Int64`, `Float`, `List`, `Array`,
`Option`, enumerations, structures and unions of those, without type
parameters, refined fields or recursion (a union's constructor is chosen
uniformly). A structure with invariants is drawn with its proofs, as a
parameter or result of an exported function; a union with an invariant on a
constructor is refused.
-/

open Lean (Name)

namespace Leanto.Vectors.Plan
open Leanto.IR

/-- The declarations the generator reads, over every module lowered. -/
structure Decls where
  types : Std.HashMap Name TypeDecl
  /-- The invariants of each type (`Module.invariants`): the proof fields a
  draw must satisfy, each checked by a generated `Bool` function. -/
  invariants : Std.HashMap Name (Array Invariant)

def Decls.ofModules (mods : Array Module) : Decls where
  types := mods.foldl (fun acc m => m.types.foldl (fun acc t => acc.insert t.name t) acc) {}
  invariants := mods.foldl (fun acc m => m.invariants.foldl (fun acc i =>
    acc.insert i.type ((acc.getD i.type #[]).push i)) acc) {}

/-- The named types a type mentions, with its arguments. -/
partial def namedIn : Ty → List Name
  | .named n as => n :: as.flatMap namedIn
  | .list t | .array t | .option t => namedIn t
  | .except a b | .prod a b | .map a b | .tmap a b => namedIn a ++ namedIn b
  | .fn as r => as.flatMap namedIn ++ namedIn r
  | _ => []

/-- The types a type declaration's fields mention. -/
def fieldNamed : TypeDecl → List Name
  | .struct _ _ fs => fs.flatMap (namedIn ·.ty)
  | .enum .. => []
  | .union _ _ cs => cs.flatMap (·.fields.flatMap (namedIn ·.ty))

/-- Whether `n` is among the types its own fields reach (directly or not). -/
partial def recursive (d : Decls) (n : Name) : Bool := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := match d.types[n]? with | some t => fieldNamed t | none => []
  while !todo.isEmpty do
    match todo with
    | [] => break
    | m :: rest =>
      todo := rest
      if m == n then return true
      if seen.contains m then continue
      seen := seen.insert m
      if let some t := d.types[m]? then todo := fieldNamed t ++ todo
  return false

/-- A type as Lean writes it, for messages. -/
partial def showTy : Ty → String
  | .nat => "Nat" | .int => "Int" | .bool => "Bool" | .string => "String" | .unit => "Unit"
  | .float => "Float" | .char => "Char" | .index => "Fin"
  | .uint b => s!"UInt{b}" | .sint b => s!"Int{b}"
  | .list t => s!"List {showTy t}" | .array t => s!"Array {showTy t}" | .option t => s!"Option {showTy t}"
  | .except e a => s!"Except {showTy e} {showTy a}" | .prod a b => s!"{showTy a} × {showTy b}"
  | .map k v => s!"HashMap {showTy k} {showTy v}" | .tmap k v => s!"TreeMap {showTy k} {showTy v}"
  | .named n [] => n.toString
  | .named n as => s!"{n.toString} {" ".intercalate (as.map showTy)}"
  | .var v => v
  | .fn as r => s!"{" → ".intercalate (as.map showTy)} → {showTy r}"
  | .bounded s => if s then "Int53" else "Nat53"
  | .strBuf => "String"

/-- Why a structure's invariants cannot be drawn with, or nothing. Each
invariant's check must be a decidable `Bool` function over plain data fields
of the structure; a proof field's own name is the invariant's field. -/
def invariantRefusal (fs : List Field) (invs : Array Invariant) : Option String :=
  invs.findSome? fun i =>
    match i.check with
    | .error e => some s!"its invariant (`{i.prop}`) is not decidable: {e}"
    | .ok (_, args) =>
      if !i.ctor.isEmpty then some s!"its invariant (`{i.prop}`) is on a constructor (an invariant on a union constructor is not generated yet)"
      else if fs.any (·.name == i.field) then
        some s!"field `{i.field}` is a refinement (a subtype or bound): not generated yet"
      else if args.any (fun a => !fs.any (·.name == a)) then
        some s!"its invariant (`{i.prop}`) reads a field that is not a plain data field"
      else none

/-- Why a type cannot be drawn from, or nothing: the first reason found.
`top`: the type is a parameter or result of an exported function (where a
type with invariants is generated as `Option`, see `genDecl`); inside another
type it is refused. -/
partial def tyRefusal (d : Decls) (top : Bool) : Ty → Option String
  | .nat | .int | .bool | .string | .char | .float => none
  | .uint b => if [8, 16, 32, 64].contains b then none
    else some s!"UInt{b} is not generated yet"
  | .sint b => if [8, 16, 32, 64].contains b then none
    else some s!"Int{b} is not generated yet"
  | .list t | .array t | .option t => tyRefusal d false t
  | .named n [] => declRefusal d top n
  | .named n _ => some s!"`{n}` has type arguments (generic types are not generated yet)"
  | t => some s!"`{showTy t}` is not generated yet"
where
  declRefusal (d : Decls) (top : Bool) (n : Name) : Option String :=
    match d.types[n]? with
    | none => some s!"`{n}` is not in the lowered modules"
    | some (.union _ ps cs) =>
      if !ps.isEmpty then some s!"`{n}` has type parameters (not generated yet)"
      else if cs.isEmpty then some s!"`{n}` has no constructors"
      else if !(d.invariants.getD n #[]).isEmpty then
        some s!"`{n}` has an invariant on a constructor (a proof field of a union): not generated yet"
      else if recursive d n then some s!"`{n}` is recursive: its generator would not terminate"
      else if cs.any (·.fields.any (·.refine != .plain)) then
        some s!"`{n}` has a constructor field with a refinement (Fin or Vector bound): not generated yet"
      else cs.findSome? fun c => c.fields.findSome? fun f =>
        (tyRefusal d false f.ty).map (s!"`{n}.{c.name}` field `{f.name}`: " ++ ·)
    | some (.enum _ [] _) => some s!"`{n}` has no constructors"
    | some (.enum ..) => none
    | some (.struct _ ps fs) =>
      let invs := d.invariants.getD n #[]
      if !ps.isEmpty then some s!"`{n}` has type parameters (not generated yet)"
      else if !invs.isEmpty && !top then
        some s!"`{n}` has an invariant (a field check) and is inside another type: only a parameter or result of an exported function is generated"
      else if recursive d n then some s!"`{n}` is recursive: its generator would not terminate"
      else if let some f := fs.find? (·.refine != .plain) then
        some s!"field `{n}.{f.name}` has a refinement (Fin or Vector bound): not generated yet"
      else if let some why := invariantRefusal fs invs then some s!"`{n}`: {why}"
      else (fs.findSome? fun f => (tyRefusal d false f.ty).map (s!"field `{n}.{f.name}`: " ++ ·))

/-- Why a function's draws cannot be checked against Lean, or nothing. -/
def refusal (d : Decls) (f : FnDecl) : Option String :=
  if !f.typeParams.isEmpty then some "it has type parameters (generic functions are not generated yet)"
  else if !f.requires.isEmpty then
    some s!"its signature has hypotheses or refined parameters ({", ".intercalate f.requires}): \
      a draw would need a precondition check (not generated yet)"
  else if f.curried > 0 then some "it returns a function (not generated yet)"
  else
    let params := f.params.findSome? fun (p, t) =>
      (tyRefusal d true t).map (s!"parameter `{p}`: " ++ ·)
    params.orElse fun _ => (tyRefusal d true f.ret).map (s!"result: " ++ ·)

/-- `n` and, before it, the types its fields name (depth first, each once). -/
partial def visitNamed (d : Decls) (n : Name) (acc : Array Name × Std.HashSet Name) :
    Array Name × Std.HashSet Name :=
  let (out, seen) := acc
  if seen.contains n then acc else
  let seen := seen.insert n
  match d.types[n]? with
  | none => (out, seen)
  | some t =>
    let (out, seen) := (fieldNamed t).foldl (fun acc m => visitNamed d m acc) (out, seen)
    (out.push n, seen)

/-- The named types a set of types mentions, closed under their fields, in an
order where each comes after the types its fields name. -/
def closure (d : Decls) (roots : List Ty) : Array Name :=
  let (out, _) := roots.foldl (fun acc t => (namedIn t).foldl (fun acc n => visitNamed d n acc) acc)
    ((#[] : Array Name), (∅ : Std.HashSet Name))
  out

/-! ## The file format and the draws' version -/

/-- The version of the vector file's format (the header's `leanto_vectors`). -/
def fileVersion : Nat := 1

/-- The version of the draws (the header's `dist`). Changing any draw in
Leanto/Vectors.lean bumps it: a seed then gives other values, so every host's
file changes (proposals/vectors.md, "The draw version"). 2: `Nat`, `Int` and
`UIntN` gained a bounds bucket (the integer edges, drawn on purpose). -/
def dist : Nat := 2

/-- The first line of a vector file: its versions and what was asked for. -/
def headerLine (mod : Name) (seed : UInt64) (count : Nat) : String :=
  s!"\{\"leanto_vectors\":{fileVersion},\"dist\":{dist},\"module\":\"{mod.toString}\",\"seed\":{seed},\"count\":{count}}"

/-! ## The Lean program -/

/-- A Lean identifier for a name: escaped as Lean needs (`«…»`). -/
def ident (n : Name) : String := n.toString

/-- The name of a type's generator (one identifier, in `Leanto.VectorsRun`). -/
def genName (n : Name) : String := "«gen " ++ n.toString (escape := false) ++ "»"

/-- The Lean expression of the generator of `t`. -/
partial def genExpr : Ty → String
  | .nat => "Leanto.Vectors.genNat"
  | .int => "Leanto.Vectors.genInt"
  | .bool => "Leanto.Vectors.genBool"
  | .string => "Leanto.Vectors.genString"
  | .uint 8 => "Leanto.Vectors.genUInt8"
  | .uint 16 => "Leanto.Vectors.genUInt16"
  | .uint 32 => "Leanto.Vectors.genUInt32"
  | .uint _ => "Leanto.Vectors.genUInt64"
  | .sint 8 => "Leanto.Vectors.genInt8"
  | .sint 16 => "Leanto.Vectors.genInt16"
  | .sint 32 => "Leanto.Vectors.genInt32"
  | .sint _ => "Leanto.Vectors.genInt64"
  | .char => "Leanto.Vectors.genChar"
  | .float => "Leanto.Vectors.genFloat"
  | .list t => s!"(Leanto.Vectors.genList {genExpr t})"
  | .array t => s!"(Leanto.Vectors.genArray {genExpr t})"
  | .option t => s!"(Leanto.Vectors.genOption {genExpr t})"
  | .named n _ => genName n
  -- unreachable: `refusal` rejects every other type first; if it were reached,
  -- this name would not exist in the program and Lean would refuse it
  | t => s!"(Leanto.Vectors.unsupported {showTy t})"

/-- The name of an invariant's check, in the vector program. -/
def checkName (inv : Invariant) : String :=
  "«check " ++ inv.type.toString (escape := false) ++ "." ++ inv.field ++ "»"

/-- The check of an invariant, in Lean: `decide` of its proposition (as Lean
prints it) over the fields it reads. The lowering's own check functions exist
only in leanto's process, so the vector program states the same decision; the
proposition was decided there, so it is decidable here too (if it were not,
this definition would fail to compile and nothing would be written). -/
def invariantCheck (fs : List Field) (inv : Invariant) : String :=
  match inv.check with
  | .error _ => ""  -- unreachable: `invariantRefusal` rejects it
  | .ok (_, args) =>
    let binders := args.map fun a =>
      let ty := (fs.find? (·.name == a)).map (showTy ·.ty) |>.getD "Nat"
      s!" ({ident (Name.mkSimple a)} : {ty})"
    s!"def {checkName inv}{String.join binders} : Bool := decide ({inv.prop})\n"

/-- The generator of a structure with invariants, in Lean: `Option S`. Each try
draws the data fields, tests every invariant's check, and builds the structure
with the proofs (`of_decide_eq_true` of the check's `true`); `none` if no try
of 100 passed. The checks are `invariantCheck`'s (the proposition, decided
here; see there). -/
def genInvStruct (n : Name) (fs : List Field) (invs : Array Invariant) : String := Id.run do
  let localOf (a : String) : String :=
    match fs.findIdx? (·.name == a) with
    | some i => s!"x{i}"
    | none => "x_unknown"  -- unreachable: `invariantRefusal` rejects it
  let mut ls : Array String := #[]
  let checks := invs.toList.map (invariantCheck fs) |> String.join
  let mut ind := "    "
  for (f, i) in fs.zipIdx do
    ls := ls.push s!"{ind}let x{i} ← {genExpr f.ty}"
  for (inv, j) in invs.zipIdx do
    if let .ok (_, args) := inv.check then
      ls := ls.push s!"{ind}if h{j} : {checkName inv} {" ".intercalate (args.map localOf)} = true then"
      ind := ind ++ "  "
  let named := fs.zipIdx.map fun (f, i) => s!" ({ident (Name.mkSimple f.name)} := x{i})"
  let proofs := invs.zipIdx.map fun (inv, j) =>
    s!" ({ident (Name.mkSimple inv.field)} := of_decide_eq_true h{j})"
  ls := ls.push s!"{ind}return some ({ident (Name.str n "mk")}{String.join (named ++ proofs.toList)})"
  checks ++ s!"def {genName n} : Leanto.Vectors.Gen (Option {ident n}) := do\n  for _ in [0:100] do\n" ++
    "\n".intercalate ls.toList ++ "\n  return none\n"

/-- The generator of a union, in Lean: a constructor chosen uniformly, then its
fields in order (a union's constructors have no invariants: see `tyRefusal`). -/
def genUnion (n : Name) (cs : List Ctor) : String :=
  let k := cs.length
  let arms := cs.zipIdx.map fun (c, i) =>
    let draws := c.fields.zipIdx.map fun ((f : Field), j) => s!"      let y{j} ← {genExpr f.ty}\n"
    let args := String.join (c.fields.zipIdx.map fun (_, j) => s!" y{j}")
    let rhs := s!"      return {ident (Name.str n c.name)}{args}\n"
    if i + 1 == k then s!"    | _ => do\n{String.join draws}{rhs}"
    else s!"    | {i} => do\n{String.join draws}{rhs}"
  s!"def {genName n} : Leanto.Vectors.Gen {ident n} := do\n  match (← Leanto.Vectors.below {k}) with\n" ++
    String.join arms

/-- The generator of a structure without invariants, in Lean. -/
def genPlainStruct (n : Name) (fs : List Field) : String :=
  let args := fs.map fun f => s!"(← {genExpr f.ty})"
  s!"def {genName n} : Leanto.Vectors.Gen {ident n} := do\n  return {ident (Name.str n "mk")}{String.join (args.map (" " ++ ·))}\n"

/-- The generator of one type declaration, in Lean. -/
def genDecl : TypeDecl → Array Invariant → String
  | .struct n _ fs, invs =>
    if !invs.isEmpty then genInvStruct n fs invs else genPlainStruct n fs
  | .enum n ctors _, _ =>
    let k := ctors.length
    let arms := (ctors.zipIdx.map fun (c, i) =>
      let rhs := s!"return {ident (Name.str n c)}"
      if i + 1 == k then s!"    | _ => {rhs}" else s!"    | {i} => {rhs}")
    s!"def {genName n} : Leanto.Vectors.Gen {ident n} := do\n  match (← Leanto.Vectors.below {k}) with\n" ++
      "\n".intercalate arms ++ "\n"
  | .union n _ cs, _ => genUnion n cs

/-- The program: imports `mod`, draws `count` vectors per function from
`seed` (each function its own stream), prints one JSON line per vector.
`types` are the generated types in dependency order; `derive` the
`deriving` lines. The function names in the output are Lean's. -/
def program (mod : Name) (seed : UInt64) (count : Nat) (types : Array (TypeDecl × Array Invariant))
    (derive : Array String) (fns : Array FnDecl) : String := Id.run do
  -- (`lean --run` prints a program's warnings to standard output: none may be
  -- printed, or the output would not be the vectors)
  let mut out := s!"import {mod}\nimport Leanto\nimport Leanto.Vectors\n\nset_option linter.all false\n\n"
  out := out ++ "namespace Leanto.VectorsRun\nopen Leanto.Vectors\n\n"
  for line in derive do out := out ++ line ++ "\n"
  out := out ++ "\n"
  for (t, invs) in types do out := out ++ genDecl t invs ++ "\n"
  -- the types whose generator returns `Option` (they have invariants)
  let optional : Std.HashSet Name := types.foldl (fun acc (t, invs) =>
    if invs.isEmpty then acc else acc.insert t.name) {}
  for f in fns do
    let fnName := ident f.name
    let shown := f.name.toString (escape := false)
    let mut body := s!"def «run {shown}» (seed : UInt64) (count : Nat) : IO Unit := do\n"
    if f.params.isEmpty then
      -- no draws: the same call each time (the stream is not needed)
      body := body ++ s!"  for i in [0:count] do\n"
      body := body ++ s!"    IO.println (Leanto.Vectors.drawLine \"{shown}\" i)\n    (\u2190 IO.getStdout).flush\n"
      body := body ++ s!"    IO.println (line \"{shown}\" [] (Leanto.encodeJson {fnName}))\n    (\u2190 IO.getStdout).flush\n"
    else
      body := body ++ s!"  let mut st := streamOf seed \"{shown}\"\n"
      body := body ++ "  for i in [0:count] do\n"
      -- say which draw is being computed (and flush): if the program dies or
      -- hangs inside it, `leanto vectors` names this function and index
      body := body ++ s!"    IO.println (Leanto.Vectors.drawLine \"{shown}\" i)\n    (\u2190 IO.getStdout).flush\n"
      let mut args : List String := []
      for ((_, t), i) in f.params.zipIdx do
        let a := s!"a{i}"
        match t with
        | .named n [] =>
          if optional.contains n then
            -- a draw that met no try's invariant refuses the function (here, at this draw)
            body := body ++ s!"    let ({a}o, st{i}) := ({genName n}).run st\n    st := st{i}\n"
            body := body ++ s!"    let some {a} := {a}o | do\n"
            body := body ++ s!"      IO.println (Leanto.Vectors.refused \"{shown}\" \"no draw of `{n.toString (escape := false)}` met its invariant in 100 tries (the invariant is rarely true)\")\n"
            body := body ++ "      return\n"
          else
            body := body ++ s!"    let ({a}, st{i}) := ({genExpr t}).run st\n    st := st{i}\n"
        | _ =>
          body := body ++ s!"    let ({a}, st{i}) := ({genExpr t}).run st\n    st := st{i}\n"
        args := args ++ [a]
      let encArgs := "[" ++ ", ".intercalate (args.map fun a => s!"Leanto.encodeJson {a}") ++ "]"
      body := body ++ s!"    IO.println (line \"{shown}\" {encArgs} \
        (Leanto.encodeJson ({fnName}{String.join (args.map (" " ++ ·))})))\n    (\u2190 IO.getStdout).flush\n"
    out := out ++ body ++ "\n"
  out := out ++ "end Leanto.VectorsRun\n\n"
  out := out ++ "def main : IO Unit := do\n"
  for f in fns do
    out := out ++ s!"  Leanto.VectorsRun.«run {f.name.toString (escape := false)}» {seed} {count}\n"
  return out

end Leanto.Vectors.Plan
