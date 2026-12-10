import Lean
import Leanto.IR

/-!
# `leanto vectors`: what can be generated, and the Lean program that generates it

`Plan.refusal` says why a function's signature cannot be drawn from (the
first reason found, with the parameter), or nothing. `Plan.program` writes
the Lean program that draws the vectors and prints them (Leanto/Vectors.lean
has the generators; Leanto/Cli.lean runs the program with `lean --run`).

Slice 1 (proposals/vectors.md, "Refusals"): `Nat`, `Int`, `Bool`, `String`,
`UInt8`..`UInt64`, `List`, `Array`, `Option`, enumerations, and structures
of those, without type parameters, refinements, invariants or recursion.
-/

open Lean (Name)

namespace Leanto.Vectors.Plan
open Leanto.IR

/-- The declarations the generator reads, over every module lowered. -/
structure Decls where
  types : Std.HashMap Name TypeDecl
  /-- Types with an invariant a field draw would break (`Module.invariants`). -/
  invariant : Std.HashSet Name

def Decls.ofModules (mods : Array Module) : Decls where
  types := mods.foldl (fun acc m => m.types.foldl (fun acc t => acc.insert t.name t) acc) {}
  invariant := mods.foldl (fun acc m => m.invariants.foldl (fun acc i => acc.insert i.type) acc) {}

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

/-- Why a type cannot be drawn from, or nothing: the first reason found. -/
partial def tyRefusal (d : Decls) : Ty → Option String
  | .nat | .int | .bool | .string => none
  | .uint b => if [8, 16, 32, 64].contains b then none
    else some s!"UInt{b} is not generated yet"
  | .list t | .array t | .option t => tyRefusal d t
  | .named n [] => declRefusal d n
  | .named n _ => some s!"`{n}` has type arguments (generic types are not generated yet)"
  | t => some s!"`{showTy t}` is not generated yet"
where
  declRefusal (d : Decls) (n : Name) : Option String :=
    match d.types[n]? with
    | none => some s!"`{n}` is not in the lowered modules"
    | some (.union ..) => some s!"`{n}` is an inductive with fields (a union): not generated yet"
    | some (.enum _ [] _) => some s!"`{n}` has no constructors"
    | some (.enum ..) => none
    | some (.struct _ ps fs) =>
      if !ps.isEmpty then some s!"`{n}` has type parameters (not generated yet)"
      else if d.invariant.contains n then
        some s!"`{n}` has an invariant (a field check): values are not generated yet"
      else if recursive d n then some s!"`{n}` is recursive: its generator would not terminate"
      else if let some f := fs.find? (·.refine != .plain) then
        some s!"field `{n}.{f.name}` has a refinement (Fin or Vector bound): not generated yet"
      else (fs.findSome? fun f => (tyRefusal d f.ty).map (s!"field `{n}.{f.name}`: " ++ ·))

/-- Why a function's draws cannot be checked against Lean, or nothing. -/
def refusal (d : Decls) (f : FnDecl) : Option String :=
  if !f.typeParams.isEmpty then some "it has type parameters (generic functions are not generated yet)"
  else if !f.requires.isEmpty then
    some s!"its signature has hypotheses or refined parameters ({", ".intercalate f.requires}): \
      a draw would need a precondition check (not generated yet)"
  else if f.curried > 0 then some "it returns a function (not generated yet)"
  else
    let params := f.params.findSome? fun (p, t) =>
      (tyRefusal d t).map (s!"parameter `{p}`: " ++ ·)
    params.orElse fun _ => (tyRefusal d f.ret).map (s!"result: " ++ ·)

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
file changes (proposals/vectors.md, "The draw version"). -/
def dist : Nat := 1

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
  | .list t => s!"(Leanto.Vectors.genList {genExpr t})"
  | .array t => s!"(Leanto.Vectors.genArray {genExpr t})"
  | .option t => s!"(Leanto.Vectors.genOption {genExpr t})"
  | .named n _ => genName n
  -- unreachable: `refusal` rejects every other type first; if it were reached,
  -- this name would not exist in the program and Lean would refuse it
  | t => s!"(Leanto.Vectors.unsupported {showTy t})"

/-- The generator of one type declaration, in Lean. -/
def genDecl : TypeDecl → String
  | .enum n ctors _ =>
    let k := ctors.length
    let arms := (ctors.zipIdx.map fun (c, i) =>
      let rhs := s!"return {ident (Name.str n c)}"
      if i + 1 == k then s!"    | _ => {rhs}" else s!"    | {i} => {rhs}")
    s!"def {genName n} : Leanto.Vectors.Gen {ident n} := do\n  match (← Leanto.Vectors.below {k}) with\n" ++
      "\n".intercalate arms ++ "\n"
  | .struct n _ fs =>
    let args := fs.map fun f => s!"(← {genExpr f.ty})"
    s!"def {genName n} : Leanto.Vectors.Gen {ident n} := do\n  return {ident (Name.str n "mk")}{String.join (args.map (" " ++ ·))}\n"
  | .union .. => ""

/-- The program: imports `mod`, draws `count` vectors per function from
`seed` (each function its own stream), prints one JSON line per vector.
`types` are the generated types in dependency order; `derive` the
`deriving` lines. The function names in the output are Lean's. -/
def program (mod : Name) (seed : UInt64) (count : Nat) (types : Array TypeDecl)
    (derive : Array String) (fns : Array FnDecl) : String := Id.run do
  -- (`lean --run` prints a program's warnings to standard output: none may be
  -- printed, or the output would not be the vectors)
  let mut out := s!"import {mod}\nimport Leanto\nimport Leanto.Vectors\n\nset_option linter.all false\n\n"
  out := out ++ "namespace Leanto.VectorsRun\nopen Leanto.Vectors\n\n"
  for line in derive do out := out ++ line ++ "\n"
  out := out ++ "\n"
  for t in types do out := out ++ genDecl t ++ "\n"
  for f in fns do
    let fnName := ident f.name
    let shown := f.name.toString (escape := false)
    let mut body := s!"def «run {shown}» (seed : UInt64) (count : Nat) : IO Unit := do\n"
    if f.params.isEmpty then
      -- no draws: the same call each time (the stream is not needed)
      body := body ++ s!"  for _ in [0:count] do\n"
      body := body ++ s!"    IO.println (line \"{shown}\" [] (Leanto.encodeJson {fnName}))\n"
    else
      body := body ++ s!"  let mut st := streamOf seed \"{shown}\"\n"
      body := body ++ "  for _ in [0:count] do\n"
      let mut args : List String := []
      for ((_, t), i) in f.params.zipIdx do
        let a := s!"a{i}"
        body := body ++ s!"    let ({a}, st{i}) := ({genExpr t}).run st\n    st := st{i}\n"
        args := args ++ [a]
      let encArgs := "[" ++ ", ".intercalate (args.map fun a => s!"Leanto.encodeJson {a}") ++ "]"
      body := body ++ s!"    IO.println (line \"{shown}\" {encArgs} \
        (Leanto.encodeJson ({fnName}{String.join (args.map (" " ++ ·))})))\n"
    out := out ++ body ++ "\n"
  out := out ++ "end Leanto.VectorsRun\n\n"
  out := out ++ "def main : IO Unit := do\n"
  for f in fns do
    out := out ++ s!"  Leanto.VectorsRun.«run {f.name.toString (escape := false)}» {seed} {count}\n"
  return out

end Leanto.Vectors.Plan
