import Leanto
import Leanto.Cli
import Leanto.IR.Eval
import Lean.Data.Json

/-!
# The VERINA corpus through the Core IR evaluator (`corpus/README.md`)

`leanto-corpus-eval corpus/manifest.json corpus/vectors`: for each vendored
task (`Corpus.Verina.<id>`, manifest status `ok`), the exported function
named in the manifest is lowered (`lowerAll`, as `dump-ir` does), and each
case of `corpus/vectors/<id>.json` (Lean's own result, encoded by
`Corpus.Enc`) is run through the evaluator:

* the arguments are decoded from JSON by the IR parameter types, with the
  encoding of `Corpus.Enc` (integers as decimal strings, `Option` as `null` or
  the value, a nested option as `{"some": …}`, `Except` as `{"ok"|"error": …}`,
  `Char` as a one-character string, `Float` as `0x` + the 16 hex digits of its
  bits, pairs as two-element arrays, `Unit` as `null`);
* the result is encoded the same way and compared with Lean's JSON.

Outcomes: `agree`; `disagree` (a lowering-bug candidate, reported with a
repro); `failed` (an evaluator fault the IR must not produce); `refused` (a
construct with no faithful meaning, named); `not run` (no lowering, or a type
the decoder does not read: a user structure, a generic function, `Int8`).

All tasks are imported into one environment and lowered once: much faster
than one `dump-ir` per task. If two tasks clash in one environment, the
import fails and the run stops with that error.
-/

open Lean (Json Name)
open Leanto Leanto.IR Leanto.IR.Eval

namespace CorpusEval

/-- The JSON of a value of IR type `ty`, as `Corpus.Enc` writes it. -/
partial def encJ (ty : Ty) (v : Val) : EvalM Json :=
  match ty, v with
  | .nat, .nat n => pure (.str (toString n))
  | .int, .int i => pure (.str (toString i))
  | .uint _, .uint _ n => pure (.str (toString n))
  | .bool, .bool b => pure (.bool b)
  | .string, .str s => pure (.str s)
  | .char, .char c => pure (.str c.toString)
  | .float, .float x => pure (.str s!"0x{Leanto.EncodeJson.floatBitsHex x}")
  | .unit, .unit => pure .null
  | .list t, .list xs => do return .arr (← xs.mapM (encJ t)).toArray
  | .list t, .array xs => do return .arr (← xs.toList.mapM (encJ t)).toArray
  | .array t, .array xs => do return .arr (← xs.toList.mapM (encJ t)).toArray
  | .array t, .list xs => do return .arr (← xs.mapM (encJ t)).toArray
  | .option (.option t), .opt none => pure .null
  | .option (.option t), .opt (some a) => do return Json.mkObj [("some", ← encJ (.option t) a)]
  | .option t, .opt none => pure .null
  | .option t, .opt (some a) => encJ t a
  | .except e a, .exc (.ok x) => do return Json.mkObj [("ok", ← encJ a x)]
  | .except e a, .exc (.error x) => do return Json.mkObj [("error", ← encJ e x)]
  | .prod a b, .prod x y => do return .arr #[← encJ a x, ← encJ b y]
  | .named n _, _ => refuse s!"a result of user type {n}" "no JSON encoder in Corpus.Enc (the harness skips it too)"
  | _, _ => refuse s!"a result of type {repr ty}" "no JSON encoder in Corpus.Enc for this type"

/-- `s` without its first two characters. -/
def dropChars2 (s : String) : String := String.ofList (s.toList.drop 2)

/-- The value of a hexadecimal numeral. -/
def hexOf? (s : String) : Option Nat :=
  if s.isEmpty then none else s.toList.foldlM (fun acc c =>
    if c.isDigit then some (acc * 16 + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (acc * 16 + (c.toNat - 'a'.toNat + 10))
    else if 'A' ≤ c && c ≤ 'F' then some (acc * 16 + (c.toNat - 'A'.toNat + 10))
    else none) 0

/-- The value a JSON argument of IR type `ty` is (the inverse of `encJ`). -/
partial def decJ (ty : Ty) (j : Json) : EvalM Val :=
  let bad (what : String) : EvalM Val := refuse s!"an argument of type {repr ty}" what
  match ty with
  | .nat => match j with
    | .str s => match s.toNat? with | some n => pure (.nat n) | none => bad "not a decimal Nat"
    | _ => bad "not a string"
  | .int => match j with
    | .str s => match s.toInt? with | some i => pure (.int i) | none => bad "not a decimal Int"
    | _ => bad "not a string"
  | .uint b => match j with
    | .str s => match s.toNat? with | some n => pure (.uint b (n % 2 ^ b)) | none => bad "not a decimal UInt"
    | _ => bad "not a string"
  | .bool => match j with | .bool b => pure (.bool b) | _ => bad "not a boolean"
  | .string => match j with | .str s => pure (.str s) | _ => bad "not a string"
  | .char => match j with
    | .str s => match s.toList with | [c] => pure (.char c) | _ => bad "not one character"
    | _ => bad "not a string"
  | .float => match j with
    | .str s => match hexOf? (dropChars2 s) with
      | some bits => if s.startsWith "0x" then pure (.float (Float.ofBits (UInt64.ofNat bits))) else bad "not 0x bits"
      | none => bad "not hex bits"
    | _ => bad "not a string"
  | .unit => match j with | .null => pure .unit | _ => bad "not null"
  | .list t => match j with
    | .arr xs => do return .list (← xs.toList.mapM (decJ t))
    | _ => bad "not an array"
  | .array t => match j with
    | .arr xs => do return .array (← xs.mapM (decJ t))
    | _ => bad "not an array"
  | .option (.option t) => match j with
    | .null => pure (.opt none)
    | .obj o => match o.get? "some" with
      | some v => do return .opt (some (← decJ (.option t) v))
      | none => bad "a nested option not boxed"
    | _ => bad "a nested option"
  | .option t => match j with
    | .null => pure (.opt none)
    | v => do return .opt (some (← decJ t v))
  | .except e a => match j with
    | .obj o => match o.get? "ok", o.get? "error" with
      | some v, _ => do return .exc (.ok (← decJ a v))
      | _, some v => do return .exc (.error (← decJ e v))
      | _, _ => bad "an Except without ok or error"
    | _ => bad "not an object"
  | .prod a b => match j with
    | .arr #[x, y] => do return .prod (← decJ a x) (← decJ b y)
    | _ => bad "not a pair"
  | .named n _ => refuse s!"an argument of user type {n}" "no JSON decoder in Corpus.Enc (the harness skips it too)"
  | _ => bad "no decoder for this type"

/-- The Lean name of a task's function: the declaration's own name (the task
module has no namespace; `dump-ir` names its functions so). -/
def taskFn (_id name : String) : Name := name.toName

/-- One case's outcome. -/
inductive Outcome where
  | agree
  | disagree (args : String) (lean ev : String)
  | failed (msg : String)
  | refused (why : String)

/-- Run one case of a function. -/
def runCase (prog : Program) (f : FnDecl) (args : Json) (lean : Json) : Outcome :=
  let run : EvalM Json := do
    let some js := (match args with | .arr a => some a.toList | _ => none) | refuse "the args" "not an array"
    if js.length != f.params.length then refuse "the arity" s!"{js.length} arguments for {f.params.length}"
    let vs ← (f.params.zip js).mapM fun ((_, t), j) => decJ t j
    let r ← callFn f vs
    encJ f.ret r
  match (run.run prog).run { fuel := 100000000 } with
  | .ok (got, _) =>
    if got.compress == lean.compress then .agree
    else .disagree args.compress lean.compress got.compress
  | .error e => match e.kind with
    | .refused => .refused (e.msg ++ match e.path with | p :: _ => s!" (in {p})" | [] => "")
    | .failed => .failed (e.msg ++ match e.path with | p :: _ => s!" (in {p})" | [] => "")

end CorpusEval

/-- One task, in this process: `leanto-corpus-eval <manifest> <vectors> <id>`.
Prints one `RESULT` line, one `REASON` line per distinct reason, and the
disagreements (`corpus/eval.mjs` aggregates the lines of every task). Each
task has its own process: importing many environments in one process runs out
of memory. -/
unsafe def main (args : List String) : IO UInt32 := do
  let manifestPath := args.headD "../corpus/manifest.json"
  let vectorsDir := args.getD 1 "../corpus/vectors"
  let id := args.getD 2 ""
  let manifest ← match Json.parse (← IO.FS.readFile manifestPath) with
    | .ok j => IO.ofExcept j.getArr?
    | .error e => throw (IO.userError e)
  let some entry := manifest.find? (fun e => (e.getObjValAs? String "id").toOption == some id)
    | IO.eprintln s!"no task {id} in {manifestPath}"; return 2
  let name ← IO.ofExcept (entry.getObjValAs? String "name")
  -- the task's module: the hard set names it (corpus/hard/manifest.json); VERINA's
  -- tasks are Corpus.Verina.<id>, and their file is found by "Verina/<id>.lean"
  let hardModule := (entry.getObjValAs? String "module").toOption
  let modName := hardModule.getD s!"Corpus.Verina.{id}"
  let fileTail : String := match hardModule with
    | some m => (m.map fun c => if c == '.' then '/' else c) ++ ".lean"
    | none => s!"Verina/{id}.lean"
  let (sysroot, sp) ← Leanto.Host.setup none
  Lean.initSearchPath sysroot sp
  let fnName := CorpusEval.taskFn id name
  -- importing clears the flag (as in `Leanto.Cli`): set it before the import
  Lean.enableInitializersExecution
  let env ← Lean.importModules #[{ module := modName.toName }] {} (trustLevel := 0) (loadExts := true)
  let (mods, errs) ← Leanto.Cli.runCore env (Leanto.Lower.lowerAll false)
  let prog := Program.ofModules mods
  -- as `dump-ir` (and the corpus runner): a task with any lowering error is not
  -- lowered, even where `lowerAll` still emitted its exported function (a call
  -- of a refused helper is left dangling)
  let fn? := if errs.isEmpty then mods.findSome? fun m => m.fns.find? (fun f => f.name == fnName && f.exported) else none
  let vecText ← IO.FS.readFile s!"{vectorsDir}/{id}.json"
  let cases ← match Json.parse vecText with
    | .ok j => IO.ofExcept j.getArr?
    | .error e => throw (IO.userError s!"{id}: {e}")
  let mut reasons : Std.HashMap String Nat := {}
  let mut ok := 0
  let mut dis := 0
  let mut fail := 0
  let mut ref := 0
  let mut notRun := 0
  let mut repros : Array String := #[]
  let mut why : Option String := none
  match fn? with
  | none =>
    why := some (((errs.toList.map (·.render)).find? (·.contains fileTail)).getD s!"not lowered: no exported {name}")
    notRun := cases.size
  | some f =>
    for c in cases do
      match CorpusEval.runCase prog f (c.getObjValD "args") (c.getObjValD "result") with
      | .agree => ok := ok + 1
      | .disagree a l e =>
        dis := dis + 1
        repros := repros.push s!"{id} {name} {a} | Lean: {l} | evaluator: {e}"
      | .failed m =>
        fail := fail + 1
        repros := repros.push s!"{id} {name} FAILED {m}"
      | .refused w =>
        ref := ref + 1
        reasons := reasons.insert w (reasons.getD w 0 + 1)
  let status := match why with
    | some w => s!"not lowered: {w.replace "\n" " "}"
    | none => "lowered"
  IO.println s!"RESULT {id}\t{name}\t{ok}\t{dis}\t{fail}\t{ref}\t{notRun}\t{status}"
  for (r, n) in reasons.toList do IO.println s!"REASON {n}\t{r}"
  for r in repros do IO.println s!"DISAGREE {r}"
  return 0
