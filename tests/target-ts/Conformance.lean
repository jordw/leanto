import Leanto.Cli
import Leanto.Backend.TS
import Leanto.IR.Eval
import Correctness.Target.TS.Sem
import Lean.Data.Json

/-!
# The TypeScript semantics against Lean's evaluator and against node

`leanto-target-ts-conform <out.json> <Module>...` (tests/target-ts/run.sh,
lane ts; proofs-0.8, link 3). For every function of the modules that the
tree translator takes and whose parameter types are scalars, strings, lists,
arrays, options and pairs of them, it draws a few argument tuples (a fixed list of
edge values per type, the same every run), and evaluates each call twice:

* by the IR evaluator (`Leanto/IR/Eval.lean`, whose agreement with Lean's own
  results is lane ir), and
* by the evaluator of the TypeScript tree (`Correctness/Target/TS/Sem.lean`).

The two results must be the same host value; the arguments and the tree
evaluator's result are written to `<out.json>`, and `conform.mjs` calls the
printed function (the `.ts` that `dump` wrote) with the same arguments in
node and compares what it returns with the tree evaluator's result. Nothing
here types an expected value: Lean's evaluator makes every one.
-/

open Lean (Json Name)
open Leanto.IR Leanto.IR.Eval
open Correctness.Target.TS

namespace Conform

partial def rec_ : Val → Option TVal
  | .nat n => some (.big n)
  | .int i => some (.big i)
  | .uint _ n => some (.big n)
  | .sint _ i => some (.big i)
  | .bool b => some (.bool b)
  | .str s => some (.str s)
  | .char c => some (.str (String.singleton c))
  | .unit => some .undef
  | .list xs => (xs.mapM rec_).map chainOf
  | .array xs => (xs.toList.mapM rec_).map .arr
  | .prod a b => do pure (.arr [← rec_ a, ← rec_ b])
  | .exc (.ok a) => do pure (.obj none [("ok", ← rec_ a)])
  | .exc (.error a) => do pure (.obj none [("error", ← rec_ a)])
  | .opt none => some (.obj (some "none") [])
  | .opt (some a) => do pure (.obj (some "some") [("val", ← rec_ a)])
  | _ => none

partial def tj : TVal → Json
  | .big i => Json.mkObj [("big", toString i)]
  | .num n => Json.mkObj [("num", toString n)]
  | .bool b => Json.mkObj [("bool", b)]
  | .str s => Json.mkObj [("str", s)]
  | .undef => Json.mkObj [("undef", true)]
  | .null => Json.mkObj [("null", true)]
  | .arr xs => Json.mkObj [("arr", Json.arr (xs.map tj).toArray)]
  | .obj tag fs => Json.mkObj [("obj", Json.arr (fs.map fun (k, v) => Json.arr #[k, tj v]).toArray),
      ("tag", match tag with | some t => Json.str t | none => Json.null)]

/-- The values drawn at a type (`none`: a type this test does not draw). -/
def draws : Ty → Option (List Val)
  | .nat => some [.nat 0, .nat 1, .nat 2, .nat 7, .nat 10]
  | .int => some [.int (-5), .int (-1), .int 0, .int 3, .int 12]
  -- fixed widths: values in range, the ends included (what a caller can pass)
  | .uint b => if b == 8 || b == 16 || b == 32 || b == 64 then
      some [.uint b 0, .uint b 1, .uint b 7, .uint b (2 ^ b - 1)] else none
  | .sint b => if b == 8 || b == 16 || b == 32 || b == 64 then
      some [.sint b (-(2 ^ (b - 1))), .sint b (-1), .sint b 0, .sint b 3, .sint b (2 ^ (b - 1) - 1)] else none
  | .bool => some [.bool false, .bool true]
  | .string => some [.str "", .str "a", .str "hello", .str "a,b"]
  | .char => some [.char 'a', .char 'Z']
  | .unit => some [.unit]
  | .list t => (draws t).map fun xs => [.list [], .list (xs.take 1), .list (xs.take 3)]
  | .array t => (draws t).map fun xs =>
      [.array #[], .array (xs.take 1).toArray, .array (xs.take 3).toArray]
  | .option t => (draws t).map fun xs => .opt none :: (xs.take 2).map (.opt ∘ some)
  | .prod a b => do
    let xs ← draws a
    let ys ← draws b
    pure (xs.zip ys |>.map fun (x, y) => .prod x y)
  | _ => none

end Conform

open Conform in
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | out :: mods =>
    Lean.enableInitializersExecution
    let mut ms : Array Module := #[]
    for m in mods do
      let some xs ← Leanto.Cli.lowerModule m.toName (seqKinds := true) | return 1
      ms := xs.foldl (init := ms) fun acc x => if acc.any (·.name == x.name) then acc else acc.push x
    let prog := Program.ofModules ms
    -- the trees the checker accepts (verdict `tree`): the others are printed but not in
    -- the checked path, and are not compared here (their IR may not even run in Lean
    -- within bounds: `Nat.pow` of a drawn exponent)
    let fns : Std.HashMap Name Leanto.Backend.TS.Ast.TFn :=
      (Leanto.Backend.TS.treeLog ms).foldl (init := {}) fun acc (n, v, _, t) =>
        match t with | some tf => if v == "tree" then acc.insert n tf else acc | none => acc
    -- the tree evaluator runs every tree the translator made (a compared function may call
    -- one the checker does not accept); only the accepted ones are compared
    let all : Std.HashMap Name Leanto.Backend.TS.Ast.TFn :=
      (Leanto.Backend.TS.treeLog ms).foldl (init := {}) fun acc (n, _, _, t) =>
        match t with | some tf => acc.insert n tf | none => acc
    let tp : TProg := { fns := all }
    -- the functions `ts_call_rep` covers (as `leanto-target-ts coverage` counts them): the
    -- greatest set of accepted trees whose calls are all to members of the set. On these
    -- the theorem says the tree returns whenever the IR does, so a fault is a failure.
    let types : Std.HashMap Name TypeDecl := (Leanto.Backend.TS.renameTyVars ms).foldl
      (init := {}) fun acc m => m.types.foldl (init := acc) fun acc t => acc.insert t.name t
    let log := Leanto.Backend.TS.treeLog ms
    let sigs : Std.HashMap Name (List Leanto.Backend.TS.Check.Kind × Leanto.Backend.TS.Check.Kind) :=
      log.foldl (init := {}) fun acc (n, _, f, _) => acc.insert n (Leanto.Backend.TS.Check.sigOf f)
    let mut cov : Std.HashSet Name := fns.fold (init := {}) fun acc n _ => acc.insert n
    let mut again := true
    while again do
      again := false
      for (n, _, f, tf?) in log do
        if let some tf := tf? then
          if cov.contains n && !Leanto.Backend.TS.Check.chkFn { types, ok := cov.contains, sig := (sigs[·]?) } tf f then
            cov := cov.erase n
            again := true
    let mut cases : Array Json := #[]
    let mut called := 0
    let mut agree := 0
    let mut bad : Array String := #[]
    let mut tsFault := 0
    let mut unrep := 0
    let mut faulted : Std.HashSet String := {}
    let mut skipped := 0
    let mut seen : Std.HashSet String := {}
    let mut unchecked : Std.HashSet String := {}
    -- calls on which the IR runs out of fuel: its result is unknown, and the tree evaluator,
    -- whose budget bounds the depth and not the work, would run the whole computation
    let mut irFuel := 0
    for (path, _, dumps) in Leanto.Backend.TS.generateWith ms true do
      for (name, j) in dumps do
        let some irName := (j.getObjValAs? String "ir").toOption | continue
        let exported := (j.getObjValAs? Bool "exported").toOption.getD false
        let some d := prog.fns[irName.toName]? | continue
        let key := path ++ "/" ++ name
        unless fns.contains d.name do
          unchecked := unchecked.insert key
          continue
        if seen.contains key then continue
        seen := seen.insert key
        let some ds := (d.params.mapM fun (_, t) => draws t) | skipped := skipped + 1; continue
        if !d.typeParams.isEmpty then skipped := skipped + 1; continue
        for i in [0:6] do
          let vs := ds.mapIdx fun j xs => xs[(i + j) % xs.length]!
          let some targs := vs.mapM rec_ | continue
          let irR := evalCall prog d.name vs 10000000
          if let .error e := irR then
            if e.msg.startsWith "fuel exhausted" then irFuel := irFuel + 1; continue
          called := called + 1
          -- `none`: the IR faults; `some none`: a result this test does not represent
          let ir : Option (Option TVal) := match irR with
            | .ok v => some (rec_ v)
            | .error _ => none
          let ts := tsCall tp 5000 d.name targs
          match ir, ts with
          | some (some a), some b =>
            if tj a == tj b then agree := agree + 1
            else bad := bad.push s!"{d.name}: IR {(tj a).compress}, TS tree {(tj b).compress} at {(Json.arr (targs.map tj).toArray).compress}"
          | some none, some _ => unrep := unrep + 1
          | none, none => agree := agree + 1
          | _, none =>
            if cov.contains d.name then
              bad := bad.push s!"{d.name}: covered by ts_call_rep, the IR returns and the tree faults at {(Json.arr (targs.map tj).toArray).compress}"
            else
              tsFault := tsFault + 1
              faulted := faulted.insert d.name.toString
          | none, some _ => bad := bad.push s!"{d.name}: the IR faults, the tree does not"
          cases := cases.push (Json.mkObj [("file", path), ("name", name), ("ir", irName),
            ("exported", exported), ("args", Json.arr (targs.map tj).toArray),
            ("ts", match ts with | some v => tj v | none => Json.null)])
    IO.FS.writeFile out (Json.arr cases).compress
    IO.println s!"{called} calls of {seen.size} functions ({skipped} skipped: argument types not drawn; {unchecked.size} more not compared: the checker does not accept their tree; {irFuel} calls not made: the IR runs out of fuel): {agree} agree between the IR evaluator and the tree evaluator, {unrep} results not represented, {tsFault} calls in {faulted.size} functions outside ts_call_rep's set (a checked tree calling an unchecked function) where the tree evaluator faults and the IR does not, {bad.size} differ"
    for f in faulted.toList do IO.println s!"  tree evaluator faults (not covered): {f}"
    for b in bad.toList.take 20 do IO.println s!"DIFFER {b}"
    return if bad.isEmpty then 0 else 1
  | _ =>
    IO.eprintln "usage: leanto-target-ts-conform <out.json> <Module>..."
    return 2
