import Leanto.Cli
import Leanto.Backend.TS
import Correctness.Target.TS.Calls
import Lean.Data.Json

/-!
# The TypeScript syntax tree, checked against the printer and against TypeScript

`leanto-target-ts` (tests/target-ts/run.sh, lane ts; proofs-0.8, link 3):

* `compare <Module>...`: every module is printed twice by the backend, once
  with every function body printed the way it was before the syntax tree and
  once with the bodies the translator takes printed from their trees
  (`Leanto/Backend/TSLower.lean`). The two texts must be equal byte for byte;
  the counts say how many functions go through the tree.
* `dump <out> <Module>...`: writes the tree-printed `.ts` files under `<out>`,
  with, beside each, `<file>.ast.json`: the trees of its functions, which
  `check.mjs` compares with what TypeScript's own parser reads from the text.
-/

open Lean (Json Name)

namespace TargetTS

/-- The modules of the closure of `mods` (as `leanto gen` lowers them). -/
unsafe def lowerAll (mods : List String) : IO (Option (Array Leanto.IR.Module)) := do
  Lean.enableInitializersExecution
  let mut out : Array Leanto.IR.Module := #[]
  for m in mods do
    let some ms ← Leanto.Cli.lowerModule m.toName | return none
    out := ms.foldl (init := out) fun acc x =>
      if acc.any (·.name == x.name) then acc else acc.push x
  return some out

/-- The first byte where two texts differ, with a little context. -/
def firstDiff (a b : String) : String :=
  let la := a.splitOn "\n"
  let lb := b.splitOn "\n"
  let rec go (i : Nat) : List String → List String → String
    | x :: xs, y :: ys => if x == y then go (i + 1) xs ys else s!"line {i + 1}:\n  old: {x}\n  new: {y}"
    | [], [] => "equal"
    | x :: _, [] => s!"line {i + 1}: old has more: {x}"
    | [], y :: _ => s!"line {i + 1}: new has more: {y}"
  go 0 la lb

open Leanto.IR Leanto.Backend.TS.Ast in
mutual
/-- The user functions a tree calls. -/
partial def callsE : TExpr → List Name
  | .call f as => f :: as.flatMap callsE
  | .rt _ as => as.flatMap callsE
  | .paren e | .un _ e | .member e _ | .prop e _ | .cast e _ | .asConst e | .kv1 _ e
  | .inn _ e | .tagOf e | .bigintOf e => callsE e
  | .opq _ as _ => as.flatMap callsE
  | .gcall _ as => as.flatMap callsE
  | .spread e | .nonnull e => callsE e
  | .bin _ a b | .index a b => callsE a ++ callsE b
  | .method e _ as => callsE e ++ as.flatMap callsE
  | .arr xs => xs.flatMap callsE
  | .obj _ ps => ps.flatMap (callsE ·.2)
  | _ => []
partial def callsEl : TElse → List Name
  | .none => []
  | .blk b => b.flatMap callsS
  | .elif c t e => callsE c ++ t.flatMap callsS ++ callsEl e
partial def callsS : TStmt → List Name
  | .const _ _ _ e | .letI _ _ e | .assign _ e | .ret e => callsE e
  | .assignMany _ es => es.flatMap callsE
  | .loop b => b.flatMap callsS
  | .ifS c t e => callsE c ++ t.flatMap callsS ++ callsEl e
  | .switch d cs df => callsE d ++ cs.flatMap (·.2.flatMap callsS) ++
      (match df with | .none => [] | .blk b => b.flatMap callsS | .bad _ x => callsE x)
  | _ => []
end

open Leanto.IR Leanto.Backend.TS in
mutual
/-- The first reason a body is outside the subset that is visible without running the translator. -/
partial def blockerE (p : Leanto.IR.Prim → Bool) : Expr → Option String
  | .lambda .. => some "a local function value (lambda)"
  | .apply .. => some "a local function value (apply)"
  | .prim op as => if p op then as.findSome? (blockerE p) else some s!"primitive {repr op}"
  | .call _ as => as.findSome? (blockerE p)
  | .field e _ => blockerE p e
  | .construct _ _ as => as.findSome? (blockerE p ·.2)
  | _ => none
partial def blockerS (p : Leanto.IR.Prim → Bool) : Stmt → Option String
  | .let_ _ _ e | .var_ _ _ e | .return_ e => blockerE p e
  | .assign ts => ts.findSome? (blockerE p ·.2)
  | .match_ e _ arms d =>
    blockerE p e <|> arms.findSome? (fun | .mk _ _ b => b.findSome? (blockerS p)) <|>
      (d.bind (·.findSome? (blockerS p)))
  | .if_ c t e => blockerE p c <|> t.findSome? (blockerS p) <|> e.findSome? (blockerS p)
  | .loop b => b.findSome? (blockerS p)
  | _ => none
end

open Leanto.IR in
mutual
/-- Constructs of an expression the proof (`Correctness/Target/TS/Stmt.lean`, `pureB`) does not cover;
`ok f`: the callee `f` is itself covered. -/
partial def featE (ok : Name → Bool) : Expr → List String
  | .var _ | .lit (.nat _) | .lit (.str _) | .lit (.bool _) => []
  | .prim op as =>
    (if (as.length == 2 && ((Correctness.Target.TS.binOf op).isSome || (Correctness.Target.TS.rtOf op).isSome ||
          Correctness.Target.TS.isAndOr op || Correctness.Target.TS.isProdMk op)) ||
        (as.length == 1 && Correctness.Target.TS.isPrim1 op) ||
        (as.length == 0 && (op == .list_nil || op == .array_empty)) then [] else [s!"prim {repr op}"]) ++
      as.flatMap (featE ok)
  | .call f as => (if ok f then [] else ["call of a function not covered"]) ++ as.flatMap (featE ok)
  | .field e _ => featE ok e
  | .construct _ _ as => as.flatMap (featE ok ·.2)
  | .lambda .. => ["lambda"]
  | .apply .. => ["apply"]
  | _ => ["other literal"]
partial def featS (ok : Name → Bool) : Stmt → List String
  | .let_ _ _ e | .return_ e => featE ok e
  | .var_ _ _ e => featE ok e
  | .declare .. => []
  | .assign ts => ts.flatMap (featE ok ·.2)
  | .match_ e _ arms d =>
    (match e, d with
     | .var _, none => []
     | _, _ => ["match with a default or on a non-variable (the scrutinee's type is not checked)"]) ++
      featE ok e ++ arms.flatMap (fun | .mk _ _ b => b.flatMap (featS ok)) ++
      (d.map (·.flatMap (featS ok))).getD []
  | .if_ c t e => featE ok c ++ t.flatMap (featS ok) ++ e.flatMap (featS ok)
  | .loop b => b.flatMap (featS ok)
  | .continue_ => []
  | .unreachable_ => ["unreachable"]
end

open Leanto.IR in
mutual
/-- The primitives of `opqOps` an expression uses. -/
partial def opsE : Expr → List Prim
  | .prim op as => (if (Correctness.Target.TS.opqOps.any (· == op)) then [op] else []) ++ as.flatMap opsE
  | .call _ as => as.flatMap opsE
  | .apply f as => opsE f ++ as.flatMap opsE
  | .field e _ => opsE e
  | .construct _ _ as => as.flatMap (opsE ·.2)
  | _ => []
partial def opsS : Stmt → List Prim
  | .let_ _ _ e | .var_ _ _ e | .return_ e => opsE e
  | .assign ts => ts.flatMap (opsE ·.2)
  | .match_ e _ arms d =>
    opsE e ++ arms.flatMap (fun | .mk _ _ b => b.flatMap opsS) ++ (d.map (·.flatMap opsS)).getD []
  | .if_ c t e => opsE c ++ t.flatMap opsS ++ e.flatMap opsS
  | .loop b => b.flatMap opsS
  | _ => []
end

/-- The primitives the translator knows (at some arity). -/
def primKnown (op : Leanto.IR.Prim) : Bool :=
  (List.range 4).any fun n =>
    (Leanto.Backend.TS.Lower.primTpl op (List.replicate n (.id "x", 20))).isSome

end TargetTS

open TargetTS in
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "compare" :: mods =>
    let some ms ← lowerAll mods | return 1
    let old := Leanto.Backend.TS.generateWith ms false false
    let new := Leanto.Backend.TS.generateWith ms true true
    let mut bad := 0
    let mut fns := 0
    for ((p, t, _), (_, t', ds)) in old.zip new do
      fns := fns + ds.size
      if t != t' then
        bad := bad + 1
        IO.eprintln s!"{p}: the tree-printed text differs\n{firstDiff t t'}"
    let total := ms.foldl (fun n m => n + m.fns.length) 0
    IO.println s!"{old.size} files, {fns} of {total} functions printed from a tree, {bad} files differ"
    return if bad == 0 then 0 else 1
  | "dump" :: out :: mods =>
    let some ms ← lowerAll mods | return 1
    for (p, t, ds) in Leanto.Backend.TS.generateWith ms true true do
      let path : System.FilePath := out / p
      if let some d := path.parent then IO.FS.createDirAll d
      IO.FS.writeFile path t
      IO.FS.writeFile (path.toString ++ ".ast.json") (Json.arr (ds.map (·.2))).compress
    return 0
  | "coverage" :: mods =>
    let some ms ← lowerAll mods | return 1
    let types : Std.HashMap Name Leanto.IR.TypeDecl := ms.foldl (init := {}) fun acc m =>
      m.types.foldl (init := acc) fun acc t => acc.insert t.name t
    let all := ms.foldl (fun acc m => acc ++ m.fns.toArray) #[]
    let trees : Std.HashMap Name Leanto.Backend.TS.Ast.TFn := all.foldl (init := {}) fun acc f =>
      match Leanto.Backend.TS.Lower.lowerFn types f with
      | some tf => acc.insert f.name tf
      | none => acc
    -- the greatest set of translated functions all of whose callees are in it
    let calls : Std.HashMap Name (List Name) := trees.fold (init := {}) fun acc n tf =>
      acc.insert n (tf.body.flatMap callsS)
    let mut closed : Std.HashSet Name := trees.fold (init := {}) fun acc n _ => acc.insert n
    let mut changed := true
    while changed do
      changed := false
      for (n, cs) in calls.toList do
        if closed.contains n && !(cs.all closed.contains) then
          closed := closed.erase n
          changed := true
    let mut reasons : Std.HashMap String Nat := {}
    let bump (k : String) (m : Std.HashMap String Nat) := m.insert k (m.getD k 0 + 1)
    for f in all do
      if closed.contains f.name then reasons := bump "covered: translated, and every function it calls is" reasons
      else if trees.contains f.name then
        let missing := (calls.getD f.name []).filter (!closed.contains ·)
        let why := if missing.all (fun g => !trees.contains g) then "translated, calls a function outside the subset (or a runtime-less callee)" else "translated, calls a function that is itself not closed"
        reasons := bump why reasons
      else
        let sig := !(f.params.all fun (_, t) => Leanto.Backend.TS.Lower.Ty.safe t) || !Leanto.Backend.TS.Lower.Ty.safe f.ret
        let why :=
          if sig then "not translated: a uintN/sintN/Float/function/string-buffer type in the signature"
          else match f.body.findSome? (blockerS primKnown) with
            | some r => s!"not translated: {r}"
            | none => "not translated: another construct (an option, a match shape, a name clash, an update)"
        reasons := bump why reasons
    -- the greatest set of translated functions whose bodies the checker `goodB`
    -- (Correctness/Target/TS/Stmt.lean) takes, calling only members of the set
    -- the markers `opName op` of the primitives written as `opq` nodes: tier 1 names those
    -- whose host model is proved (`Correctness.Target.TS.provenOps`), tier 2 all of them
    let marker (ops : List Leanto.IR.Prim) (f : Name) : Bool := ops.any fun op => Correctness.Target.TS.opName op == f
    let fixpoint (ops : List Leanto.IR.Prim) : Std.HashSet Name := Id.run do
      let mut cov : Std.HashSet Name := trees.fold (init := {}) fun acc n _ => acc.insert n
      let mut again := true
      while again do
        again := false
        for f in all do
          if cov.contains f.name && !(Correctness.Target.TS.goodB types (fun g => cov.contains g || marker ops g) f.body) then
            cov := cov.erase f.name
            again := true
      return cov
    let cov := fixpoint Correctness.Target.TS.provenOps
    let cov2 := fixpoint Correctness.Target.TS.opqOps
    let proved := all.filter fun f => cov.contains f.name
    let proved2 := all.filter fun f => cov2.contains f.name && !cov.contains f.name
    -- which primitives the tier-2 functions assume
    let mut assumed : Std.HashMap String Nat := {}
    for f in proved2 do
      let ps := (f.body.flatMap opsS).eraseDups
      for q in ps do
        if !Correctness.Target.TS.provenOps.any (· == q) then
          assumed := assumed.insert q.name (assumed.getD q.name 0 + 1)
    let mut feats : Std.HashMap String Nat := {}
    let mut only : Std.HashMap String Nat := {}
    for f in all do
      if closed.contains f.name && !(cov.contains f.name) then
        let fs := (f.body.flatMap (featS (cov.contains ·))).eraseDups
        for t in fs do feats := feats.insert t (feats.getD t 0 + 1)
        if fs.length == 1 then only := only.insert fs.head! (only.getD fs.head! 0 + 1)
    IO.println "closed, not yet proved: constructs used (functions) / functions needing only it"
    for (t, n) in (feats.toList.toArray.qsort fun a b => a.2 > b.2).toList.take 25 do
      IO.println s!"  {n}  {only.getD t 0}  {t}"
    IO.println s!"{all.size} functions in {ms.size} modules: {proved.size} proved by sim_call outright (Correctness/Target/TS/Calls.lean), {proved2.size} more proved assuming the host model of the primitives they use (HostGood: below), {closed.size} translated with every callee translated"
    IO.println "primitives assumed (functions using each; HostGood is a hypothesis for them):"
    for (q, n) in (assumed.toList.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)).toList do
      IO.println s!"  {n}  {q}"
    for (r, n) in (reasons.toList.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)).toList.take 40 do
      IO.println s!"  {n}  {r}"
    return 0
  | "blockers" :: mods =>
    -- one line per function: every reason it is not translated (signature types, primitives
    -- the translator lacks, lambdas), for choosing what to add next
    let some ms ← lowerAll mods | return 1
    let types : Std.HashMap Name Leanto.IR.TypeDecl := ms.foldl (init := {}) fun acc m =>
      m.types.foldl (init := acc) fun acc t => acc.insert t.name t
    let rec allE (p : Leanto.IR.Prim → Bool) : Leanto.IR.Expr → List String
      | .lambda .. => ["lambda"]
      | .apply f as => "apply" :: (allE p f ++ as.flatMap (allE p))
      | .prim op as => (if p op then [] else [s!"{repr op}"]) ++ as.flatMap (allE p)
      | .call f as => s!"call {f}" :: as.flatMap (allE p)
      | .field e _ => allE p e
      | .construct _ _ as => as.flatMap (fun a => allE p a.2)
      | _ => []
    let rec allS (p : Leanto.IR.Prim → Bool) : Leanto.IR.Stmt → List String
      | .let_ _ _ e | .var_ _ _ e | .return_ e => allE p e
      | .assign ts => ts.flatMap (fun t => allE p t.2)
      | .match_ e _ arms d =>
        allE p e ++ arms.flatMap (fun | .mk _ _ b => b.flatMap (allS p)) ++ (d.map (·.flatMap (allS p))).getD []
      | .if_ c t e => allE p c ++ t.flatMap (allS p) ++ e.flatMap (allS p)
      | .loop b => b.flatMap (allS p)
      | _ => []
    for m in ms do
      for f in m.fns do
        match Leanto.Backend.TS.Lower.lowerFn types f with
        | some _ => IO.println s!"{f.name}\tOK\t"
        | none =>
          let sig := (f.params.map (·.2) ++ [f.ret]).filter (!Leanto.Backend.TS.Lower.Ty.safe ·)
          let sigs := sig.map fun t => s!"ty:{repr t}"
          let bs := (f.body.flatMap (allS primKnown)).eraseDups
          IO.println s!"{f.name}\tNO\t{String.intercalate " " ((sigs ++ bs).map (·.replace " " "_"))}"
    return 0
  | _ =>
    IO.eprintln "usage: leanto-target-ts compare|coverage <Module>... | dump <out> <Module>..."
    return 2
