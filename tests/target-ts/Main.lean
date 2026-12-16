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
    let some ms ← Leanto.Cli.lowerModule m.toName (seqKinds := true) | return none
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
  | .hof _ _ _ _ b as => callsE b ++ as.flatMap callsE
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
  -- a lambda written in place as the function of `list_map`, `list_foldl` (`Check.chkE`)
  | .prim .list_map [.lambda [(_, tx)] r b, xs] =>
    match b with
    | [.return_ e] =>
      if !Check.tyKindOk tx .any then some "an inline lambda of list_map: element of a list, array or fixed-width type"
      else if !Check.tyKindOk r (Check.tyKind r) then some "an inline lambda of list_map: result of a float or function type"
      else blockerE p e <|> blockerE p xs
    | _ => some "an inline lambda of list_map with a block body"
  | .prim .list_foldl [.lambda [(_, ta), (_, tx)] r b, init, xs] =>
    match b with
    | [.return_ e] =>
      if !Check.tyKindOk tx .any then some "an inline lambda of list_foldl: element of a list, array or fixed-width type"
      else if !(Check.tyKindOk ta (Check.tyKind ta) && Check.tyKindOk r (Check.tyKind ta)) then
        some "an inline lambda of list_foldl: accumulator of a float or function type"
      else blockerE p e <|> blockerE p init <|> blockerE p xs
    | _ => some "an inline lambda of list_foldl with a block body"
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
  | "dump" :: out :: mods =>
    let some ms ← lowerAll mods | return 1
    for (p, t, ds) in Leanto.Backend.TS.generateWith ms true do
      let path : System.FilePath := out / p
      if let some d := path.parent then IO.FS.createDirAll d
      IO.FS.writeFile path t
      IO.FS.writeFile (path.toString ++ ".ast.json") (Json.arr (ds.map (·.2))).compress
    return 0
  | "coverage" :: mods =>
    -- the functions `ts_call_rep` (Correctness/Target/TS/Check.lean) covers: the greatest set
    -- of functions whose tree `Check.chkFn` accepts and whose calls are all to members of the set
    let some ms ← lowerAll mods | return 1
    let rms := Leanto.Backend.TS.renameTyVars ms
    let types : Std.HashMap Name Leanto.IR.TypeDecl := rms.foldl (init := {}) fun acc m =>
      m.types.foldl (init := acc) fun acc t => acc.insert t.name t
    let log := Leanto.Backend.TS.treeLog ms
    let mut cov : Std.HashSet Name := log.foldl (init := {}) fun acc (n, v, _, _) =>
      if v == "tree" then acc.insert n else acc
    let sigs : Std.HashMap Name (List Leanto.Backend.TS.Check.Kind × Leanto.Backend.TS.Check.Kind) :=
      log.foldl (init := {}) fun acc (n, _, f, _) => acc.insert n (Leanto.Backend.TS.Check.sigOf f)
    let mut again := true
    while again do
      again := false
      for (n, _, f, tf?) in log do
        if let some tf := tf? then
          if cov.contains n && !Leanto.Backend.TS.Check.chkFn { types, ok := cov.contains, sig := (sigs[·]?) } tf f then
            cov := cov.erase n
            again := true
    let mut reasons : Std.HashMap String Nat := {}
    let bump (k : String) (m : Std.HashMap String Nat) := m.insert k (m.getD k 0 + 1)
    for (n, v, f, _) in log do
      if cov.contains n then continue
      let why :=
        if v == "tree" then "checked, calls a function without a checked tree"
        else match f.body.findSome? (blockerS primKnown) with
          | some r => s!"rejected: {r}"
          | none => "rejected: another construct"
      reasons := bump why reasons
    IO.println s!"{cov.size} of {log.size} functions covered by ts_call_rep (a checked tree, calling only covered functions)"
    for (r, n) in (reasons.toList.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)).toList.take 40 do
      IO.println s!"  {n}  {r}"
    return 0
  | _ =>
    IO.eprintln "usage: leanto-target-ts coverage <Module>... | dump <out> <Module>..."
    return 2
