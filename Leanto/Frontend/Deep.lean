import Leanto.Frontend.Translate
/-!
# Which functions can overflow the stack

A function that calls itself last is a loop in every language (`nonTailCall` is false). Any other recursion goes as deep as its
argument makes it, and the engine's stack ends somewhere: in Go and Rust that ends the process. What gen writes says of each function
that the host calls whether it gets to one, and which argument to limit.

An argument of a type made of itself is gone through before the function starts, or after it: by what checks it (TypeScript, Go), by
what converts it (a type with a host twin), or by what frees it (Rust).
-/
open Lean Meta Leanto.Core

namespace Leanto.Frontend.Deep

/-- The arguments that `f` is given by its calls of itself, in order. -/
partial def ownCalls (f : String) : E → List (List E)
  | .call g ts => (if g == f then [ts] else []) ++ ts.flatMap (ownCalls f)
  | .let_ _ a b => ownCalls f a ++ ownCalls f b
  | .con _ _ ts | .prim _ ts => ts.flatMap (ownCalls f)
  | .host g ts => ownCalls f g ++ ts.flatMap (ownCalls f)
  | .case _ s arms => ownCalls f s ++ arms.flatMap fun (_, b) => ownCalls f b
  | .field _ _ s => ownCalls f s
  | _ => []

/-- A map and a set are balanced trees, and a merge sort halves its list: these go no deeper than the logarithm of the size. -/
def shallow (f : Name) : Bool := f == ``List.mergeSort || [`Leanto.Map, `Leanto.Set, `Leanto.Key].any (·.isPrefixOf f)

def quoted (xs : List String) : String :=
  let xs := xs.map fun x => s!"`{x}`"
  if xs.length ≤ 1 then ", ".intercalate xs else s!"{", ".intercalate xs.dropLast} and {xs.getLast!}"

/-- Of a function that is recursive and no loop: what to say of it. `group`: those that it and others call each other with. -/
def says (group : List Fn) (fn : Fn) : MetaM (Option String) := do
  let headOf (fn : Fn) : MetaM Name := lambdaTelescope fn.lean fun _ b => return b.getAppFn.constName?.getD .anonymous
  let f ← headOf fn
  if shallow f then return none
  let short (n : Name) : String := n.eraseMacroScopes.getString!
  if group.length > 1 then
    return some s!"{quoted ((← group.mapM headOf).map short).eraseDups} call each other as deep as their arguments make them"
  unless nonTailCall fn.name fn.code true do return none
  let args ← lambdaTelescope fn.lean fun ys b => do
    let names ← ys.toList.mapM fun y => return short (← y.fvarId!.getUserName)
    -- the argument that Lean's own recursion is on, or else those that change
    let on := (Elab.Structural.eqnInfoExt.find? (← getEnv) f).bind fun i => b.getAppArgs[i.recArgPos]?.bind (ys.idxOf? ·)
    match on with
    | some i => return [names[i]!]
    | none =>
      let calls := ownCalls fn.name fn.code
      return (names.zip fn.params).zipIdx.filterMap fun ((n, p), i) => if calls.any (fun ts => !(ts[i]? matches some (.var _)) || ts[i]?.any fun t => match t with | .var x => x != p | _ => true) then some n else none
  let what := match f with | .str (.str t "small") "eq" => s!"`{short t}`'s equality" | _ => s!"`{short f}`"
  return some s!"{what} calls itself as deep as {quoted args} make{if args.length == 1 then "s" else ""} it"

/-- The types made of themselves, not the library's, that a value of type `t` can have inside of it. -/
partial def nestedIn (t : Expr) (seen : List Name := []) : MetaM (List Name) := do
  let env ← getEnv
  let mut seen := seen
  for c in t.getUsedConstants do
    let some (.inductInfo iv) := env.find? c | continue
    if seen.contains c || [`Init, `Std, `Lean].contains (((env.getModuleIdxFor? c).bind fun i => env.header.moduleNames[i.toNat]?).getD .anonymous).getRoot
      || shallow c then continue
    seen := c :: seen
    for k in iv.ctors do seen ← nestedIn (← getConstInfo k).type seen
  return seen

/-- What goes through a whole argument of `r`, besides what `r` does with it: `own` says that already. -/
def around (st : St) (r : Name) (p lang : String) (own : Option String) : MetaM (List String) := do
  let env ← getEnv
  forallTelescope (← getConstInfo r).type fun xs _ => xs.toList.filterMapM fun x => do
    let n := (← x.fvarId!.getUserName).eraseMacroScopes.getString!
    let within := (← nestedIn (← inferType x)).filter fun t => env.find? t matches some (.inductInfo { isRec := true, .. })
    let converts := (st.twins.lookup p).isSome && within.any st.twinTypes.contains
    let what := (if converts then ["converts"] else []) ++ (if lang == "ts" || lang == "go" then ["checks"] else if lang == "rs" then ["frees"] else [])
    if within.isEmpty || what.isEmpty || own.any (fun s => (s.splitOn s!"`{n}`").length > 1) then return none
    return some s!"what {" and ".intercalate what} `{n}` calls itself as deep as `{n}` goes"

/-- For each of `roots` that gets to such a function, the lines that its comment has. -/
def notes (st : St) (roots : List Name) (lang : String) : MetaM (List (Name × List String)) := do
  let groups := callGroups st.fns
  let graph := callGraph st.fns
  let mut deep : Std.HashMap String String := {}
  for fn in st.fns do
    if let some s ← says (groups.getD fn.name [fn]) fn then deep := deep.insert fn.name s
  let ends := if lang == "go" || lang == "rs" then "ends the process" else "is an error"
  roots.filterMapM fun r => do
    let some p := st.plain.find? r | return none
    let mut seen : List String := [p]
    let mut next := [p]
    while !next.isEmpty do
      next := (next.flatMap (graph.getD · [])).eraseDups.filter (!seen.contains ·)
      seen := seen ++ next
    let found := (seen.filterMap (deep[·]?) ++ (← around st r p lang deep[p]?)).eraseDups
    if found.isEmpty then return none
    return some (r, found.map (s!"Not a loop: {·}.") ++ [s!"Limit what a user can pass: a stack overflow {ends}."])

/-- Those that say so, of the comments in a file: what gen says when it is done. -/
def said (text : String) : List String := ((text.splitOn "\n").filterMap fun l => match l.splitOn "Not a loop: " with
  | [_, s] => some s
  | _ => none).eraseDups

end Leanto.Frontend.Deep
