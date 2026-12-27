import Leanto.Frontend.Translate
/-!
# Which functions can overflow the stack

A function that calls itself last is a loop in every language (`nonTailCall` is false). Any other recursion goes as deep as its
argument makes it, and the engine's stack ends somewhere: in Go and Rust that ends the process. What gen writes says of each function
that the host calls whether it gets to one, and which argument to limit.

An argument of a type made of itself is gone through before the function starts, or after it: by what checks it (Go, and TypeScript
where values are inside of a list or of another type: a loop does it where they are fields), by what converts it (a type with a host
twin, a result too), or by what frees it. That last is so in Rust alone, and there only of the types that get no `impl Drop`
(Leanto/Backend/Rust/RustFree.lean), for what a loop builds too: the others are freed in a loop.
-/
open Lean Meta Leanto.Core

namespace Leanto.Frontend.Deep

/-- What of a language matters here: what its files do with a value of a type made of itself by functions that call themselves. -/
structure Stack where
  /-- Whether what checks an argument does, by the types made of themselves in it. -/
  checks : List Name → MetaM Bool := fun _ => pure false
  /-- The types that are freed so, of those that the exported functions' file has. -/
  frees : St → List Name → MetaM (List Name) := fun _ _ => pure []
  /-- A stack overflow ends the process: the host can't catch it. -/
  endsProcess : Bool := false

/-- A call of `f` whose result something is still to be done with. -/
partial def deeper (f : String) (last : Bool) : E → Bool
  | .call g ts => (g == f && !last) || ts.any (deeper f false)
  | .let_ _ a b => deeper f false a || deeper f last b
  | .case _ s arms => deeper f false s || arms.any fun (_, b) => deeper f last b
  | .con _ _ ts | .prim _ ts => ts.any (deeper f false)
  | .host g ts => deeper f false g || ts.any (deeper f false)
  | .field _ _ s => deeper f false s
  | _ => false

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
    let names := ((← group.mapM headOf).map short).eraseDups
    -- (`A.run` and `B.run` have one name here)
    return some s!"{quoted names} {if names.length == 1 then "calls itself" else "call each other"} as deep as {if names.length == 1 then "its arguments make it" else "their arguments make them"}"
  unless deeper fn.name true fn.code do return none
  let args ← lambdaTelescope fn.lean fun ys b => do
    let names ← ys.toList.mapM fun y => return short (← y.fvarId!.getUserName)
    return (← deepIn f b ys fn.name fn.params fn.code).filterMap (names[·]?)
  let what := match f with | .str (.str t "small") "eq" => s!"`{short t}`'s equality" | _ => s!"`{short f}`"
  if args.isEmpty then return some s!"{what} calls itself as deep as its arguments make it"
  return some s!"{what} calls itself as deep as its {quoted args} make{if args.length == 1 then "s" else ""} it"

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

/-- Those of `nestedIn` that have fields of their own type. -/
def recursiveIn (t : Expr) : MetaM (List Name) := do
  let env ← getEnv
  return (← nestedIn t).filter fun t => env.find? t matches some (.inductInfo { isRec := true, .. })

/-- Whether values of the type `c` are inside of its own fields in another way than as the field itself: in a list, or by way of another type. -/
def inOthers (c : Name) : MetaM Bool := do
  let some (.inductInfo iv) := (← getEnv).find? c | return false
  iv.ctors.anyM fun k => do forallTelescope (← getConstInfo k).type fun xs _ => xs.anyM fun x => do
    let t ← inferType x
    return !t.getAppFn.isConstOf c && (← nestedIn t).contains c

/-- What goes through whole values besides the functions: an argument of `r` that is checked, converted or freed, a result that is
converted, and in Rust the values that a loop builds, which are freed. `own`: what is said of `r` already; `reached`: the functions
that it gets to; `nests`: the types whose freeing nests. -/
def around (st : St) (r : Name) (p : String) (on : Stack) (own : Option String) (reached : List Fn) (nests : List Name) : MetaM (List String) := do
  let me := r.eraseMacroScopes.getString!
  let twin := (st.twins.lookup p).isSome
  let (args, out) ← forallTelescope (← getConstInfo r).type fun xs t => do
    let args ← xs.toList.filterMapM fun x => do
      let n := (← x.fvarId!.getUserName).eraseMacroScopes.getString!
      let within ← recursiveIn (← inferType x)
      let what := (if twin && within.any st.twinTypes.contains then ["converts"] else []) ++
        (if ← on.checks within then ["checks"] else if within.any nests.contains then ["frees"] else [])
      if within.isEmpty || what.isEmpty || own.any (fun s => (s.splitOn s!"`{n}`").length > 1) then return none
      return some (within, s!"what {" and ".intercalate what} `{n}` of `{me}` calls itself as deep as `{n}` goes")
    let out ← recursiveIn t
    return (args, if twin && out.any st.twinTypes.contains then [s!"what converts the result of `{me}` calls itself as deep as the result goes"] else [])
  let built ← if nests.isEmpty then pure [] else reached.filterMapM fun fn => do
    unless fn.recursive do return none
    lambdaTelescope fn.lean fun ys b => do
      let ts := (← recursiveIn (← inferType b)) ++ (← ys.toList.flatMapM fun y => do recursiveIn (← inferType y))
      -- (what the host passes is said already)
      let some t := ts.find? fun t => nests.contains t && !args.any (·.1.contains t) | return none
      let some f := b.getAppFn.constName? | return none
      return some s!"what frees a `{t.getString!}` that `{f.eraseMacroScopes.getString!}` has calls itself as deep as the `{t.getString!}` goes"
  return args.map (·.2) ++ out ++ built.eraseDups

/-- For each of `roots` that gets to such a function, the lines that its comment has. -/
def notes (st : St) (roots : List Name) (on : Stack) : MetaM (List (Name × List String)) := do
  let nests ← on.frees st roots
  let groups := callGroups st.fns
  let graph := callGraph st.fns
  let mut deep : Std.HashMap String String := {}
  for fn in st.fns do
    if let some s ← says (groups.getD fn.name [fn]) fn then deep := deep.insert fn.name s
  let ends := if on.endsProcess then "ends the process" else "is an error"
  roots.filterMapM fun r => do
    let some p := st.plain.find? r | return none
    let mut seen : List String := [p]
    let mut next := [p]
    while !next.isEmpty do
      next := (next.flatMap (graph.getD · [])).eraseDups.filter (!seen.contains ·)
      seen := seen ++ next
    let found := (seen.filterMap (deep[·]?) ++ (← around st r p on deep[p]? (st.fns.toList.filter (seen.contains ·.name)) nests)).eraseDups
    if found.isEmpty then return none
    return some (r, found.map (s!"Not a loop: {·}.") ++ [s!"Limit what a user can pass: a stack overflow {ends}."])

/-- Those that say so, of the comments in a file: what gen says when it is done. -/
def said (text : String) : List String := ((text.splitOn "\n").filterMap fun l => match l.splitOn "Not a loop: " with
  | [_, s] => some s
  | _ => none).eraseDups

end Leanto.Frontend.Deep
