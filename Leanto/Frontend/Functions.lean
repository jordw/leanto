import Leanto.Frontend.Loops
import Leanto.Frontend.Copies
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! The steps that `fnFor` (Generate.lean) goes through around the call of `gen`: what is refused, what a copy is called, and the body that is translated. -/
namespace Leanto.Frontend
open Leanto.Core
open Lean Meta Elab Command

/-- Across models, only public operations: a caller in one model reaching a non-public declaration of another is refused, by name and place.
Within a model, and into shared helpers, anything goes. -/
def checkPublic (f : Name) : M Unit := do
  let caller := (← get).stack.head?.map (·.f)
  match caller, Leanto.declModel (← getEnv) f with
  | some c, some cm =>
    match Leanto.declModel (← getEnv) c with
    | some km =>
      if km != cm && !Leanto.isPublic (← getEnv) f && !(← modelMachinery (← getEnv) f) then
        throwError "{c} calls {f}, which is not part of {cm}'s public API ({Leanto.modelWhy c cm})"
    | none => pure ()
  | _, _ => pure ()

/-- Recursion that changes a function argument would specialise `f` afresh at every call (`shift (fun x => f x + 1) n`, then again on that
lambda, …): no finite set of copies, so refuse here instead of translating forever. A different copy nested inside this one is fine when
it does not lead back (`applyTwice (fun y => applyTwice inc y) x`), copies calling each other are fine, and a helper may be specialised
afresh inside another function's body at several depths (`mapAllGo` in a parser). What grows without bound is a function argument built
out of the ancestor copy's own world: it contains that copy's function argument, or one of its capture/dynamic parameters (which the
next copy would capture afresh, renamed). One that is smaller than each before it can't go on without end: a loop in a loop is written
inside of the function that the outer loop has. And one that grows once can come back to where it was (lists in lists of a type: `map`,
in it a `map` of a `map`, and in that the first one), so it takes a few copies in a row to say so. -/
def checkFinite (f : Name) (st : Array (Option Expr)) : M Unit := do
  let ancestors := (← get).stack.filter (·.f == f)
  unless ancestors.isEmpty do
    for i in [0:st.size] do
      match st[i]? with
      | some (some x) =>
        if ← funTy x then
          let ys ← ancestors.filterMapM fun p => pure ((p.static[i]?).bind fun o => o)
          let params := ancestors.flatMap fun p => p.captures.toList ++ p.dyn.toList
          let xN := norm x
          if ys.length ≥ 4 && !(ys.all fun y => xN.sizeWithoutSharing < (norm y).sizeWithoutSharing) && (← ys.allM fun y => do return !(← isDefEq x y)) &&
              (params.any (containsSub · xN) || ys.any fun y => xN != norm y && containsSub (norm y) xN) then
            throwError "{f} is called recursively with a different function argument: the function changes between calls, so there is no finite specialisation (specialising it would need a fresh copy at every call). Keep the same function at recursive calls, or pass what changes as an ordinary argument"
      | _ => pure ()

/-- A function argument must be known at every call reachable from an exported function: a definition, a lambda, or a partial application of
a definition to translated arguments. Anything else (a parameter, a choice between functions) has no first-order copy. -/
def checkKnown (f : Name) (st : Array (Option Expr)) : MetaM Unit := do
  for a in st do
    match a with
    | some a =>
      if (← funTy a) && !(← knownFun? a) then
        let h := (norm a).getAppFn
        if h.isFVar then
          let nm ← h.fvarId!.getUserName
          throwError "`{nm}` is a function passed in as a parameter: leanto calls only definitions. Here it is passed to `{f}`, which leanto cannot specialise to it: a callback may be called, or passed on unchanged to a definition that only calls it"
        throwError "{f} is called with a function that is not a definition, a lambda, or a partial application of a definition, so leanto cannot specialise it:{indentExpr a}\nPass a known function instead"
    | none => pure ()

/-- The theorem that says what `f` unfolds to. -/
def equationOf (f : Name) : MetaM Name := do
  if let some (t, use) := stdOnly.find? fun (t, _) => t.isPrefixOf f then
    throwPlain m!"{t} isn't supported: use {use}, which every language has and whose order is the keys'"
  match ← loopOf? f with
    | some thm => return thm
    | none => match ← unfolding? f with
      | some thm => return thm
      | none =>
        if (← getConstInfo f) matches .opaqueInfo _ then
          if f == `String.Internal.append then
            throwPlain m!"Lean makes the text of an `Option` (`toString xs.head?`) with `{f}`, of which nothing can be proved: write it yourself, as in `match o with | none => \"none\" | some x => s!\"(some \{x})\"`"
          throwError "`{f}` has no equation in Lean, since it is `partial`{if f.toString.endsWith ".beq" then ", as what `deriving BEq` makes for a type that is inside of a list or an option of itself is: write the comparison as a function (`def same : T → T → Bool`)" else ": show that it ends (`termination_by`)"}"
        throwError "no unfolding theorem for {f}"

/-- A new name for the copy of `f` at `st`, which is `closed` if it has no variables of the function around it. -/
def nameCopy (f : Name) (st : Array (Option Expr)) (closed : Bool) : M String := do
  -- a library function without a function argument is shared, so it isn't named after its first user
  let noFun ← st.allM fun a => do match a with
    | some a => return !(← whnf (← inferType a)).isForall
    | none => return true
  let outer := (← get).stack.map (·.name)
  -- Library copies keep the names they have always had (README shows
  -- `subtotal_foldl` verbatim); only a user's own helper is named for the
  -- known function it was specialised to.
  let libraryFn := ["Init.", "Std.", "Leanto.", "List.", "Array.", "String.", "Nat.", "Int.",
    "Char.", "Bool.", "Option.", "Except."].any (fun p => f.toString.startsWith p)
  let funHints ← if libraryFn then pure [] else st.toList.filterMapM fun a => do
    match a with
    | some a => if ← funTy a then return some ("_".intercalate (List.take 3 (funParts a).eraseDups)) else return none
    | none => return none
  freshFn f (if closed && noFun then [] else outer) ("_".intercalate funHints)

/-- What a function is translated from. -/
structure Body where
  rhs : Expr
  /-- That the function is what it unfolds to. -/
  thm : Expr
  /-- That it is `rhs`, as a function of the arguments, where that is something else: a loop in place of its recursion. -/
  loop : Option Expr := none

/-- The body of `f`, by its theorem `eqn`, applied to `all` (`app`), of which `caps` and `ys` are arguments of the code. Recursion that can be a
loop is one. -/
def bodyOf (f eqn : Name) (app : Expr) (all caps ys : Array Expr) : MetaM Body := do
  -- the equation may be about the function before its last arguments
  let k ← forallTelescope (← inferType (← mkConstWithFreshMVarLevels eqn)) fun zs _ => return min zs.size all.size
  let mut thm ← mkAppOptM eqn ((all.extract 0 k).map some)
  for a in all.extract k all.size do thm ← mkCongrFun thm a
  let some (_, _, rhs) := (← instantiateMVars (← inferType thm)).eq? | throwError "unfolding theorem of {f}"
  let mut rhs := rhs
  let mut loop : Option Expr := none
  let tried ← try tryFoldr f eqn all caps ys (← inferType app) rhs catch _ => pure none
  match tried with
  | some (r', e') => rhs := r'; loop := some e'
  | none =>
    let written := rhs
    if let some start ← consLoop? f eqn then
      let first ← (all.extract k all.size).foldlM (fun t a => mkCongrFun t a) (← mkAppOptM start ((all.extract 0 k).map some))
      if let some (_, _, r) := (← instantiateMVars (← inferType first)).eq? then
        rhs := r; loop := some (← mkLambdaFVars (caps ++ ys) first)
        checkRepeatedHost f (norm written)
  if [``Loop.loop, ``Loop.range, ``Loop.steps].contains f then
    if let some (r', e') ← loopEnds? (caps ++ ys) (← inferType app) rhs thm then rhs := r'; loop := some e'
  return { rhs, thm, loop }

/-- `checkRepeatedHost`, said of what the user wrote where `f` is a loop made of it. -/
def checkHostCalls (f : Name) (rhs : Expr) : MetaM Unit := do
  match f with
  | .str of "small_onto" =>
    try checkRepeatedHost f (norm rhs) catch _ =>
      throwError "{of} makes a list by calling itself for the rest of it, which leanto turns into a loop, and it can't check the calls of a function passed in once it is one. Use `map`, `filterMap` or `filter` on the list, or pass what is made so far as an argument (`go (x :: rest) made = go rest (f x :: made)`) and `reverse` it at the end"
  | _ => checkRepeatedHost f (norm rhs)

/-- Recursion over a list/array that is not a tail call grows the host stack per element (overflows around 100k in generated code).
Tail-recursive shapes already become loops in every printer; refuse the rest here, by name, instead of crashing at runtime. (Recursion
over a user's own inductive is left alone, whatever else the function takes: its depth is the value's depth, not a list length, and gen
names the argument, Deep.lean.) library/test code is exempt (its recursion is trusted and bounded by construction); user modules are
checked -/
def checkTail (f : Name) (fn : Fn) (app : Expr) (args : Array Expr) (rhs : Expr) : MetaM Unit := do
  let libraryModule := ["Init.", "Std.", "Leanto.Map", "Leanto.Set", "Leanto.Key", "Leanto.Core.Loop",
    "Leanto.Core.AsOp", "Small.Test",
    "List.", "Array.", "String.", "Nat.", "Int.", "Char.", "Bool.", "Option.", "Except."].any (fun p => f.toString.startsWith p)
  if nonTailCall fn.name fn.code true && !libraryModule && fn.sig.1.any (fun t => match t with | .arr _ => true | .data l => l.startsWith "List<" | _ => false) &&
      !(← (← deepIn f app args fn.name fn.params fn.code).anyM fun i => do ownRecursive (← inferType args[i]!)) then
    throwError "{f}: recursive call not in tail position (grows the stack per element; generated code would overflow around 100,000 elements{if hasHostCall rhs then "; and a loop from the last element would call a function passed in as a parameter in another order than Lean's" else ""}): rewrite as a fold (`List.foldl (·+·) 0 xs`, `Array.foldl`), or make the recursion tail-recursive with an accumulator (for a parser, a stack of what is open: a list of your own)" 

end Leanto.Frontend
