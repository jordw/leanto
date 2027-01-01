import Leanto.Backend.Dyn.Tree
import Leanto.Backend.Types
/-!
# Where what is in a list or an array of an object is checked

A constructor checks its fields: the host calls it. What is in a list or an array it checks too, unless generated code makes objects of
that type: a loop would go through the whole array each time around. A function that is given such an object looks at those fields itself
(`Data.inside`). Of an object made of others of its type (a tree) it looks at what is in the first alone, and not in the
others: going through all of them would make a function that looks up one key read the whole tree. What a map holds is checked in its nodes, each once: the runtime
remembers those that it has gone through. A type that holds lists has a twin for the host, which only the host and the conversions make: it checks all.
-/
namespace Leanto.Backend.Dyn.Tree
open Lean Leanto.Core Leanto.Frontend Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)

/-- The types whose constructors `e` uses, by their labels. -/
partial def made : E → List String
  | .con t _ es => t :: es.flatMap made
  | .let_ _ a b => made a ++ made b
  | .field _ _ e => made e
  | .call _ es | .prim _ es => es.flatMap made
  | .case _ e as => made e ++ as.flatMap (made ·.2)
  | .host f es => made f ++ es.flatMap made
  | _ => []

/-- Whether a value of type `t` has something in it that the check of a field leaves out where it isn't `deep`. -/
partial def holds? (data : List (String × Data)) (t : Ty) : Bool := match t with
  | .arr _ => true
  | .data l => match data.lookup l with
    | some d => d.kind == .list || d.kind == .map || !d.inside.isEmpty || ((d.kind == .opt || d.shape == .pair) && d.ctors.any fun (_, fs) => fs.any (holds? data ·.2))
    | none => false
  | _ => false

/-- Whether a value of type `t` is asked about at once: not of an array or a list, which a function would go through at each call, nor of an
option, whose own check in Python isn't one that a type checker can always follow. -/
partial def atOnce (data : List (String × Data)) (t : Ty) : Bool := match t with
  | .arr _ => false
  | .data l => match data.lookup l with
    | some d => d.kind != .list && d.shape != .opt && d.shape != .nul &&
        ((d.kind == .user && d.inside.isEmpty) || d.ctors.all fun (_, fs) => fs.all fun (f, t) => (d.kind == .user && !d.inside.contains f) || atOnce data t)
    | none => true
  | _ => true

/-- The types as a check goes by them in an array or a list: as a constructor does. -/
def inArray (types : List (String × Data)) : List (String × Data) := types.map fun (l, d) => (l, { d with inside := d.made })

/-- The types whose values a value of type `t` can have in it. -/
partial def reached (data : List (String × Data)) (seen : List String) (t : Ty) : List String := match t with
  | .arr t => reached data seen t
  | .data l => if seen.contains l then seen else match data.lookup l with
    | some d => d.ctors.foldl (fun seen (_, fs) => fs.foldl (fun seen (_, t) => reached data seen t) seen) (l :: seen)
    | none => seen
  | _ => seen

/-- Whether the field `i` of the constructor `k` of the type `c` has a type made of `c`'s parameters, as `Array α` is: where the type is
written, nothing is known of the elements. `whole`: whether it is one of them. -/
def ofParams (c : Name) (whole : Bool := false) : MetaM (Nat → Nat → Bool) := do
  let some (.inductInfo iv) := (← getEnv).find? c | return fun _ _ => false
  if iv.numParams == 0 then return fun _ _ => false
  let all ← iv.ctors.mapM fun cn => do Meta.forallTelescope (← Meta.inferType (← Meta.mkConstWithFreshMVarLevels cn)) fun ys _ => do
    let ps := ys.toList.take iv.numParams
    (← dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do
      let t ← Meta.inferType y
      return if whole then t.isFVar else !t.isFVar && ps.any (containsFVar' t)
  return fun k i => ((all[k]?.bind (·[i]?))).getD false
where
  containsFVar' (t p : Expr) : Bool := p.isFVar && t.containsFVar p.fvarId!

/-- Whether what the field `i` of the constructor `k` of the type `c` may be is for each use of the type to say: it is of one of `c`'s
parameters, or an option, a pair or an object with such a field. Its constructors don't ask then, though every use here may agree: a model
that imports the file can have others. (Those of a type made of itself do: no function asks in all of its values.) -/
partial def usesSay (c : Name) : MetaM (Nat → Nat → Bool) := do
  let some (.inductInfo iv) := (← getEnv).find? c | return fun _ _ => false
  if iv.numParams == 0 || (← again c) then return fun _ _ => false
  let all ← fields iv fun ps t => says [c] ps t
  return fun k i => ((all[k]?.bind (·[i]?))).getD false
where
  fields {α : Type} (iv : InductiveVal) (f : List Expr → Expr → MetaM α) : MetaM (List (List α)) :=
    iv.ctors.mapM fun cn => do Meta.forallTelescope (← Meta.inferType (← Meta.mkConstWithFreshMVarLevels cn)) fun ys _ => do
      (← dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do f (ys.toList.take iv.numParams) (← Meta.inferType y)
  says (seen : List Name) (ps : List Expr) (t : Expr) : MetaM Bool := do
    let t ← Meta.whnfR (noId t)
    if t.isFVar then return ps.contains t
    if !ps.any fun p => p.isFVar && t.containsFVar p.fvarId! then return false
    let some c := t.getAppFn.constName? | return false
    if c == ``Option || c == ``Prod then return ← t.getAppArgs.anyM (says seen ps)
    if seen.contains c || [``List, ``Array].contains c || (← again c) then return false
    let some (.inductInfo iv) := (← getEnv).find? c | return false
    return (← fields iv (says (c :: seen))).any (·.any id)
  /-- Whether the type `c` is made of itself. -/
  again (c : Name) : MetaM Bool := do
    let some (.inductInfo iv) := (← getEnv).find? c | return false
    return iv.isRec || iv.all.length > 1

/-- `data`, of `st.types` in their order, with the fields that a function looks at: as a constructor goes by it, and as a function does;
and whether the constructors of a type check all that their fields hold. -/
def lookInside (st : St) (data : List (String × Data)) : MetaM (List (String × Data) × List (String × Data) × (Name → Bool)) := do
  let env ← getEnv
  let data := data.map fun (l, d) => (l, if d.kind == .map then { d with mark := markOf env st l (classes := true) } else d)
  let types := (st.types.toList.zip data).map fun (t, (l, d)) => (t.lean.getAppFn.constName?.getD .anonymous, !t.lean.getAppArgs.isEmpty, l, d)
  let makes := (st.fns.toList.flatMap (made ·.code)).eraseDups
  let twin (c : Name) : Bool := c.getPrefix matches .str _ "host"
  -- (the core's form of a type with a twin: no function takes it from the host)
  let core (c : Name) : Bool := st.twinTypes.contains c || st.coreTypes.contains c
  let other (c : Name) : Bool := st.omitTypes.contains c
  -- a function's check of a type made of itself would have no end: its constructors check all that they can
  let again (l : String) (t : Ty) : Bool := (reached data [] t).contains l
  let recursive (l : String) (d : Data) : Bool := d.ctors.any fun (_, fs) => fs.any (again l ·.2)
  let looks (c : Name) (l : String) (d : Data) : Bool := d.kind == .user && (d.shape == .struct || d.shape == .union) && !core c && !recursive l d
  let making (c : Name) : Bool := !twin c && (other c || types.any fun (c', _, l, _) => c' == c && makes.contains l)
  let open_ ← ((types.filter (·.2.1)).map (·.1)).eraseDups.mapM fun c => return (c, ← ofParams c)
  -- the constructors of such a type can't look at the elements
  let generic (data : List (String × Data)) (c : Name) : Bool := match open_.lookup c with
    | some of => types.any fun (c', _, _, d) => c' == c && d.ctors.zipIdx.any fun ((_, fs), k) => fs.zipIdx.any fun ((_, t), i) => of k i && holds? data t
    | none => false
  -- a type with parameters is written once: what its uses don't agree on, its constructors don't check
  let says ← open_.mapM fun (c, _) => return (c, ← usesSay c)
  let differ (c : Name) (k i : Nat) (t : Ty) : Bool := (says.lookup c).any (· k i) || types.any fun (c', _, _, d) => c' == c && ((d.ctors[k]?.bind (·.2[i]?)).map (·.2)) != some t
  let fields (d : Data) (which : Nat → Nat → Ty → Bool) : List String :=
    (d.ctors.zipIdx.flatMap fun ((_, fs), k) => fs.zipIdx.filterMap fun ((f, t), i) => if which k i t then some f else none).eraseDups
  let inside (data : List (String × Data)) (c : Name) (params : Bool) (l : String) (d : Data) : List String :=
    -- (a set's constructor is the runtime's, for any elements)
    if d.kind == .set then fields d fun _ _ _ => true else
    if looks c l d then fields d fun k i t => (params && differ c k i t) || ((making c || generic data c) && holds? data t) else []
  let step (data : List (String × Data)) : List (String × Data) := types.map fun (c, params, l, d) => (l, { d with inside := inside data c params l d })
  let data := (List.range (data.length + 1)).foldl (fun data _ => step data) data
  -- Of a type made of itself, a function looks at what the type's uses don't agree on, in the value that it is given or that is a field of
  -- one, and not in those it is made of; and only at what can be asked at once. The constructors don't go by this: a field of such a type is
  -- checked for being one. (Fields go by their names, which constructors can share: each of a name has to be such a field.)
  let named (d : Data) (which : Nat → Nat → Ty → Bool) (every : Ty → Bool) : List String :=
    (fields d which).filter fun f => d.ctors.all fun (_, fs) => fs.all fun (g, t) => g != f || every t
  let own (c : Name) (params : Bool) (l : String) (d : Data) : List String :=
    if params && d.kind == .user && recursive l d then named d (differ c) fun t => !again l t && atOnce data t else []
  let owns (t : Ty) : Bool := match t with | .data l => types.any fun (c, params, l', d) => l' == l && !(own c params l d).isEmpty | _ => false
  let given := (types.zip data).map fun ((c, params, _, _), (l, d)) =>
    (l, { d with made := d.inside, inside := (d.inside ++ if recursive l d then own c params l d else
      if d.kind == .user && (d.shape == .struct || d.shape == .union) then named d (fun _ _ t => owns t) (atOnce data) else []).eraseDups })
  return (data.map fun (l, d) => (l, { d with made := d.inside }), given, fun c => !core c && !((making c || generic data c) && types.any fun (c', _, l, d) => c' == c && looks c l d))
end Leanto.Backend.Dyn.Tree
