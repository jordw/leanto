import Leanto.Backend.Rust.RustAst
/-!
# Freeing a deep value

Rust frees a value of a type made of itself with a call for each level, and a stack overflow ends the process. A type that is on
a cycle gets an `impl Drop` that moves what is inside of it into a list of parts and takes those apart in a loop. A part is moved
out only if nothing else holds it.

A part behind an `Arc` needs something to leave in its place: a value of its type that can be written down (`Mode.value`), or,
for a generic type whose every constructor holds a value of its parameter, a leaf of the value that is being freed
(`Mode.leaf`), which needs a field of the type itself in every constructor that holds one of the group. A group of types for which
there is neither has no `impl`, and frees as Rust does: generic types made of each other, or of themselves through a pair or an
`Except`, of which every constructor holds a value of a parameter.

`blocks` is the items. They are not in the model of Rust (RustModel.lean), which takes for granted that freeing
a value changes no answer; that this code is such a freeing is trusted.
-/
namespace Leanto.Backend.Rust.Free
open Ast (Ty P E Q S B Param Fn Item Self)

/-- What a field holds. -/
inductive Slot where
  /-- nothing of the program's types; `hollow`: a value of it, written down -/
  | leaf (type : Ty) (hollow : Option E)
  | boxed (s : Slot) | option (s : Slot) | pair (a b : Slot) | list (s : Slot) | array (s : Slot) | vec (s : Slot)
  | map (k v : Slot) | set (s : Slot)
  /-- a type that is declared, at these arguments: `Node.key` -/
  | data (key : Ty)
  deriving Inhabited

structure Ctor where
  /-- the variant; empty for a structure -/
  name : String
  fields : List (String × Slot)
  deriving Inhabited

structure Node where
  /-- the type -/
  key : Ty
  path : String
  /-- its parameters -/
  generics : List String
  struct : Bool
  ctors : List Ctor
  /-- a declaration, at its own parameters: only such a type can have an `impl` -/
  decl : Bool
  /-- this file declares it -/
  here : Bool
  deriving Inhabited

partial def Slot.type : Slot → Ty
  | .leaf t _ => t
  | .boxed s => .app ["std", "sync", "Arc"] [s.type]
  | .option s => .app ["Option"] [s.type]
  | .pair a b => .tup [a.type, b.type]
  | .list s => .app ["rt", "List"] [s.type]
  | .array s => .app ["rt", "Array"] [s.type]
  | .vec s => .app ["Vec"] [s.type]
  | .map k v => .app ["rt", "Map"] [k.type, v.type]
  | .set s => .app ["rt", "Set"] [s.type]
  | .data k => k
/-- What a set's map has at each of its keys. -/
def boolSlot : Slot := .leaf (.path ["bool"]) (some (.path ["false"]))

/-- The types that a slot names. -/
def Slot.keys : Slot → List Ty
  | .leaf .. => []
  | .boxed s | .option s | .list s | .array s | .vec s | .set s => s.keys
  | .pair a b | .map a b => a.keys ++ b.keys
  | .data k => [k]

def node? (ns : List Node) (k : Ty) : Option Node := ns.find? (·.key == k)
def Node.slots (n : Node) : List Slot := n.ctors.flatMap fun c => c.fields.map (·.2)

/-- The types that a value of `k` can have inside of it. -/
partial def reach (ns : List Node) (k : Ty) : List Ty :=
  let rec go (seen : List Ty) : List Ty → List Ty
    | [] => seen
    | k :: todo =>
      let new := (((node? ns k).map (·.slots)).getD []).flatMap (·.keys) |>.eraseDups.filter (!seen.contains ·)
      go (seen ++ new) (new ++ todo)
  go [] [k]

/-- Each type that is on a cycle, with those of the cycle: itself among them. -/
def groups (ns : List Node) : List (List Node) :=
  let reached := ns.map fun n => (n.key, reach ns n.key)
  let reaches (a b : Ty) : Bool := ((reached.lookup a).getD []).contains b
  let on := ns.filter fun n => n.decl && reaches n.key n.key
  (on.foldl (init := (([] : List Ty), ([] : List (List Node)))) fun (done, out) n =>
    if done.contains n.key then (done, out) else
    let g := on.filter fun m => m.here == n.here && reaches n.key m.key && reaches m.key n.key
    (done ++ g.map (·.key), out ++ [g])).2

/-- Whether a value of the slot can hold a value of a type of the group. -/
def relevant (ns : List Node) (group : List Ty) (s : Slot) : Bool :=
  s.keys.any fun k => group.contains k || (reach ns k).any group.contains

/-! ## What is left in a part's place -/

/-- A value of `s` that can be written down, with no call that could nest, made of those that there are of the types (`known`). -/
partial def hollow (known : List (Ty × E)) : Slot → Option E
  | .leaf _ h => h
  | .boxed s => (hollow known s).map fun h => .call (.path ["std", "sync", "Arc", "new"]) [h]
  | .option _ => some (.path ["None"])
  | .pair a b => do some (.tup [← hollow known a, ← hollow known b])
  | .list _ => some (new ["rt", "List"])
  | .array _ => some (new ["rt", "Array"])
  | .vec _ => some (new ["Vec"])
  | .map .. => some (new ["rt", "Map"])
  | .set _ => some (.struct ["rt", "Set"] [("tree", new ["rt", "Map"])] none)
  | .data k => known.lookup k
where new (p : List String) : E := .call (.path (p ++ ["new"])) []

/-- Whether an expression of `hollow` allocates something. -/
partial def allocates : E → Bool
  | .call (.path p) es => p == ["std", "sync", "Arc", "new"] || p == ["rt", "Array", "new"] || es.any allocates
  | .tup es => es.any allocates
  | .struct _ fs _ => fs.any fun f => allocates f.2
  | _ => false
/-- One such value of each type that has one. What is left in a part's place is freed in turn, and what it has inside is given
such a value again: so that this ends, a value has only types in it that had theirs in an earlier round. -/
def hollows (ns : List Node) (here : Bool) : List (Ty × E) :=
  let round (known : List (Ty × E)) : List (Ty × E) :=
    known ++ ns.filterMap fun n => do
      if n.here != here || (known.lookup n.key).isSome then none else
      let all := n.ctors.filterMap fun c => do
        let fs ← c.fields.mapM fun (f, s) => do some (f, ← hollow known s)
        let path := if n.struct then [n.path] else [n.path, c.name]
        some (if fs.isEmpty then E.path path else .struct path fs none)
      -- one that allocates nothing, if there is one
      let t ← (all.find? (!allocates ·)) <|> all.head?
      some (n.key, t)
  (List.range ns.length).foldl (fun known _ => round known) []

inductive Mode where
  | value (e : E)
  /-- by constructor, the field to go down by, to a leaf -/
  | leaf (down : List (String × String))
  | none
  deriving Inhabited

def mode (ns : List Node) (group : List Ty) (n : Node) : Mode :=
  match (hollows ns n.here).lookup n.key with
  | some t => .value t
  | .none =>
    let down := (n.ctors.filter fun c => c.fields.any fun f => relevant ns group f.2).map fun c =>
      (c.name, (c.fields.find? fun f => match f.2 with | .boxed (.data k) => k == n.key | _ => false).map (·.1))
    if n.struct || down.any (·.2.isNone) then .none else .leaf (down.filterMap fun (c, f) => f.map ((c, ·)))

/-- Whether there is something to leave behind wherever a part is taken from behind a `&mut`. -/
partial def possible (ns : List Node) (group : List Ty) (modes : List (Ty × Mode)) (seen : List Ty) (s : Slot) : Bool :=
  if !relevant ns group s then true else
  match s with
  | .data k =>
    if group.contains k then (match modes.lookup k with | some (.value _) => true | _ => false)
    else seen.contains k || (((node? ns k).map (·.slots)).getD []).all (possible ns group modes (k :: seen))
  | .boxed (.data k) =>
    if group.contains k then !(modes.lookup k matches some .none)
    else possible ns group modes seen (.data k)
  | .boxed s => possible ns group modes seen s
  | .pair a b => possible ns group modes seen a && possible ns group modes seen b
  -- what is in a container is moved out of it: nothing is left behind
  | _ => true

/-- A group, with what is left in the place of each of its types; `ok`: whether it gets its `impl`. -/
structure Group where
  members : List Node
  modes : List (Ty × Mode)
  ok : Bool

def group (ns : List Node) (members : List Node) : Group :=
  let keys := members.map (·.key)
  let modes := members.map fun n => (n.key, mode ns keys n)
  { members, modes, ok := members.all fun n => n.slots.all (possible ns keys modes []) }

/-! ## The items -/

structure St where
  /-- the names of the variables so far -/
  vars : Nat := 0
  /-- the kinds of part -/
  kinds : List Slot := []
abbrev M := StateM St

structure Env where
  ns : List Node
  g : Group
  keys : List Ty
  parts : String
  /-- the types for which a leaf stands in, and the variable that holds it -/
  leaves : List (Ty × String)

def fresh : M String := modifyGet fun s => (s!"x{s.vars + 1}", { s with vars := s.vars + 1 })
def kind (s : Slot) : M Nat := do
  match (← get).kinds.findIdx? (·.type == s.type) with
  | some i => return i
  | .none =>
    modify fun st => { st with kinds := st.kinds ++ [s] }
    return (← get).kinds.length - 1

/-! Short names for what the items are made of. -/
def v (x : String) : E := .path [x]
def call (p : List String) (es : List E) : E := .call (.path p) es
def dot (e : E) (m : String) (es : List E := []) : E := .method e m [] es
def not (e : E) : E := .un "!" e
def body (ss : List S) : B := .mk ss none
def gives (e : E) : B := .mk [] (some e)
def var (x : String) : P := if x == "_" then .wild else .bind false x
def some' (x : String) : P := .con ["Some"] [var x]
def ifS (q : E) (b : List S) : S := .run (.ifE [.is q] (body b) none)
/-- `if let Some(x) = e { … }` -/
def ifSome (x : String) (e : E) (b : List S) : S := .run (.ifE [.isP (some' x) e] (body b) none)
def letS (p : P) (e : E) : S := .letS p none (some e)
def memTake (e : E) : E := call ["std", "mem", "take"] [e]
def memReplace (a b : E) : E := call ["std", "mem", "replace"] [a, b]

def push (e : Env) (s : Slot) (x : E) : M S := return .run (dot (v "parts") "push" [call [e.parts, s!"P{← kind s}"] [x]])

/-- Whether some constructor of `n` holds nothing of the group. -/
def someWithout (e : Env) (n : Node) : Bool := !n.struct && n.ctors.any fun c => !c.fields.any fun f => relevant e.ns e.keys f.2
def Node.ctor (n : Node) (c : String) : List String := if n.struct then [n.path] else [n.path, c]

/-- The pattern of a constructor that names what holds something of the group, and those names. -/
def pattern (e : Env) (n : Node) (c : Ctor) : M (P × List (String × Slot)) := do
  let named ← (c.fields.filter fun f => relevant e.ns e.keys f.2).mapM fun (f, s) => return (f, ← fresh, s)
  return (.struct (n.ctor c.name) (named.map fun (f, x, _) => (f, var x)) (named.length < c.fields.length), named.map fun (_, x, s) => (x, s))

/-- `body` of what the constructors of `n` hold, of the value `x`. -/
def cases (e : Env) (n : Node) (x : E) (act : E → Slot → M (List S)) : M (List S) := do
  let relevantCtors := n.ctors.filter fun c => c.fields.any fun f => relevant e.ns e.keys f.2
  let arms ← relevantCtors.mapM fun c => do
    let (p, fs) ← pattern e n c
    return (p, ← fs.flatMapM fun (x, s) => act (v x) s)
  let arm (p : P) (b : List S) : List P × Option E × E := ([p], .none, .block (body b))
  match arms with
  | [(p, b)] =>
    if n.struct then return letS p x :: b
    if n.ctors.length > 1 then return [.run (.ifE [.isP p x] (body b) none)]
    return [.run (.matchE x [arm p b])]
  | arms => return [.run (.matchE x (arms.map (fun (p, b) => arm p b) ++ if arms.length < n.ctors.length then [arm .wild []] else []))]

mutual
/-- Takes apart `x`, a value of the slot that is ours. -/
partial def own (e : Env) (x : E) (s : Slot) : M (List S) := do
  match s with
  | .leaf .. => return []
  | .data k =>
    let some n := node? e.ns k | return []
    if e.keys.contains k then
      let line ← push e s x
      return [if someWithout e n then ifS (dot x "has_parts") [line] else line]
    cases e n x (own e)
  | .boxed t =>
    let y ← fresh
    return [ifSome y (call ["std", "sync", "Arc", "into_inner"] [x]) (← own e (v y) t)]
  | .option t =>
    let y ← fresh
    return [ifSome y x (← own e (v y) t)]
  | .pair a b =>
    let y ← if relevant e.ns e.keys a then fresh else pure "_"
    let z ← if relevant e.ns e.keys b then fresh else pure "_"
    return letS (.tup [var y, var z]) x :: (← if y == "_" then pure [] else own e (v y) a) ++ (← if z == "_" then pure [] else own e (v z) b)
  | .list _ | .map .. | .vec _ => return [← push e s x]
  | .array t =>
    let y ← fresh; let z ← fresh
    return [letS (.bind true y) x, ifSome z (dot (v y) "vec_alone") [← push e (.vec t) (memTake (v z))]]
  | .set t =>
    let y ← fresh
    return letS (var y) (.field x "tree") :: (← own e (v y) (.map t boolSlot))

/-- Takes what is ours alone out of `p`, a `&mut` to a value of the slot. -/
partial def take (e : Env) (p : E) (s : Slot) : M (List S) := do
  match s with
  | .leaf .. => return []
  | .data k =>
    let some n := node? e.ns k | return []
    if e.keys.contains k then
      let some (.value h) := e.g.modes.lookup k | return []
      let line ← push e s (memReplace p h)
      return [if someWithout e n then ifS (dot p "has_parts") [line] else line]
    cases e n p (take e)
  | .boxed (.data k) =>
    match e.leaves.lookup k, node? e.ns k with
    | some leaf, some n =>
      let x ← fresh; let y ← fresh
      return [ifS (dot (call ["std", "sync", "Arc", "get_mut"] [p]) "is_some_and" [.fn [var "x"] (dot (v "x") "has_parts")])
        [letS (var x) (dot (dot (v leaf) "get_or_insert_with" [.fn [] (call [n.path, "leaf"] [p])]) "clone"),
         ifSome y (call ["std", "sync", "Arc", "into_inner"] [memReplace p (v x)]) [← push e (.data k) (v y)]]]
    | _, _ => takeBoxed e p (.data k)
  | .boxed t => takeBoxed e p t
  | .option t =>
    -- (what is taken out is ours: nothing but `None` has to be left behind)
    let x ← fresh
    return [ifSome x (dot p "take") (← own e (v x) t)]
  | .pair a b =>
    let y ← if relevant e.ns e.keys a then fresh else pure "_"
    let z ← if relevant e.ns e.keys b then fresh else pure "_"
    return letS (.tup [var y, var z]) p :: (← if y == "_" then pure [] else take e (v y) a) ++ (← if z == "_" then pure [] else take e (v z) b)
  | .list _ | .map .. => return [ifS (dot p "alone") [← push e s (memTake p)]]
  | .array t =>
    let x ← fresh
    return [.run (.ifE [.isP (some' x) (dot p "vec_alone"), .is (not (dot (v x) "is_empty"))] (body [← push e (.vec t) (memTake (v x))]) none)]
  | .vec _ => return [ifS (not (dot p "is_empty")) [← push e s (memTake p)]]
  | .set t =>
    let x ← fresh
    return letS (var x) (.un "&mut" (.field p "tree")) :: (← take e (v x) (.map t boolSlot))
partial def takeBoxed (e : Env) (p : E) (t : Slot) : M (List S) := do
  let x ← fresh
  return [ifSome x (call ["std", "sync", "Arc", "get_mut"] [p]) (← take e (v x) t)]
end

/-- What is done with a part of kind `i`. -/
def arm (e : Env) (i : Nat) (s : Slot) (leafArgs : List E) : M (List P × Option E × E) := do
  let here (p : P) (b : E) : List P × Option E × E := ([.con [e.parts, s!"P{i}"] [p]], .none, b)
  let popped (m : String) (t : Slot) : M (List P × Option E × E) := do
    let y ← fresh
    return here (.bind true "x") (.block (body [ifSome y (dot (v "x") m) ((← push e s (v "x")) :: (← own e (v y) t))]))
  match s with
  | .data _ => return here (.bind true "x") (dot (v "x") "take_apart" (v "parts" :: leafArgs))
  | .list t => popped "pop_alone" t
  | .vec t => popped "pop" t
  | .map k w =>
    let value ← if relevant e.ns e.keys w then own e (.field (v "n") "val") w else pure []
    let key ← if relevant e.ns e.keys k then own e (.field (v "n") "key") k else pure []
    return here (var "x") (.block (body [ifSome "n" (dot (v "x") "into_node")
      ([← push e s (.field (v "n") "left"), ← push e s (.field (v "n") "right")] ++ value ++ key)]))
  -- (there are no other kinds)
  | _ => return here .wild (.block (body []))

/-- The arms of every kind; taking one apart can find another. -/
partial def arms (e : Env) (leafArgs : List E) (i : Nat) : M (List (List P × Option E × E)) := do
  let some s := (← get).kinds[i]? | return []
  return (← arm e i s leafArgs) :: (← arms e leafArgs (i + 1))

def allowed : List String := ["clippy::collapsible_if", "clippy::collapsible_match", "clippy::large_enum_variant"]

/-- The items of a group, whose parts are the enum `parts`. -/
def items (ns : List Node) (g : Group) (parts : String) : List Item := Id.run do
  let some first := g.members.head? | return []
  let keys := g.members.map (·.key)
  let leafModes := g.members.filter fun n => match g.modes.lookup n.key with | some (.leaf _) => true | _ => false
  let leaves := leafModes.zipIdx.map fun (n, i) => (n.key, s!"leaf{i}")
  let e : Env := { ns, g, keys, parts, leaves }
  let generics := first.generics.map fun x => ({ name := x } : Param)
  let partsT : Ty := .app [parts] (first.generics.map fun x => .path [x])
  let arc (t : Ty) : Ty := .app ["std", "sync", "Arc"] [t]
  let leafParams := leaves.map fun (k, x) => (var x, Ty.ref none true (.app ["Option"] [arc k]))
  let leafArgs := leaves.map fun (_, x) => v x
  let leafRefs := leaves.map fun (_, x) => E.un "&mut" (v x)
  let takeApart (self : Self) (b : B) : Fn :=
    { name := "take_apart", self, params := (var "parts", .ref none true (.app ["Vec"] [partsT])) :: leafParams, ret := none, body := b }
  let act : M (List Item) := do
    let members ← g.members.mapM fun n => do
      let b ← cases e n (v "self") (take e)
      let has : List Fn := if !someWithout e n then [] else
        let pats := (n.ctors.filter fun c => c.fields.any fun f => relevant ns keys f.2).map fun c => P.struct (n.ctor c.name) [] true
        [{ name := "has_parts", self := .ref, params := [], ret := some (.path ["bool"]), body := gives (.isMatch (v "self") pats) }]
      let leaf : List Fn := match g.modes.lookup n.key with
        | some (.leaf down) =>
          let arms := down.map fun (c, f) => ([P.struct [n.path, c] [(f, var "x")] true], none, E.block (body [.set (v "from") (v "x")]))
          let b := body [.loop (gives (.matchE (dot (v "from") "as_ref") (arms ++ [([.wild], none, .ret (some (dot (v "from") "clone")))])))]
          [{ name := "leaf", params := [(.bind true "from", .ref none false (arc n.key))], ret := some (arc n.key), body := b }]
        | _ => []
      let inherent : Item := .impl [] allowed generics none n.key [] [] (has ++ leaf ++ [takeApart .refMut (body b)])
      let early := if someWithout e n then [ifS (not (dot (v "self") "has_parts")) [.run (.ret none)]] else []
      let freed : B := body (early ++ (leaves.map fun (_, x) => letS (.bind true x) (v "None")) ++
          [letS (.bind true "parts") (call ["Vec", "new"] []), .run (dot (v "self") "take_apart" (.un "&mut" (v "parts") :: leafRefs)),
           .whileS [.isP (some' "part") (dot (v "parts") "pop")] (body [.run (dot (v "part") "take_apart" (.un "&mut" (v "parts") :: leafRefs))])])
      let drop : Item := .impl [] [] generics (some (.path ["Drop"])) n.key [] [] [{ name := "drop", self := .refMut, params := [], ret := none, body := freed }]
      -- each member is a kind of part: it is pushed wherever it is found
      return [inherent, drop]
    let arms ← arms e leafArgs 0
    let kinds := (← get).kinds
    let enum : List Item := [
      .enum ["Freeing does not nest: what a value has inside of it is taken apart in a loop."] [] allowed false parts generics (kinds.zipIdx.map fun (s, i) => ([], s!"P{i}", .tuple [s.type]))]
    return enum ++ [.impl [] allowed generics none partsT [] [] [takeApart .own (gives (.matchE (v "self") arms))]] ++ members.flatten
  return (act.run' {})

/-- A name for the parts of a group that no type has. -/
def partsName (taken : List String) (base : String) : String :=
  if !taken.contains base then base else
  (((List.range (taken.length + 1)).map fun i => s!"{base}{i + 2}").find? (!taken.contains ·)).getD base

/-- The items that free the values of the file's types without nesting. -/
def blocks (ns : List Node) : List Item :=
  ((groups ns).foldl (init := (ns.map (·.path), ([] : List Item))) fun (taken, out) ms =>
    let g := group ns ms
    match ms.head? with
    | some first =>
      if !g.ok || !first.here then (taken, out) else
      let parts := partsName taken ((if first.path.endsWith "_" then (first.path.dropEnd 1).toString else first.path) ++ "Parts")
      (parts :: taken, out ++ items ns g parts)
    | none => (taken, out)).2

/-- The types whose freeing nests: those on a cycle with nothing to leave behind. -/
def nesting (ns : List Node) : List Ty :=
  (groups ns).flatMap fun ms => if (group ns ms).ok then [] else ms.map (·.key)

end Leanto.Backend.Rust.Free
