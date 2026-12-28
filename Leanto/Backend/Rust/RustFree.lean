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

`blocks` is the text, item by item. The printer writes it, and the reader of a file (RustText.lean) accepts these items as they
are here, line for line, and no other. They are not in the model of Rust (RustModel.lean), which takes for granted that freeing
a value changes no answer; that this code is such a freeing is trusted.
-/
namespace Leanto.Backend.Rust.Free

/-- What a field holds. -/
inductive Slot where
  /-- nothing of the program's types; `hollow`: a value of it, written down -/
  | leaf (text : String) (hollow : Option String)
  | boxed (s : Slot) | option (s : Slot) | pair (a b : Slot) | list (s : Slot) | array (s : Slot) | vec (s : Slot)
  | map (k v : Slot) | set (s : Slot)
  /-- a type that is declared, at these arguments: `Node.key` -/
  | data (key : String)
  deriving Inhabited

structure Ctor where
  /-- the variant; empty for a structure -/
  name : String
  fields : List (String × Slot)
  deriving Inhabited

structure Node where
  /-- the type's text -/
  key : String
  path : String
  /-- `<A>`, or empty -/
  generics : String
  struct : Bool
  ctors : List Ctor
  /-- a declaration, at its own parameters: only such a type can have an `impl` -/
  decl : Bool
  /-- this file declares it -/
  here : Bool
  deriving Inhabited

partial def Slot.text : Slot → String
  | .leaf t _ => t
  | .boxed s => s!"std::sync::Arc<{s.text}>"
  | .option s => s!"Option<{s.text}>"
  | .pair a b => s!"({a.text}, {b.text})"
  | .list s => s!"rt::List<{s.text}>"
  | .array s => s!"rt::Array<{s.text}>"
  | .vec s => s!"Vec<{s.text}>"
  | .map k v => s!"rt::Map<{k.text}, {v.text}>"
  | .set s => s!"rt::Set<{s.text}>"
  | .data k => k

/-- The types that a slot names. -/
def Slot.keys : Slot → List String
  | .leaf .. => []
  | .boxed s | .option s | .list s | .array s | .vec s | .set s => s.keys
  | .pair a b | .map a b => a.keys ++ b.keys
  | .data k => [k]

def node? (ns : List Node) (k : String) : Option Node := ns.find? (·.key == k)
def Node.slots (n : Node) : List Slot := n.ctors.flatMap fun c => c.fields.map (·.2)

/-- The types that a value of `k` can have inside of it. -/
partial def reach (ns : List Node) (k : String) : List String :=
  let rec go (seen : List String) : List String → List String
    | [] => seen
    | k :: todo =>
      let new := (((node? ns k).map (·.slots)).getD []).flatMap (·.keys) |>.eraseDups.filter (!seen.contains ·)
      go (seen ++ new) (new ++ todo)
  go [] [k]

/-- Each type that is on a cycle, with those of the cycle: itself among them. -/
def groups (ns : List Node) : List (List Node) :=
  let reached := ns.map fun n => (n.key, reach ns n.key)
  let reaches (a b : String) : Bool := ((reached.lookup a).getD []).contains b
  let on := ns.filter fun n => n.decl && reaches n.key n.key
  (on.foldl (init := (([] : List String), ([] : List (List Node)))) fun (done, out) n =>
    if done.contains n.key then (done, out) else
    let g := on.filter fun m => m.here == n.here && reaches n.key m.key && reaches m.key n.key
    (done ++ g.map (·.key), out ++ [g])).2

/-- Whether a value of the slot can hold a value of a type of the group. -/
def relevant (ns : List Node) (group : List String) (s : Slot) : Bool :=
  s.keys.any fun k => group.contains k || (reach ns k).any group.contains

/-! ## What is left in a part's place -/

/-- A value of `s` that can be written down, with no call that could nest, made of those that there are of the types (`known`). -/
partial def hollow (known : List (String × String)) : Slot → Option String
  | .leaf _ h => h
  | .boxed s => (hollow known s).map fun h => s!"std::sync::Arc::new({h})"
  | .option _ => some "None"
  | .pair a b => do some s!"({← hollow known a}, {← hollow known b})"
  | .list _ => some "rt::List::new()"
  | .array _ => some "rt::Array::new()"
  | .vec _ => some "Vec::new()"
  | .map .. => some "rt::Map::new()"
  | .set _ => some "rt::Set { tree: rt::Map::new() }"
  | .data k => known.lookup k

/-- One such value of each type that has one. What is left in a part's place is freed in turn, and what it has inside is given
such a value again: so that this ends, a value has only types in it that had theirs in an earlier round. -/
def hollows (ns : List Node) (here : Bool) : List (String × String) :=
  let round (known : List (String × String)) : List (String × String) :=
    known ++ ns.filterMap fun n => do
      if n.here != here || (known.lookup n.key).isSome then none else
      let all := n.ctors.filterMap fun c => do
        let fs ← c.fields.mapM fun (f, s) => do some s!"{f}: {← hollow known s}"
        let path := if n.struct then n.path else s!"{n.path}::{c.name}"
        some (if fs.isEmpty then path else s!"{path} \{ {", ".intercalate fs} }")
      -- one that allocates nothing, if there is one
      let without (t s : String) : Bool := (t.splitOn s).length == 1
      let t ← (all.find? fun t => without t "Arc::new" && without t "Array::new") <|> all.head?
      some (n.key, t)
  (List.range ns.length).foldl (fun known _ => round known) []

inductive Mode where
  | value (text : String)
  /-- by constructor, the field to go down by, to a leaf -/
  | leaf (down : List (String × String))
  | none
  deriving Inhabited, BEq

def mode (ns : List Node) (group : List String) (n : Node) : Mode :=
  match (hollows ns n.here).lookup n.key with
  | some t => .value t
  | .none =>
    let down := (n.ctors.filter fun c => c.fields.any fun f => relevant ns group f.2).map fun c =>
      (c.name, (c.fields.find? fun f => match f.2 with | .boxed (.data k) => k == n.key | _ => false).map (·.1))
    if n.struct || down.any (·.2.isNone) then .none else .leaf (down.filterMap fun (c, f) => f.map ((c, ·)))

/-- Whether there is something to leave behind wherever a part is taken from behind a `&mut`. -/
partial def possible (ns : List Node) (group : List String) (modes : List (String × Mode)) (seen : List String) (s : Slot) : Bool :=
  if !relevant ns group s then true else
  match s with
  | .data k =>
    if group.contains k then (match modes.lookup k with | some (.value _) => true | _ => false)
    else seen.contains k || (((node? ns k).map (·.slots)).getD []).all (possible ns group modes (k :: seen))
  | .boxed (.data k) =>
    if group.contains k then modes.lookup k != some .none
    else possible ns group modes seen (.data k)
  | .boxed s => possible ns group modes seen s
  | .pair a b => possible ns group modes seen a && possible ns group modes seen b
  -- what is in a container is moved out of it: nothing is left behind
  | _ => true

/-- A group, with what is left in the place of each of its types; `ok`: whether it gets its `impl`. -/
structure Group where
  members : List Node
  modes : List (String × Mode)
  ok : Bool

def group (ns : List Node) (members : List Node) : Group :=
  let keys := members.map (·.key)
  let modes := members.map fun n => (n.key, mode ns keys n)
  { members, modes, ok := members.all fun n => n.slots.all (possible ns keys modes []) }

/-! ## The text -/

structure St where
  /-- the names of the variables so far -/
  vars : Nat := 0
  /-- the kinds of part, by their types' texts -/
  kinds : List (String × Slot) := []
abbrev M := StateM St

structure Env where
  ns : List Node
  g : Group
  keys : List String
  parts : String
  /-- the types for which a leaf stands in, and the variable that holds it -/
  leaves : List (String × String)

def fresh : M String := modifyGet fun s => (s!"x{s.vars + 1}", { s with vars := s.vars + 1 })
def kind (s : Slot) : M Nat := do
  let t := s.text
  match (← get).kinds.findIdx? (·.1 == t) with
  | some i => return i
  | .none =>
    modify fun st => { st with kinds := st.kinds ++ [(t, s)] }
    return (← get).kinds.length - 1
def push (e : Env) (s : Slot) (v : String) : M String := return s!"parts.push({e.parts}::P{← kind s}({v}));"

def indent (ls : List String) : List String := ls.map ("    " ++ ·)
def block (head : String) (body : List String) : List String := [head ++ " {"] ++ indent body ++ ["}"]

/-- Whether some constructor of `n` holds nothing of the group. -/
def someWithout (e : Env) (n : Node) : Bool := !n.struct && n.ctors.any fun c => !c.fields.any fun f => relevant e.ns e.keys f.2

/-- The pattern of a constructor that names what holds something of the group, and those names. -/
def pattern (e : Env) (n : Node) (c : Ctor) : M (String × List (String × Slot)) := do
  let named ← (c.fields.filter fun f => relevant e.ns e.keys f.2).mapM fun (f, s) => return (f, ← fresh, s)
  let fs := named.map fun (f, x, _) => s!"{f}: {x}"
  let fs := if named.length < c.fields.length then fs ++ [".."] else fs
  let path := if n.struct then n.path else s!"{n.path}::{c.name}"
  return (s!"{path} \{ {", ".intercalate fs} }", named.map fun (_, x, s) => (x, s))

/-- `body` of what the constructors of `n` hold, of the value `v`. -/
def cases (e : Env) (n : Node) (v : String) (body : String → Slot → M (List String)) : M (List String) := do
  let relevantCtors := n.ctors.filter fun c => c.fields.any fun f => relevant e.ns e.keys f.2
  let arms ← relevantCtors.mapM fun c => do
    let (p, fs) ← pattern e n c
    return (p, ← fs.flatMapM fun (x, s) => body x s)
  match arms with
  | [(p, b)] =>
    if n.struct then return [s!"let {p} = {v};"] ++ b
    if n.ctors.length > 1 then return block s!"if let {p} = {v}" b
    return block s!"match {v}" (block s!"{p} =>" b)
  | arms =>
    return block s!"match {v}" (arms.flatMap (fun (p, b) => block s!"{p} =>" b) ++
      if arms.length < n.ctors.length then ["_ => {}"] else [])

mutual
/-- Takes apart `v`, a value of the slot that is ours. -/
partial def own (e : Env) (v : String) (s : Slot) : M (List String) := do
  match s with
  | .leaf .. => return []
  | .data k =>
    let some n := node? e.ns k | return []
    if e.keys.contains k then
      let line ← push e s v
      return if someWithout e n then block s!"if {v}.has_parts()" [line] else [line]
    cases e n v (own e)
  | .boxed t =>
    let x ← fresh
    return block s!"if let Some({x}) = std::sync::Arc::into_inner({v})" (← own e x t)
  | .option t =>
    let x ← fresh
    return block s!"if let Some({x}) = {v}" (← own e x t)
  | .pair a b =>
    let x ← if relevant e.ns e.keys a then fresh else pure "_"
    let y ← if relevant e.ns e.keys b then fresh else pure "_"
    return [s!"let ({x}, {y}) = {v};"] ++ (← if x == "_" then pure [] else own e x a) ++ (← if y == "_" then pure [] else own e y b)
  | .list _ | .map .. | .vec _ => return [← push e s v]
  | .array t =>
    let x ← fresh; let y ← fresh
    return [s!"let mut {x} = {v};"] ++ block s!"if let Some({y}) = {x}.vec_alone()" [← push e (.vec t) s!"std::mem::take({y})"]
  | .set t =>
    let x ← fresh
    return [s!"let {x} = {v}.tree;"] ++ (← own e x (.map t (.leaf "bool" (some "false"))))

/-- Takes what is ours alone out of `p`, a `&mut` to a value of the slot. -/
partial def take (e : Env) (p : String) (s : Slot) : M (List String) := do
  match s with
  | .leaf .. => return []
  | .data k =>
    let some n := node? e.ns k | return []
    if e.keys.contains k then
      let some (.value h) := e.g.modes.lookup k | return []
      let line ← push e s s!"std::mem::replace({p}, {h})"
      return if someWithout e n then block s!"if {p}.has_parts()" [line] else [line]
    cases e n p (take e)
  | .boxed (.data k) =>
    match e.leaves.lookup k, node? e.ns k with
    | some leaf, some n =>
      let x ← fresh; let y ← fresh
      return block s!"if std::sync::Arc::get_mut({p}).is_some_and(|x| x.has_parts())"
        ([s!"let {x} = {leaf}.get_or_insert_with(|| {n.path}::leaf({p})).clone();"] ++
          block s!"if let Some({y}) = std::sync::Arc::into_inner(std::mem::replace({p}, {x}))" [← push e (.data k) y])
    | _, _ => takeBoxed e p (.data k)
  | .boxed t => takeBoxed e p t
  | .option t =>
    -- (what is taken out is ours: nothing but `None` has to be left behind)
    let x ← fresh
    return block s!"if let Some({x}) = {p}.take()" (← own e x t)
  | .pair a b =>
    let x ← if relevant e.ns e.keys a then fresh else pure "_"
    let y ← if relevant e.ns e.keys b then fresh else pure "_"
    return [s!"let ({x}, {y}) = {p};"] ++ (← if x == "_" then pure [] else take e x a) ++ (← if y == "_" then pure [] else take e y b)
  | .list _ | .map .. => return block s!"if {p}.alone()" [← push e s s!"std::mem::take({p})"]
  | .array t =>
    let x ← fresh
    return block s!"if let Some({x}) = {p}.vec_alone() && !{x}.is_empty()" [← push e (.vec t) s!"std::mem::take({x})"]
  | .vec _ => return block s!"if !{p}.is_empty()" [← push e s s!"std::mem::take({p})"]
  | .set t =>
    let x ← fresh
    return [s!"let {x} = &mut {p}.tree;"] ++ (← take e x (.map t (.leaf "bool" (some "false"))))
partial def takeBoxed (e : Env) (p : String) (t : Slot) : M (List String) := do
  let x ← fresh
  return block s!"if let Some({x}) = std::sync::Arc::get_mut({p})" (← take e x t)
end

/-- What is done with a part of kind `i`. -/
def arm (e : Env) (i : Nat) (s : Slot) (leafArgs : String) : M (List String) := do
  let here := s!"{e.parts}::P{i}"
  match s with
  | .data _ => return [s!"{here}(mut x) => x.take_apart(parts{leafArgs}),"]
  | .list t =>
    let y ← fresh
    return block s!"{here}(mut x) =>" (block s!"if let Some({y}) = x.pop_alone()" ([← push e s "x"] ++ (← own e y t)))
  | .vec t =>
    let y ← fresh
    return block s!"{here}(mut x) =>" (block s!"if let Some({y}) = x.pop()" ([← push e s "x"] ++ (← own e y t)))
  | .map k v =>
    let value ← if relevant e.ns e.keys v then own e "n.val" v else pure []
    let key ← if relevant e.ns e.keys k then own e "n.key" k else pure []
    return block s!"{here}(x) =>" (block "if let Some(n) = x.into_node()" ([← push e s "n.left", ← push e s "n.right"] ++ value ++ key))
  -- (there are no other kinds)
  | _ => return [s!"{here}(_) => \{}"]

/-- The arms of every kind; taking one apart can find another. -/
partial def arms (e : Env) (leafArgs : String) (i : Nat) : M (List String) := do
  let some (_, s) := (← get).kinds[i]? | return []
  return (← arm e i s leafArgs) ++ (← arms e leafArgs (i + 1))

def allowed : String := "#[allow(clippy::collapsible_if, clippy::collapsible_match, clippy::large_enum_variant)]"

/-- The items of a group, whose parts are the enum `parts`. -/
def items (ns : List Node) (g : Group) (parts : String) : List (List String) := Id.run do
  let some first := g.members.head? | return []
  let keys := g.members.map (·.key)
  let leafModes := g.members.filter fun n => match g.modes.lookup n.key with | some (.leaf _) => true | _ => false
  let leaves := leafModes.zipIdx.map fun (n, i) => (n.key, s!"leaf{i}")
  let e : Env := { ns, g, keys, parts, leaves }
  let generics := first.generics
  let leafParams := "".intercalate (leafModes.zipIdx.map fun (n, i) => s!", leaf{i}: &mut Option<std::sync::Arc<{n.key}>>")
  let leafArgs := "".intercalate (leafModes.zipIdx.map fun (_, i) => s!", leaf{i}")
  let leafRefs := "".intercalate (leafModes.zipIdx.map fun (_, i) => s!", &mut leaf{i}")
  let signature := s!"fn take_apart(&mut self, parts: &mut Vec<{parts}{generics}>{leafParams})"
  let act : M (List (List String)) := do
    let members ← g.members.mapM fun n => do
      let body ← cases e n "self" (take e)
      let has := if !someWithout e n then [] else
        let pats := (n.ctors.filter fun c => c.fields.any fun f => relevant ns keys f.2).map fun c => s!"{n.path}::{c.name} \{ .. }"
        block "fn has_parts(&self) -> bool" [s!"matches!(self, {" | ".intercalate pats})"]
      let leaf := match g.modes.lookup n.key with
        | some (.leaf down) => block s!"fn leaf(mut from: &std::sync::Arc<{n.key}>) -> std::sync::Arc<{n.key}>"
            (block "loop" (block "match from.as_ref()" ((down.map fun (c, f) => s!"{n.path}::{c} \{ {f}: x, .. } => from = x,") ++ ["_ => return from.clone(),"])))
        | _ => []
      let inherent := block s!"impl{n.generics} {n.key}" (has ++ leaf ++ block signature body)
      let early := if someWithout e n then block "if !self.has_parts()" ["return;"] else []
      let drop := block s!"impl{n.generics} Drop for {n.key}" (block "fn drop(&mut self)"
        (early ++ (leafModes.zipIdx.map fun (_, i) => s!"let mut leaf{i} = None;") ++
          ["let mut parts = Vec::new();", s!"self.take_apart(&mut parts{leafRefs});"] ++
          block "while let Some(part) = parts.pop()" [s!"part.take_apart(&mut parts{leafRefs});"]))
      -- each member is a kind of part: it is pushed wherever it is found
      return [allowed :: inherent, drop]
    let arms ← arms e leafArgs 0
    let kinds := (← get).kinds
    let enum := ["// Freeing does not nest: what a value has inside of it is taken apart in a loop.", allowed] ++
      block s!"enum {parts}{generics}" (kinds.zipIdx.map fun ((t, _), i) => s!"P{i}({t}),")
    let partsImpl := allowed :: block s!"impl{generics} {parts}{generics}"
      (block s!"fn take_apart(self, parts: &mut Vec<{parts}{generics}>{leafParams})" (block "match self" arms))
    return [enum, partsImpl] ++ members.flatten
  return (act.run' {})

/-- A name for the parts of a group that no type has. -/
def partsName (taken : List String) (base : String) : String :=
  if !taken.contains base then base else
  (((List.range (taken.length + 1)).map fun i => s!"{base}{i + 2}").find? (!taken.contains ·)).getD base

/-- The items that free the values of the file's types without nesting. -/
def blocks (ns : List Node) : List (List String) :=
  ((groups ns).foldl (init := (ns.map (·.path), ([] : List (List String)))) fun (taken, out) ms =>
    let g := group ns ms
    match ms.head? with
    | some first =>
      if !g.ok || !first.here then (taken, out) else
      let parts := partsName taken ((if first.path.endsWith "_" then (first.path.dropEnd 1).toString else first.path) ++ "Parts")
      (parts :: taken, out ++ items ns g parts)
    | none => (taken, out)).2

/-- The types whose freeing nests: those on a cycle with nothing to leave behind. -/
def nesting (ns : List Node) : List String :=
  (groups ns).flatMap fun ms => if (group ns ms).ok then [] else ms.map (·.key)

end Leanto.Backend.Rust.Free
