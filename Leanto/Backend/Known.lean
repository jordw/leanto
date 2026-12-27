import Leanto.Backend.Data
import Leanto.Backend.Table
import Leanto.Verification.JSDepth
/-!
# What is known where an expression is

For every language whose tree is written from the proved one (Leanto/Verification/JS.lean): the type of an expression, and which
constructors the values at paths are known to have, after the tests that led there. `norm` keeps what an expression means, and
what `says` says is so.
-/
namespace Leanto.Backend.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)

variable {β : Type}
/-! ## Names and types -/

/-- What names are, and what is known where an expression is. -/
structure Cx (β : Type) where
  types : Table Data
  sigs : Table (List Ty × Ty)
  /-- the functions' names, and those of fields and constructors -/
  fns : Table String
  field : String → String
  variant : String → String
  /-- the name of a constructor of a type whose constructors hold nothing -/
  word : String → String := id
  /-- `x`, or `x2`, …: one that isn't in the list -/
  free : List String → String → String
  /-- the variables: in the tree, in the language, and their types -/
  vars : List (String × String × Ty) := []
  /-- the names in use -/
  taken : List String := []
  /-- variables that have no value yet -/
  unset : List String := []
  /-- the type and the constructor of the value at a path, and what the language's code calls it, or its fields, there -/
  facts : List (List String × Ty × String × Option β) := []
  /-- constructors that the value at a path hasn't, which is of that type -/
  nots : List (List String × Ty × String) := []

/-- `x.f.g`, the last first. -/
def key : JE → Option (List String)
  | .var x => some [x]
  | .mem e f => (key e).map (f :: ·)
  | .idx e i => (key e).map (toString i :: ·)
  | _ => none

/-- `x` is declared; one that will be, when it has its value, is in `unset` alone. -/
def Cx.has (c : Cx β) (x : String) : Bool := (c.vars.lookup x).isSome || c.unset.contains x
def Cx.data (c : Cx β) : Ty → Option Data | .data l => c.types.lookup l | _ => none
/-- The constructor that the value at `e`, of type `t`, is known to have. -/
def Cx.known (c : Cx β) (t : Ty) (d : Data) (e : JE) : Option (String × Option β) := do
  let k ← key e
  match c.facts.find? fun f => decide (f.1 = k ∧ f.2.1 = t) with
  | some f => some f.2.2
  | none => match d.ctors.filter fun (n, _) => !c.nots.any fun f => decide (f = (k, t, n)) with
    | [(n, _)] => some (n, none)
    | _ => none
/-- The type of the value at `e`, whose type is `t`: of an option that is `null` or the value itself, the value's, where it isn't `null`. -/
def Cx.narrow (c : Cx β) (e : JE) (t : Ty) : Ty := match c.data t with
  | some d => match d.shape, d.ctors with
    | .opt, [_, (k, [(_, u)])] => match c.known t d e with | some (k', _) => if k' = k then u else t | none => t
    | _, _ => t
  | none => t
def listOf (t : Ty) : Ty := .data ("List<" ++ t.key ++ ">")
/-- What a list holds. -/
def elemOf (c : Cx β) (t : Ty) : Option Ty := do
  let d ← c.data t
  if d.kind == .list || d.kind == .chars then match d.ctors with | [_, (_, (_, t) :: _)] => some t | _ => none else none
def arrOf : Ty → Option Ty | .arr t => some t | _ => none

/-- What `e` being `b` says of constructors: those that values have, and have not. -/
def says (b : Bool) : JE → List (JE × String) × List (JE × String)
  | .not e => says (!b) e
  | .eqs (.mem e "tag") s => if b then ([(e, s)], []) else ([], [(e, s)])
  | .and x y => if b then ((says b x).1 ++ (says b y).1, (says b x).2 ++ (says b y).2) else ([], [])
  | .or x y => if b then ([], []) else ((says b x).1 ++ (says b y).1, (says b x).2 ++ (says b y).2)
  | _ => ([], [])
/-- `x` has a new value. -/
def Cx.forget (c : Cx β) (x : String) : Cx β :=
  let other (k : List String) : Bool := k.getLast? != some x
  { c with unset := c.unset.filter (· != x), facts := c.facts.filter (other ·.1), nots := c.nots.filter (other ·.1) }

/-- The type of `e`, if it is known without knowing what it is for. -/
def ty (c : Cx β) (e : JE) : Option Ty :=
  match e with
  | .var x => (c.vars.lookup x).map fun y => c.narrow (.var x) y.2
  | .big _ nat => some (if nat then .nat else .int)
  | .num .. => some .char
  | .mem e f => do
    let t ← ty c e
    let d ← c.data t
    let ts : List (String × List (String × Ty)) := match c.known t d e with | some (k, _) => d.ctors.filter (·.1 == k) | none => d.ctors
    match ts.filterMap fun (_, fs) => fs.lookup f with
    | t :: r => if r.all (· == t) then some (c.narrow (.mem e f) t) else none
    | [] => none
  | .idx e i => do match (← c.data (← ty c e)).ctors with | [(_, fs)] => (fs[i]?).map fun f => c.narrow (.idx e i) f.2 | _ => none
  | .call f _ => (c.sigs.lookup f).map (·.2)
  | .host f _ _ => do some (← ty c f).uncurry.2
  | .bool _ | .not _ | .and .. | .or .. | .isNull _ | .eqs .. | .ncmp .. => some boolTy
  | .cond _ a b => match ty c a with | some t => some t | none => ty c b
  | .spread e _ _ => ty c e
  | .str _ | .obj .. | .arr _ | .null => none
  | .prim o es => match o with
    | .natAdd | .natSub | .natMul | .natDiv | .natMod | .intToNat | .uToNat _ | .charToNat | .arrSize => some .nat
    | .intAdd | .intSub | .intMul | .intDiv | .intMod | .intOfNat => some .int
    | .uOfNat w | .uAdd w | .uSub w | .uMul w | .uXor w | .uShr w => some (.u w)
    | .strAppend | .strOfChars | .natRepr => some .str
    | .strChars => some (listOf .char)
    | .charOfNat => some .char
    | .arrEmpty t => some (.arr t)
    | .arrGet => match es with | a :: _ => (ty c a).bind arrOf | [] => none
    | .arrSet | .arrPush | .arrAppend | .arrSlice | .listRevAppend => match es with | a :: _ => ty c a | [] => none
    | .arrOfList => match es with | a :: _ => (ty c a).bind (elemOf c) |>.map .arr | [] => none
    | .arrToList => match es with | a :: _ => (ty c a).bind arrOf |>.map listOf | [] => none
    | .natLt | .natLe | .natEq | .intLt | .intLe | .intEq | .strEq | .strLt => some boolTy

/-- What `e` is written for says its type, or that of what it is made of. -/
def loose : JE → Bool
  | .str _ | .obj .. | .arr _ | .null | .cond .. | .spread .. => true
  | .prim o _ => match o with
    | .arrSet | .arrPush | .arrOfList | .arrToList | .arrAppend | .arrSlice | .listRevAppend => true
    | _ => false
  | _ => false

/-- Whether a test for constructor `s` says something of a value of type `t`: of an option that is the value itself, only the test for
`null` does (another is of the value's own constructors). -/
def Cx.telling (c : Cx β) (t : Ty) (s : String) : Bool := match c.data t with
  | some d => d.shape != .opt || decide (d.ctors.head?.map (·.1) = some s) | none => true
def Cx.learn' (c : Cx β) (b : Bool) (e : JE) : Cx β :=
  let at' (p : JE × String) : Option (List String × Ty × String) := do
    let k ← key p.1; let t ← ty c p.1; if c.telling t p.2 then some (k, t, p.2) else none
  { c with facts := (says b e).1.filterMap (fun p => (at' p).map fun f => (f.1, f.2.1, f.2.2, none)) ++ c.facts
           nots := (says b e).2.filterMap at' ++ c.nots }
/-- `e` with the test for an empty option as the test for its constructor, and without tests of literals. -/
def norm (c : Cx β) (e : JE) : JE := match e with
  | .isNull e => match key e, (ty c e).bind c.data with
    | some _, some d => match d.kind, d.ctors with | .opt, (n, _) :: _ => .eqs (.mem e "tag") n | _, _ => .isNull e
    | _, _ => .isNull e
  | .ncmp o (.num a _) (.num b _) => .bool (o.run a b)
  | .not e => match norm c e with | .bool b => .bool (!b) | .not e => e | e => .not e
  | .and a b => match norm c a, norm c b with
    | .bool true, _ => b | _, .bool true => a | .bool false, _ => .bool false | _, _ => .and a b
  | .or a b => match norm c a, norm c b with
    | .bool false, _ => b | _, .bool false => a | .bool true, _ => .bool true | _, _ => .or a b
  | e => e
/-- What is known where `e` is `b`. -/
def Cx.learn (c : Cx β) (b : Bool) (e : JE) : Cx β := match e with
  | .and x y => if b then (c.learn true x).learn true y else c
  | .or x y => if b then c else (c.learn false x).learn false y
  | .not e => c.learn (!b) e
  | e => c.learn' b (norm c e)

theorem learn_rest : ∀ {e : JE} {c : Cx β} {b}, (c.learn b e).vars = c.vars ∧ (c.learn b e).taken = c.taken ∧ (c.learn b e).unset = c.unset
  | .and x y, c, b => by
    simp only [Cx.learn]; split
    · obtain ⟨a1, a2, a3⟩ := learn_rest (e := y) (c := c.learn true x) (b := true); obtain ⟨b1, b2, b3⟩ := learn_rest (e := x) (c := c) (b := true)
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
    · exact ⟨rfl, rfl, rfl⟩
  | .or x y, c, b => by
    simp only [Cx.learn]; split
    · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨a1, a2, a3⟩ := learn_rest (e := y) (c := c.learn false x) (b := false); obtain ⟨b1, b2, b3⟩ := learn_rest (e := x) (c := c) (b := false)
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
  | .not e, c, b => by simp only [Cx.learn]; exact learn_rest (e := e)
  | .var _, _, _ | .big .., _, _ | .num .., _, _ | .str _, _, _ | .bool _, _, _ | .null, _, _ | .obj .., _, _
  | .arr _, _, _ | .spread .., _, _ | .mem .., _, _ | .idx .., _, _ | .cond .., _, _ | .call .., _, _
  | .prim .., _, _ | .host .., _, _ | .isNull _, _, _ | .ncmp .., _, _ | .eqs .., _, _ => ⟨rfl, rfl, rfl⟩

/-- The values of which that says something. -/
def told (c : Cx β) (b : Bool) (e : JE) : List JE := match e with
  | .and x y => if b then told c b x ++ told c b y else []
  | .or x y => if b then [] else told c b x ++ told c b y
  | .not e => told c (!b) e
  | e => ((says b (norm c e)).1 ++ (says b (norm c e)).2).map (·.1)

/-- What `ty` says of a field. -/
theorem ty_mem_narrow {c : Cx β} {e : JE} {t : Ty} {d : Data} {f u} (h : ty c (.mem e f) = some u) (ht : ty c e = some t) (hd : c.data t = some d) :
    ∃ u0, u = c.narrow (.mem e f) u0 ∧ (∃ k fs, (k, fs) ∈ d.ctors ∧ fs.lookup f = some u0 ∧ ∀ k0 ns, c.known t d e = some (k0, ns) → k = k0) ∧
    (c.known t d e = none → ∀ k fs u', (k, fs) ∈ d.ctors → fs.lookup f = some u' → u' = u0) := by
  rw [ty.eq_def] at h
  simp only [ht, hd, Option.bind_eq_bind, Option.bind_some] at h
  split at h <;> try cases h
  rename_i u0 us hu
  split at h <;> cases h
  rename_i hall
  refine ⟨u0, rfl, ?_⟩
  have hm : u0 ∈ (u0 :: us) := .head _
  rw [← hu] at hm
  simp only [List.mem_filterMap] at hm
  obtain ⟨⟨k, fs⟩, hm, hf⟩ := hm
  cases hk : c.known t d e with
  | none =>
    rw [hk] at hm hu
    refine ⟨⟨k, fs, hm, hf, nofun⟩, fun _ k' fs' u' hm' hf' => ?_⟩
    have : u' ∈ (u0 :: us) := by rw [← hu]; exact List.mem_filterMap.2 ⟨_, hm', hf'⟩
    rcases List.mem_cons.1 this with rfl | h
    · rfl
    · simpa using List.all_eq_true.1 hall _ h
  | some kn =>
    obtain ⟨k0, ns⟩ := kn
    rw [hk] at hm
    simp only [List.mem_filter, beq_iff_eq] at hm
    exact ⟨⟨k, fs, hm.1, hf, fun k1 _ e => by cases e; exact hm.2⟩, nofun⟩

/-- Where no option is the value itself, a value's type is known without its constructor. -/
theorem narrow_eq {c : Cx β} (hn : ∀ t d, c.data t = some d → d.shape ≠ .opt) (e t) : c.narrow e t = t := by
  unfold Cx.narrow; split
  · rename_i d hd; split
    · rename_i h _; exact absurd h (hn _ _ hd)
    · rfl
  · rfl
theorem ty_mem {c : Cx β} {e : JE} {t : Ty} {d : Data} {f u} (hn : ∀ t d, c.data t = some d → d.shape ≠ .opt) (h : ty c (.mem e f) = some u) (ht : ty c e = some t) (hd : c.data t = some d) :
    (∃ k fs, (k, fs) ∈ d.ctors ∧ fs.lookup f = some u ∧ ∀ k0 ns, c.known t d e = some (k0, ns) → k = k0) ∧
    (c.known t d e = none → ∀ k fs u', (k, fs) ∈ d.ctors → fs.lookup f = some u' → u' = u) := by
  obtain ⟨u0, rfl, h⟩ := ty_mem_narrow h ht hd
  rwa [narrow_eq hn]

/-! ## Which statements leave, and what they give values to -/

mutual
/-- `b` always returns, or goes round the loop. -/
def leaves (b : List JS) : Bool :=
  match b with
  | [] => false
  | s :: ss => leavesS s || leaves ss
def leavesS (s : JS) : Bool :=
  match s with
  | .ret _ | .cont => true
  | .ifS _ a b => leaves a && leaves b
  | .switch _ cs d => leavesC cs && leaves d
  | .block b => leaves b
  | _ => false
def leavesC (cs : List (String × List JS)) : Bool :=
  match cs with
  | [] => true
  | (_, b) :: cs => leaves b && leavesC cs
end
mutual
/-- The variables that statements give new values. -/
def sets : List JS → List String
  | [] => []
  | s :: ss => sets1 s ++ sets ss
def sets1 : JS → List String
  | .set x _ => [x]
  | .block b => sets b
  | .ifS _ a b => sets a ++ sets b
  | .switch _ cs d => setsC cs ++ sets d
  | _ => []
def setsC : List (String × List JS) → List String | [] => [] | (_, b) :: cs => sets b ++ setsC cs
end
mutual
/-- Whether every way through the statements ends by giving `x` its value, or leaves. -/
def giving (x : String) : List JS → Bool
  | [] => false
  | [s] => giving1 x s
  | s :: ss => !(sets1 s).contains x && giving x ss
def giving1 (x : String) : JS → Bool
  | .set y _ => x == y
  | .ret _ | .cont => true
  | .block b => giving x b
  | .ifS _ a b => giving x a && giving x b
  | .switch _ cs d => givingC x cs && giving x d
  | _ => false
def givingC (x : String) : List (String × List JS) → Bool | [] => true | (_, b) :: cs => giving x b && givingC x cs
end
/-- `x` declared, and the name it gets. -/
def Cx.declare (c : Cx β) (x : String) (t : Ty) : Cx β × String :=
  let y := c.free c.taken x
  ({ c.forget x with vars := (x, y, t) :: c.vars, taken := y :: c.taken }, y)
/-- What is known after `s`: every way through it gives some variables their values. -/
def Cx.past (c : Cx β) (s : JS) : Cx β :=
  let other (k : List String) : Bool := !(sets1 s).any fun x => k.getLast? == some x
  { c with unset := c.unset.filter (fun x => !(giving1 x s && (c.vars.lookup x).isSome)), facts := c.facts.filter (other ·.1), nots := c.nots.filter (other ·.1) }

/-! ## Constructors -/

instance : LawfulBEq Kind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by cases a <;> decide
instance : DecidableEq Kind := fun a b => decidable_of_iff ((a == b) = true) beq_iff_eq

/-- Held as its fields, with or without a constructor's name. -/
def plain (d : Data) : Prop := d.kind ≠ .opt ∧ d.kind ≠ .list ∧ d.kind ≠ .map

/-- `w` is of constructor `k` of `d`. -/
def Is (d : Data) (k : String) (w : J) : Prop :=
  if d.kind = .opt then (w = .null ↔ d.ctors.head?.map (·.1) = some k) else ∃ o, w = .obj o ∧ o.lookup "tag" = some (.str k)
/-- Types whose values tell their constructors apart so. -/
def tagged (d : Data) : Prop := d.kind = .opt ∨ plain d ∧ d.shape = .union

/-! ## Paths -/

def part (f : String) : J → Option J
  | .obj o => o.lookup f | .arr xs => f.toNat?.bind (xs[·]?) | _ => none
/-- The value at a path of `key`. -/
def look (ρ : JEnv) : List String → Option J
  | [] => none | [x] => ρ.lookup x | f :: p => (look ρ p).bind (part f)
theorem look_cons {ρ f p} (h : p ≠ []) : look ρ (f :: p) = (look ρ p).bind (part f) := by
  cases p with | nil => exact absurd rfl h | cons => rfl
theorem to_nat (i : Nat) : (toString i).toNat? = some i := Nat.toNat?_repr i
theorem key_look [Lang] [JHost] {K : Calls} {ρ : JEnv} : ∀ {e : JE} {w p}, DEv K ρ e w → key e = some p → p ≠ [] ∧ look ρ p = some w
  | .var x, _, _, h, e => by cases h with | var h => cases e; exact ⟨nofun, h⟩
  | .mem e f, _, _, h, k => by
    cases h with | mem h hf =>
    simp only [key, Option.map_eq_some_iff] at k
    obtain ⟨q, k, rfl⟩ := k
    obtain ⟨hn, hq⟩ := key_look h k
    exact ⟨nofun, by rw [look_cons hn, hq]; exact hf⟩
  | .idx e i, _, _, h, k => by
    cases h with | idx h hf =>
    simp only [key, Option.map_eq_some_iff] at k
    obtain ⟨q, k, rfl⟩ := k
    obtain ⟨hn, hq⟩ := key_look h k
    exact ⟨nofun, by rw [look_cons hn, hq]; simp only [Option.bind_some, part, to_nat]; exact hf⟩
theorem look_set {ρ : JEnv} {x w} : ∀ {p : List String}, p.getLast? ≠ some x → look (ρ.set x w) p = look ρ p
  | [], _ => rfl
  | [y], h => by
    simp at h
    show (ρ.set x w).lookup y = ρ.lookup y
    induction ρ with
    | nil => rfl
    | cons q ρ ih =>
      obtain ⟨z, v⟩ := q
      unfold JEnv.set; split
      · rename_i e; subst e; simp only [List.lookup, beq_eq_false_iff_ne.2 h]
      · simp only [List.lookup, ih]
  | f :: g :: p, h => by
    rw [look_cons (p := g :: p) (by simp), look_cons (p := g :: p) (by simp), look_set (p := g :: p) (by rwa [List.getLast?_cons_cons] at h)]
theorem look_new {ρ : JEnv} {x w} : ∀ {p : List String}, p.getLast? ≠ some x → look ((x, w) :: ρ) p = look ρ p
  | [], _ => rfl
  | [y], h => by
    simp at h
    show List.lookup y ((x, w) :: ρ) = ρ.lookup y
    simp only [List.lookup, beq_eq_false_iff_ne.2 h]
  | f :: g :: p, h => by
    rw [look_cons (p := g :: p) (by simp), look_cons (p := g :: p) (by simp), look_new (p := g :: p) (by rwa [List.getLast?_cons_cons] at h)]

/-! ## Variables -/

theorem lookup_mem {α} : ∀ {l : List (String × α)} {k a}, l.lookup k = some a → (k, a) ∈ l
  | (k', b) :: l, k, a, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (lookup_mem h)
theorem lookup_of_mem {α} : ∀ {l : List (String × α)} {k a}, (l.map (·.1)).Nodup → (k, a) ∈ l → l.lookup k = some a
  | (k', b) :: l, k, a, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with e | hm
    · cases e; simp [List.lookup]
    · have : (k == k') = false := by
        simp only [beq_eq_false_iff_ne]; rintro rfl; exact hn.1 (List.mem_map.2 ⟨(k, a), hm, rfl⟩)
      simp only [List.lookup, this]; exact lookup_of_mem hn.2 hm
theorem lookup_append {α} {a b : List (String × α)} {x} : (a ++ b).lookup x = (a.lookup x).or (b.lookup x) := by
  induction a with
  | nil => rfl
  | cons p a ih => simp only [List.cons_append, List.lookup]; split <;> simp [ih]

section
variable {ρ ρ' : JEnv} {x : String} {w : J}
theorem in_vnames {α} {ρ : List (String × α)} {x} : x ∈ ρ.map (·.1) ↔ (ρ.lookup x).isSome := by
  constructor
  · intro h
    cases e : ρ.lookup x with
    | some => rfl
    | none =>
      rw [List.lookup_eq_none_iff] at e
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      have := e p hp; simp at this
  · intro h; obtain ⟨v, h⟩ := Option.isSome_iff_exists.1 h; exact List.mem_map_of_mem (f := (·.1)) (lookup_mem h)
theorem look_none {α} {ρ : List (String × α)} {x} (h : x ∉ ρ.map (·.1)) : ρ.lookup x = none := by
  cases e : ρ.lookup x with | none => rfl | some => exact absurd (in_vnames.2 (by simp [e])) h
theorem look_cons_ne {α} {ρ : List (String × α)} {x z : String} {a} (h : z ≠ x) : List.lookup z ((x, a) :: ρ) = ρ.lookup z := by
  simp only [List.lookup, beq_eq_false_iff_ne.2 h]
theorem look_cons_eq {α} {ρ : List (String × α)} {x : String} {a} : List.lookup x ((x, a) :: ρ) = some a := by simp [List.lookup]
theorem look_app {α} {a b : List (String × α)} {z} (h : z ∉ a.map (·.1)) : (a ++ b).lookup z = b.lookup z := by
  rw [lookup_append, look_none h]; rfl
theorem jset_look {z} : ∀ {ρ : JEnv}, (ρ.set x w).lookup z = if z = x then (ρ.lookup x).map (fun _ => w) else ρ.lookup z
  | [] => by simp [JEnv.set]
  | (a, b) :: ρ => by
    have ih := jset_look (z := z) (ρ := ρ)
    unfold JEnv.set; split
    · rename_i e; subst e; by_cases hz : z = x
      · subst hz; simp [List.lookup]
      · rw [look_cons_ne hz, look_cons_ne hz, ite_eq_right hz]
    · rename_i e
      by_cases hz : z = a
      · subst hz; rw [look_cons_eq, look_cons_eq, ite_eq_right (Ne.symm e)]
      · rw [look_cons_ne hz, look_cons_ne hz, look_cons_ne e, ih]
theorem jset_names : ∀ {ρ : JEnv}, (ρ.set x w).map (·.1) = ρ.map (·.1)
  | [] => rfl
  | (a, b) :: ρ => by unfold JEnv.set; split; · rename_i e; subst e; rfl
                      · simp only [List.map_cons, jset_names]
theorem look_root (h : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z) : ∀ {p : List String}, p.getLast? ≠ some x → look ρ' p = look ρ p
  | [], _ => rfl
  | [z], hp => h z (by simpa using hp)
  | f :: g :: p, hp => by
    rw [look_cons (p := g :: p) (by simp), look_cons (p := g :: p) (by simp), look_root h (p := g :: p) (by rwa [List.getLast?_cons_cons] at hp)]
theorem look_roots {S : String → Prop} (h : ∀ z, ¬ S z → ρ'.lookup z = ρ.lookup z) : ∀ {p : List String}, (∀ x, p.getLast? = some x → ¬ S x) → look ρ' p = look ρ p
  | [], _ => rfl
  | [z], hp => h z (hp z rfl)
  | f :: g :: p, hp => by
    rw [look_cons (p := g :: p) (by simp), look_cons (p := g :: p) (by simp), look_roots h (p := g :: p) (by rwa [List.getLast?_cons_cons] at hp)]
/-- What is left where a block ends, of one that began in `ρ`. -/
theorem jpop {ρ1 : JEnv} (h : ∃ E, ρ1.map (·.1) = E ++ ρ.map (·.1)) (hn : (ρ1.map (·.1)).Nodup) :
    (Verification.pop ρ ρ1).map (·.1) = ρ.map (·.1) ∧ ((Verification.pop ρ ρ1).map (·.1)).Nodup ∧ ∀ z ∈ ρ.map (·.1), (Verification.pop ρ ρ1).lookup z = ρ1.lookup z := by
  obtain ⟨E, h⟩ := h
  have hl := congrArg List.length h; simp only [List.length_append, List.length_map] at hl
  have e1 : (Verification.pop ρ ρ1).map (·.1) = ρ.map (·.1) := by
    simp only [Verification.pop, List.map_drop]; rw [h, show ρ1.length - ρ.length = E.length by omega, List.drop_left]
  have e2 : ρ1 = ρ1.take (ρ1.length - ρ.length) ++ Verification.pop ρ ρ1 := (List.take_append_drop _ _).symm
  refine ⟨e1, ?_, fun z hz => ?_⟩
  · rw [e2, List.map_append] at hn; exact (List.nodup_append.1 hn).2.1
  · have hz' := hn
    rw [e2, List.map_append, e1] at hz'
    have : z ∉ (ρ1.take (ρ1.length - ρ.length)).map (·.1) := fun h => (List.nodup_append.1 hz').2.2 z h z hz rfl
    conv => rhs; rw [e2]
    rw [look_app this]
end

/-! ## What is so -/

/-- What the proofs ask of values: `T t w` says that `w` is one of type `t`. One with a tag is of a type that has them, and a value has one of
its type's constructors, and only that. -/
structure Kinds (data : Ty → Option Data) (T : Ty → J → Prop) : Prop where
  tag : ∀ {t w d o s}, T t w → data t = some d → w = .obj o → o.lookup "tag" = some s →
    (plain d ∧ d.shape = .union) ∨ d.shape = .opt ∧ d.kind = .opt ∧ ∀ k, s = .str k → d.ctors.head?.map (·.1) ≠ some k
  one : ∀ {t w d}, T t w → data t = some d → tagged d → ∃ k ∈ d.ctors.map (·.1), Is d k w ∧ ∀ k' ∈ d.ctors.map (·.1), Is d k' w → k' = k
/-- What a `Cx` says of the constructors of values is so. -/
structure Knows (T : Ty → J → Prop) (c : Cx β) (ρ : JEnv) : Prop where
  facts : ∀ p t k ns, (p, t, k, ns) ∈ c.facts → ∀ w d, look ρ p = some w → c.data t = some d → T t w → Is d k w
  nots : ∀ p t k, (p, t, k) ∈ c.nots → ∀ w d, look ρ p = some w → c.data t = some d → T t w → ¬ Is d k w

section
variable [Lang] [JHost]
omit [Lang] [JHost] in
theorem null_iff {w : J} : w.isNull = true ↔ w = .null := by cases w <;> simp [J.isNull]
/-- `e`, a test whether constructor `s` made `e0`, gives `b`. -/
inductive Tests [JHost] (K : Calls) (c : Cx β) (ρ : JEnv) (e0 : JE) (s : String) : Bool → Prop where
  | tag {b} : DEv K ρ (.eqs (.mem e0 "tag") s) (.bool b) → Tests K c ρ e0 s b
  | opt {t d w} : ty c e0 = some t → c.data t = some d → d.kind = .opt → d.ctors.head?.map (·.1) = some s → DEv K ρ e0 w → Tests K c ρ e0 s w.isNull
/-- `e` gives `w`; of an option a test of its constructor does too, which only this tree has. -/
def Means [JHost] (K : Calls) (c : Cx β) (ρ : JEnv) (e : JE) (w : J) : Prop :=
  DEv K ρ e w ∨ (∃ e0 s b, e = .eqs (.mem e0 "tag") s ∧ Tests K c ρ e0 s b ∧ w = .bool b) ∨
    ∃ e0 s b, e = .not (.eqs (.mem e0 "tag") s) ∧ Tests K c ρ e0 s b ∧ w = .bool !b


variable {T : Ty → J → Prop} {K : Calls} {c : Cx β} {ρ : JEnv} {t : Ty} {d : Data} {e : JE} {w : J}

/-- What is known of a value's constructor is so. -/
theorem Knows.known (hs : Knows T c ρ) (hT : Kinds c.data T) (hd : c.data t = some d) (ht : tagged d) (h : T t w) (he : DEv K ρ e w) {k ns}
    (hk : c.known t d e = some (k, ns)) : Is d k w := by
  simp only [Cx.known, Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
  obtain ⟨p, hp, hk⟩ := hk
  have hl := (key_look he hp).2
  split at hk
  · rename_i f hf
    have hm := List.mem_of_find?_eq_some hf
    have e' := List.find?_some hf
    obtain ⟨q, t', k', ns'⟩ := f
    cases hk
    simp at e'; obtain ⟨rfl, rfl⟩ := e'
    exact hs.facts _ _ _ _ hm _ _ hl hd h
  · split at hk <;> cases hk
    rename_i hf
    obtain ⟨k', hk', hi, _⟩ := hT.one h hd ht
    obtain ⟨⟨k', fs⟩, hm, rfl⟩ := List.mem_map.1 hk'
    have : (k', fs) ∈ d.ctors.filter fun (n, _) => !c.nots.any fun f => decide (f = (p, t, n)) := by
      refine List.mem_filter.2 ⟨hm, ?_⟩
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      rintro f hf rfl
      exact hs.nots _ _ _ hf _ _ hl hd h hi
    rw [hf] at this
    simp only [List.mem_singleton, Prod.mk.injEq] at this
    exact this.1 ▸ hi

/-- What a test says of the value that it tests. -/
theorem Kinds.tests (hT : Kinds c.data T) {e0 s b} (h : Tests K c ρ e0 s b) :
    ∃ w, DEv K ρ e0 w ∧ ∀ t d, c.data t = some d → T t w → (∀ t', ty c e0 = some t' → t' = t) → (d.shape = .opt → d.ctors.head?.map (·.1) = some s) →
      tagged d ∧ (b = true ↔ Is d s w) := by
  cases h with
  | tag h =>
    generalize hj : J.bool b = j at h
    cases h with | eqs h => cases h with | mem h ho =>
    cases hj
    refine ⟨_, h, fun t d hd hv _ hs => ?_⟩
    rcases hT.tag hv hd rfl ho with hu | ⟨h1, h2, h3⟩
    case inr =>
      refine ⟨.inl h2, ?_⟩
      rw [Is, ite_eq_left h2, hs h1, decide_eq_true_eq]
      exact ⟨fun e => absurd (hs h1) (h3 _ (by rw [e])), fun h => by cases h.2 rfl⟩
    refine ⟨.inr hu, ?_⟩
    rw [Is, ite_eq_right hu.1.1, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨_, rfl, ho⟩
    · rintro ⟨_, e, h⟩; cases e; rw [ho] at h; cases h; rfl
  | opt h1 h2 h3 h4 h5 =>
    refine ⟨_, h5, fun t d hd hv ht _ => ?_⟩
    have := ht _ h1; subst this
    rw [hd] at h2; cases h2
    refine ⟨.inl h3, ?_⟩
    rw [Is, ite_eq_left h3, h4]; simp only [iff_true, null_iff]

/-! ## What `norm` keeps -/

theorem means_not {e b} (h : Means K c ρ e (.bool b)) (hn : ∀ e', e ≠ .not e') : Means K c ρ (.not e) (.bool !b) := by
  rcases h with h | ⟨e0, s, b', rfl, h, e⟩ | ⟨_, _, _, e, _⟩
  · exact .inl (.not h)
  · cases e; exact .inr (.inr ⟨_, _, _, rfl, h, rfl⟩)
  · exact absurd e (hn _)
theorem means_bool {b w} (h : Means K c ρ (.bool b) w) : w = .bool b := by
  rcases h with h | ⟨_, _, _, e, _⟩ | ⟨_, _, _, e, _⟩
  · cases h; rfl
  · cases e
  · cases e
theorem norm_means : ∀ {e : JE} {w}, DEv K ρ e w → Means K c ρ (norm c e) w
  | .isNull e, w, h => by
    rw [norm.eq_def]; dsimp only; split
    · split
      · rename_i d _ hd _ _ _ _ _ hk hc
        cases h with | isNull h =>
        have hd := Option.bind_eq_some_iff.1 hd
        obtain ⟨t, ht, hd⟩ := hd
        exact .inr (.inl ⟨_, _, _, rfl, .opt ht hd hk (by simp [hc]) h, rfl⟩)
      · exact .inl h
    · exact .inl h
  | .ncmp o a b, w, h => by
    rw [norm.eq_def]; split <;> try (rename_i e; cases e; done)
    · rename_i e; cases e
      cases h with | ncmp h1 h2 => cases h1; cases h2; exact .inl .bool
    · exact .inl h
  | .not e, w, h => by
    cases h with | not h =>
    have ih : Means K c ρ (norm c e) _ := norm_means h
    rw [norm.eq_def]; dsimp only
    generalize norm c e = e' at ih
    split
    · rcases ih with ih | ⟨_, _, _, e, _⟩ | ⟨_, _, _, e, _⟩
      · cases ih; exact .inl .bool
      · cases e
      · cases e
    · rcases ih with ih | ⟨_, _, _, e, _⟩ | ⟨_, _, _, e, ht, e'⟩
      · cases ih with | not ih => simpa using .inl ih
      · cases e
      · cases e; cases e'; simpa using .inr (.inl ⟨_, _, _, rfl, ht, rfl⟩)
    · rename_i hn; exact means_not ih (fun e' h => hn _ h)
  | .and a b, w, h => by
    have ha : ∀ {w}, DEv K ρ a w → Means K c ρ (norm c a) w := norm_means
    have hb : ∀ {w}, DEv K ρ b w → Means K c ρ (norm c b) w := norm_means
    rw [norm.eq_def]; dsimp only
    generalize norm c a = a' at ha
    generalize norm c b = b' at hb
    split
    · cases h with
      | andF h => have := means_bool (ha h); cases this
      | andT _ h => exact .inl h
    · cases h with
      | andF h => exact .inl h
      | andT h h' => cases means_bool (hb h'); exact .inl h
    · cases h with
      | andF h => exact .inl .bool
      | andT h _ => cases means_bool (ha h)
    · exact .inl h
  | .or a b, w, h => by
    have ha : ∀ {w}, DEv K ρ a w → Means K c ρ (norm c a) w := norm_means
    have hb : ∀ {w}, DEv K ρ b w → Means K c ρ (norm c b) w := norm_means
    rw [norm.eq_def]; dsimp only
    generalize norm c a = a' at ha
    generalize norm c b = b' at hb
    split
    · cases h with
      | orT h => have := means_bool (ha h); cases this
      | orF _ h => exact .inl h
    · cases h with
      | orT h => exact .inl h
      | orF h h' => cases means_bool (hb h'); exact .inl h
    · cases h with
      | orT h => exact .inl .bool
      | orF h _ => cases means_bool (ha h)
    · exact .inl h
  | .var _, _, h | .big .., _, h | .num .., _, h | .str _, _, h | .bool _, _, h | .null, _, h | .obj .., _, h | .arr _, _, h | .spread .., _, h
  | .mem .., _, h | .idx .., _, h | .eqs .., _, h | .cond .., _, h | .call .., _, h | .prim .., _, h | .host .., _, h => .inl h

/-! ## What is learnt -/

theorem says_ok : ∀ {e : JE} {b}, DEv K ρ e (.bool b) → (∀ p ∈ (says b e).1, Tests K c ρ p.1 p.2 true) ∧ ∀ p ∈ (says b e).2, Tests K c ρ p.1 p.2 false
  | .not e, b, h => by
    generalize hj : J.bool b = j at h
    cases h with | not h => cases hj; simpa only [says, Bool.not_not] using says_ok h
  | .and x y, b, h => by
    cases b
    · simp [says]
    · cases h with | andT h1 h2 =>
      have h1 := says_ok h1; have h2 := says_ok h2
      simp only [says, ite_true, List.mem_append]
      exact ⟨fun p hp => hp.elim (h1.1 p) (h2.1 p), fun p hp => hp.elim (h1.2 p) (h2.2 p)⟩
  | .or x y, b, h => by
    cases b
    · cases h with | orF h1 h2 =>
      have h1 := says_ok h1; have h2 := says_ok h2
      simp only [says, Bool.false_eq_true, ite_false, List.mem_append]
      exact ⟨fun p hp => hp.elim (h1.1 p) (h2.1 p), fun p hp => hp.elim (h1.2 p) (h2.2 p)⟩
    · simp [says]
  | .eqs x s, b, h => by
    unfold says; split <;> rename_i e <;> try (cases e; done)
    · cases e
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, true_and, and_true] <;> exact .tag h
    · simp
  | .var _, _, _ | .big .., _, _ | .num .., _, _ | .str _, _, _ | .bool _, _, _ | .null, _, _ | .obj .., _, _ | .arr _, _, _ | .spread .., _, _
  | .mem .., _, _ | .idx .., _, _ | .cond .., _, _ | .call .., _, _ | .prim .., _, _ | .host .., _, _ | .isNull _, _, _ | .ncmp .., _, _ => by simp [says]
theorem says_means {e : JE} {b} (h : Means K c ρ e (.bool b)) : (∀ p ∈ (says b e).1, Tests K c ρ p.1 p.2 true) ∧ ∀ p ∈ (says b e).2, Tests K c ρ p.1 p.2 false := by
  rcases h with h | ⟨e0, s, b', rfl, h, e⟩ | ⟨e0, s, b', rfl, h, e⟩
  · exact says_ok h
  · cases e; cases b <;> simpa [says] using h
  · cases e; cases b' <;> simpa [says] using h

/-- What a test says of a value at a path. -/
theorem Kinds.test (hT : Kinds c.data T) {e0 s b p t} (h : Tests K c ρ e0 s b) (hp : key e0 = some p) (ht : ty c e0 = some t) {w d} (hw : look ρ p = some w)
    (hd : c.data t = some d) (hv : T t w) (hl : c.telling t s = true) : b = true ↔ Is d s w := by
  obtain ⟨w', h1, h2⟩ := hT.tests h
  have := (key_look h1 hp).2; rw [hw] at this; cases this
  exact (h2 t d hd hv (fun t' e => by rw [ht] at e; cases e; rfl) fun e => by simpa [Cx.telling, hd, e] using hl).2
/-- What a test that gives `b` says is so. -/
theorem Knows.learn' (hs : Knows T c ρ) (hT : Kinds c.data T) {e b} (h : Means K c ρ e (.bool b)) : Knows T (c.learn' b e) ρ := by
  obtain ⟨h1, h2⟩ := says_means h
  refine ⟨?_, ?_⟩
  · intro p t k ns hm w d hw hd hv
    rcases List.mem_append.1 hm with hm | hm
    · simp only [List.mem_filterMap, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
      obtain ⟨⟨e0, s⟩, hm', f, ⟨p', hp, t', ht, e'⟩, e⟩ := hm
      split at e' <;> cases e'
      rename_i hl
      cases e
      exact (hT.test (h1 _ hm') hp ht hw hd hv hl).1 rfl
    · exact hs.facts _ _ _ _ hm _ _ hw hd hv
  · intro p t k hm w d hw hd hv
    rcases List.mem_append.1 hm with hm | hm
    · simp only [List.mem_filterMap, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
      obtain ⟨⟨e0, s⟩, hm', p', hp, t', ht, e⟩ := hm
      split at e <;> cases e
      rename_i hl
      exact fun hi => absurd ((hT.test (h2 _ hm') hp ht hw hd hv hl).2 hi) (by simp)
    · exact hs.nots _ _ _ hm _ _ hw hd hv
omit [Lang] [JHost] in
/-- No name comes from a test. -/
theorem learn'_named {b p t k n} (h : (p, t, k, some n) ∈ (c.learn' b e).facts) : (p, t, k, some n) ∈ c.facts := by
  rcases List.mem_append.1 h with h | h
  · simp only [List.mem_filterMap, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, e⟩ := h; cases e
  · exact h
end

theorem width_is {k} (h : ToJS.width k = true) : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 := by simp [ToJS.width] at h; omega
theorem mask {k n : Nat} (hk : ToJS.width k = true) : n &&& (k - 1) = n % k := by
  rcases width_is hk with rfl | rfl | rfl | rfl
  · exact Nat.and_two_pow_sub_one_eq_mod n 3
  · exact Nat.and_two_pow_sub_one_eq_mod n 4
  · exact Nat.and_two_pow_sub_one_eq_mod n 5
  · exact Nat.and_two_pow_sub_one_eq_mod n 6

end Leanto.Backend.Tree
