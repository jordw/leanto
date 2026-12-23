import Leanto.Backend.Dyn.Same
import Leanto.Backend.TypeScript.TSTree
/-!
# JavaScript trees to trees of Python, Ruby and Java

What their printers write, without what only a type checker looks at: `ex` for an expression. These are total functions, so that
what they write can be proved to mean what the tree of Leanto/Verification/JS.lean means. `Wr` has the forms that the languages
write in ways of their own. `n` is fuel: more than a tree's depth is enough.
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read Leanto.Backend.Tree Leanto.Backend.Dyn

abbrev Cx := Backend.Tree.Cx String

/-! ## Options that are the value itself -/

/-- The types, with one word for those of which a value can be `null`, but lists and maps; where `null` is an option's, it goes by a
name that no constructor has. -/
def optional (D : List (String × Data)) : List (String × Data) := D.map fun (l, d) =>
  (l, if (d.shape == .nul || d.shape == .opt) && d.kind != .list && d.kind != .map then
    { d with kind := .opt, ctors := match d.shape, d.ctors with | .opt, (_, a) :: r => ("?none", a) :: r | _, cs => cs } else d)
/-- Of a type whose values are `null` or those of another: that other. -/
def Cx.inner (c : Cx) (t : Ty) : Option Ty := do
  let d ← c.data t; match d.shape, d.ctors with | .opt, [_, (_, [(_, u)])] => some u | _, _ => none

/-! ## Expressions -/

/-- `r c t e`: the tree of `e`, a value of type `t`. -/
abbrev Rec := Cx → Ty → JE → Option X
/-- Expressions of the types `ts`. -/
def all (r : Ty → JE → Option X) : List Ty → List JE → Option (List X)
  | [], [] => some []
  | t :: ts, e :: es => do some ((← r t e) :: (← all r ts es))
  | _, _ => none
/-- The class of constructor `k`. -/
def Cx.ctor (c : Cx) (d : Data) (k : String) : String := d.base ++ c.variant k
def sign (o : Cmp) (no : Bool) : String :=
  match o, no with | .eq, false => "==" | .eq, true => "!=" | .lt, false => "<" | .lt, true => ">=" | .le, false => "<=" | .le, true => ">"

/-- How a language writes what the three write each in its own way. -/
structure Wr where
  yes : X
  no : X
  null : X
  big : Ty → Int → X
  /-- a character's number, or one of fixed width -/
  num : Ty → Nat → X
  enum : Data → String → X
  cell : Cx → Data → X → X → X
  /-- a new object of a class -/
  made : String → List X → X
  pair : List X → X
  /-- a part of a pair, and a field of anything else: of `x`, a value of this type, which is the tree of the expression -/
  nth : X → Nat → X
  part : Cx → Ty → Data → JE → X → String → X
  /-- `x` with new values for the fields `new`, of all of them -/
  copy : Cx → Data → List (String × Ty) → X → List (String × X) → X
  /-- one number by another: `no`, whether the opposite is asked -/
  cmp : Cmp → Bool → Ty → Ty → X → X → Option X
  /-- whether two names, or strings, are one -/
  same : Ty → Bool → X → X → X
  /-- one of two values of a type, whose expressions these are -/
  cond : Cx → Ty → JE → JE → X → X → X → X := fun _ _ _ _ q x y => .cond q x y
  /-- what the host's function gives for these, checked -/
  host : Ty → X → List X → X
  /-- an operation; and one that isn't so, if that has a form of its own -/
  op : Rec → Cx → Ty → Op → List JE → Option X
  unlike : Rec → Cx → Op → List JE → Option (Option X)

section
variable (w : Wr) (r : Rec) (c : Cx)

def orNot (no : Bool) (x : X) : X := if no then .un "!" x else x
def on (e : JE) : Option (Ty × X) := do let t ← ty c e; some (t, ← r c t e)
def isNum : JE → Bool | .num .. => true | _ => false
/-- One of two characters, or numbers of fixed width; `e'`: the other. -/
def exNum (e e' : JE) : Option (Ty × X) := match e with
  | .num n _ => (if isNum e' then some (.u 64) else ty c e').bind fun t =>
    let ok : Bool := match t with | .u w => ToJS.width w && decide (n < 2 ^ w) | .char => decide n.isValidChar | _ => false
    if ok then some (t, w.num t n) else none
  | e => on r c e
def exCmp (o : Cmp) (no : Bool) (a b : JE) : Option X := do
  let (t, x) ← exNum w r c a b; let (u, y) ← exNum w r c b a; w.cmp o no t u x y
def exStr (t : Ty) (s : String) : Option X := match t with
  | .str => some (.str s)
  | t => do let d ← c.data t; if d.shape == .enum && (d.ctors.lookup s).isSome then some (w.enum d (c.word s)) else none
def exObj (t : Ty) (fs : List String) (es : List JE) : Option X := do
  let d ← c.data t
  match d.shape, d.ctors, es with
  | .union, _, .str k :: es => do
    let ts ← d.ctors.lookup k
    if fs = "tag" :: ts.map (·.1) then some (w.made (c.ctor d k) (← all (r c) (ts.map (·.2)) es)) else none
  | .struct, [(_, ts)], es => do if fs = ts.map (·.1) then some (w.made d.base (← all (r c) (ts.map (·.2)) es)) else none
  | .nul, [_, (_, ts)], es => do
    if fs ≠ ts.map (·.1) then none else
    let xs ← all (r c) (ts.map (·.2)) es
    if d.kind = .list then match xs with | [x, y] => some (w.cell c d x y) | _ => none else some (w.made d.base xs)
  | _, _, _ => none
def exTuple (t : Ty) (es : List JE) : Option X := do
  let d ← c.data t
  match d.shape, d.ctors with | .pair, [(_, ts)] => do some (w.pair (← all (r c) (ts.map (·.2)) es)) | _, _ => none
/-- (The value that is copied has a name, so that it can be read more than once.) -/
def exCopy (t : Ty) (e : JE) (fs : List String) (es : List JE) : Option X := do
  let d ← c.data t
  match d.shape, d.ctors with
  | .struct, [(_, ts)] => do
    if (key e).isNone || !decide fs.Nodup then none else
    let us ← fs.mapM (List.lookup · ts)
    some (w.copy c d ts (← r c t e) (fs.zip (← all (r c) us es)))
  | _, _ => none
def exMem (e : JE) (f : String) : Option X := do let (t, x) ← on r c e; let d ← c.data t; if d.shape == .opt then none else some (w.part c t d e x f)
def exIdx (e : JE) (i : Nat) : Option X := do let (t, x) ← on r c e; let d ← c.data t; if d.shape == .pair then some (w.nth x i) else none
/-- Whether constructor `s` made `e`, or not. -/
def exTag (e : JE) (s : String) (no : Bool) : Option X := do
  let (t, x) ← on r c e; let d ← c.data t
  if d.shape != .union || (d.ctors.lookup s).isNone then none else some (orNot no (.isA x [c.ctor d s] none))
def exIs (e : JE) (s : String) (no : Bool) : Option X := do let (t, x) ← on r c e; some (w.same t no x (← exStr w c t s))
def exNot (e : JE) : Option X := match e with
  | .isNull e => do some (.un "!" (.isNull (← on r c e).2))
  | .eqs (.mem e "tag") s => exTag r c e s true
  | .eqs e s => exIs w r c e s true
  | .ncmp o a b => exCmp w r c o true a b
  | .prim o es => match w.unlike r c o es with | some x => x | none => do some (.un "!" (← r c boolTy (.prim o es)))
  | e => do some (.un "!" (← r c boolTy e))
def exForm (t : Ty) (e : JE) : Option X := match e with
  | .var x => if c.unset.contains x then none else (c.vars.lookup x).map fun y => .id y.1
  | .big i nat => if nat && decide (i < 0) then none else some (w.big t i)
  | .num n _ => if n.isValidChar then some (w.num .char n) else none
  | .str s => exStr w c t s
  | .bool b => some (if b then w.yes else w.no)
  | .null => none
  | .obj fs es => exObj w r c t fs es
  | .arr es => exTuple w r c t es
  | .spread e fs es => exCopy w r c t e fs es
  | .mem e f => exMem w r c e f
  | .idx e i => exIdx w r c e i
  | .isNull e => do some (.isNull (← on r c e).2)
  | .eqs (.mem e "tag") s => exTag r c e s false
  | .eqs e s => exIs w r c e s false
  | .ncmp o a b => exCmp w r c o false a b
  | .not e => exNot w r c e
  | .and a b => do some (.bin "&&" (← r c boolTy a) (← r (c.learn true a) boolTy b))
  | .or a b => do some (.bin "||" (← r c boolTy a) (← r (c.learn false a) boolTy b))
  | .cond q a b => do some (w.cond c t a b (← r c boolTy q) (← r (c.learn true q) t a) (← r (c.learn false q) t b))
  | .call f es => do let g ← c.fns.lookup f; let s ← c.sigs.lookup f; some (.call (.id g) (← all (r c) s.1 es))
  | .host (.var f) _ es => if c.unset.contains f then none else do
    let (y, t) ← c.vars.lookup f
    if t matches .fn .. then some (w.host t.uncurry.2 (.id y) (← all (r c) t.uncurry.1 es)) else none
  | .host .. => none
  | .prim o es => w.op r c t o es
end
def ex (w : Wr) : Nat → Rec
  | 0 => fun _ _ _ => none
  | n + 1 => fun c t e =>
    let r := ex w n
    match e with
    -- (no element of an empty array is of the wrong type)
    | .null => if (c.data t).any fun d => d.shape == .nul || d.shape == .opt then some w.null else none
    | .cond .. => exForm w r c t e
    | e => match c.inner t with
      | some u => if loose e || decide (ty c e = some u) then exForm w r c u e else if ty c e = some t then exForm w r c t e else none
      | none => if loose e || decide (ty c e = some t) then exForm w r c t e else none

/-! ## Whole numbers, where all are of one kind -/

def int (i : Int) : X := if i < 0 then .un "-" (.int i.natAbs) else .int i.natAbs
def low (w : Nat) (x : X) : X := .bin "&" x (.int (2 ^ w - 1))
section
variable (r : Rec) (c : Cx)
/-- An operator between two of one type. -/
def two (o : String) (t : Ty) (a b : JE) : Option X := do some (.bin o (← r c t a) (← r c t b))
/-- What a number of `w` bits is shifted by. -/
def exBy (w : Nat) (b : JE) : Option X := match b with
  | .prim (.uOfNat v) [.big n true] => if v = w then some (.int (n.toNat % 2 ^ w % w)) else none
  | b => do some (.bin "&" (← r c (.u w) b) (.int (w - 1)))
def exOfNat (w : Nat) (e : JE) : Option X := match e with
  | .big n true => some (.int (n.toNat % 2 ^ w))
  -- a number of no more bits is the number
  | .prim (.uToNat v) [a] => do let x ← r c (.u v) a; some (if v ≤ w then x else low w x)
  | .prim .charToNat [a] => do let x ← r c .char a; some (if 32 ≤ w then x else low w x)
  | e => do some (low w (← r c .nat e))
/-- What isn't so, of two whole numbers or strings. -/
def unlike (o : Op) (es : List JE) : Option (Option X) := match o, es with
  | .natEq, [a, b] => some (two r c "!=" .nat a b) | .intEq, [a, b] => some (two r c "!=" .int a b)
  | .strEq, [a, b] => some (two r c "!=" .str a b)
  -- of whole numbers, `<` and `>=` are each other's opposite
  | .natLt, [a, b] => some (two r c ">=" .nat a b) | .intLt, [a, b] => some (two r c ">=" .int a b)
  | .natLe, [a, b] => some (two r c ">" .nat a b) | .intLe, [a, b] => some (two r c ">" .int a b)
  | _, _ => none
end
def positive : JE → Bool | .big i _ => decide (0 < i) | _ => false

end Leanto.Backend.Dyn.Tree
