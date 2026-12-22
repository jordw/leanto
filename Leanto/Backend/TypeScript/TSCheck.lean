import Leanto.Backend.Check.Run
import Leanto.Backend.TypeScript.TSSyntax
/-!
# Whether generated TypeScript is the program it was written from

TSSyntax.lean reads a function's text back. Here is what its expressions mean, for Check/Run.lean to compare with the proved
tree: that covers what the printer decides on the way to its own tree (tests that are settled, cases merged, comparisons
turned round), which reading back does not. A `Nat`, an `Int` and a `UInt64` are `bigint`s; a character and smaller numbers
are `number`s, and `===` and arithmetic on one of each are refused. So is `<` on strings, which isn't Lean's order.
-/
namespace Leanto.Backend.TypeScript
open Lean Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Check (World M Val Vals Value Sem Of mk val held shape present field nth named num op opCall equal compared comparisons elem element hostOf callOf logic made)
namespace Check
abbrev E := Leanto.Backend.Check.Read.X
abbrev St := Leanto.Backend.Check.Read.S

partial def ofX (e : X) : E :=
  match e with
  | .id x => .id x | .big n => .int n "n" | .num n _ => .int n | .str s => .str s | .bool b => .id (toString b) | .null => .id "null"
  | .obj fs => .obj "" (fs.map fun (f, e) => (f.getD "...", ofX e))
  | .arr es => .arr (es.map ofX) | .dots e => .dots (ofX e)
  | .mem e f => .mem (ofX e) f | .idx e i => .idx (ofX e) (ofX i)
  | .call f es => .call (ofX f) (es.map ofX)
  | .neg e => .un "-" (ofX e) | .not e => .un "!" (ofX e) | .typeof e => .un "typeof" (ofX e)
  | .bin o a b => .bin (if o == "===" then "==" else if o == "!==" then "!=" else o) (ofX a) (ofX b)
  | .cond c a b => .cond (ofX c) (ofX a) (ofX b)
  -- (on each branch, so that a name given one of two values is still run as a test)
  | .as (.cond c a b) t => .cond (ofX c) (ofX (.as a t)) (ofX (.as b t))
  | .as e t => if t == "const" then ofX e else .cast t (ofX e)
  | .bang e => ofX e
/-- `b` never goes on to what is after it. -/
partial def ends (b : List S) : Bool :=
  match b.getLast? with
  | some (.ret _) | some .cont => true
  | some (.block b) => ends b
  | some (.ifS _ a (some b)) => ends a && ends b
  | some (.switch _ cs d) => cs.all (ends ·.2) && ends d
  | _ => false
/-- Whether some statements look at a variable `x` that isn't their own. -/
partial def looks (x : String) : List St → Bool
  | [] => false
  | s :: r =>
    let inX := Leanto.Backend.Check.X.uses x
    match s with
    | .decl y _ e => e.any inX || (y != x && looks x r)
    | s => (match s with
      | .set y e | .setF y _ e => x == y || inX e
      | .ret e | .run e => inX e
      | .block b | .loop b => looks x b
      | .ifS q a b => inX q || looks x a || looks x b
      | .switch e cs d => inX e || cs.any (looks x ·.2.2) || looks x (d.getD [])
      | _ => false) || looks x r
mutual
partial def ofS (s : S) : Except String St :=
  match s with
  | .const x e => return .decl x "" (some (ofX e))
  | .decl x => return .decl x "" none
  | .set x e => return .set x (ofX e)
  | .ret e => return .ret (ofX e)
  | .cont => return .cont
  | .brk => throw "a break that doesn't end a case"
  | .block b => return .block (← ofB b)
  | .ifS c a b => return .ifS (ofX c) (← ofB a) (← ofB (b.getD []))
  | .loop b => return .loop (← ofB b)
  | .switch k cs d => do
    let cs ← cs.mapM fun (ns, b) => do
      let b ← if b.getLast? == some .brk then pure b.dropLast else if ends b then pure b else throw "a case that goes on to the next"
      return (ns.map .str, none, ← ofB b)
    return .switch (ofX k) cs (some (← ofB d))
  | .letE .. | .whileS .. | .push .. | .setAt .. => throw "a statement that only rt.ts has"
/-- A block's names are there from its start, but can't be used before they have a value. -/
partial def ofB (b : List S) : Except String (List St) := do
  let b ← b.mapM ofS
  for (s, i) in b.zipIdx do
    if let .decl x _ e := s then
      if looks x (b.take i) || e.any (Leanto.Backend.Check.X.uses x) then throw s!"{x} before it has a value"
  return b
end

def ops : List (String × Op) :=
  [("natSub", .natSub), ("natDiv", .natDiv), ("natMod", .natMod), ("intDiv", .intDiv), ("intMod", .intMod), ("intToNat", .intToNat), ("strLt", .strLt),
   ("strChars", .strChars), ("strOfChars", .strOfChars), ("charOfNat", .charOfNat),
   ("arrSet", .arrSet), ("arrOfList", .arrOfList), ("arrToList", .arrToList), ("listRevAppend", .listRevAppend)] ++
  [8, 16, 32, 64].flatMap fun w => [(s!"uOfNat{w}", .uOfNat w), (s!"uAdd{w}", .uAdd w), (s!"uSub{w}", .uSub w), (s!"uMul{w}", .uMul w), (s!"uXor{w}", .uXor w), (s!"uShr{w}", .uShr w)]
def isBig : Option Ty → Bool | some .nat | some .int | some (.u 64) => true | _ => false
def isSmall : Option Ty → Bool | some .char => true | some (.u w) => w != 64 | _ => false

/-- The name of the constructor that made `v`. -/
def tagOf (v : Val) : M (Option Check.Id) := do
  if let .obj fs ← Check.node v.id then return fs.lookup "tag"
  unless (← shape v).any (·.shape == .union) do return none
  return some (← Check.tag v.id)

/-- What checks a callback's result. -/
def hostDue : Ty → String
  | .nat => "hostNat" | .int => "hostInt" | .str => "hostStr" | .char => "hostChar" | .u w => s!"hostU{w}" | .data "Bool" => "hostBool" | _ => ""

partial def value (ρ : Vals) (e : E) (want : Option Ty) : M Val := do
  let self : Value := value ρ
  if let some v ← logic self e want then return v
  let go (e : E) (want : Option Ty := none) : M Val := self e want
  let bool := boolTy
  let number (e : E) : M Val := do match e with
    | .call (.id "Number") [i] => do
      let i ← go i (some .nat)
      unless isBig (← held i.ty) do throw "Number of no bigint"
      return i
    | _ => throw "an index"
  match e with
  | .id "true" => return ⟨← mk (.bool true) bool, bool⟩
  | .id "false" => return ⟨← mk (.bool false) bool, bool⟩
  | .id "null" => return ⟨← mk .null, want⟩
  | .id x => match ρ.lookup x with | some v => return v | none => throw s!"no variable {x}"
  | .int n "n" => num n (match want with | some (.u 64) => .u 64 | _ => .int)
  | .un "-" (.int n "n") => num (-n) .int
  | .int n _ => num n (match want with | some (.u w) => .u w | _ => .char)
  | .str s => return ⟨← mk (.str s), match ← held want with | some (.data l) => some (.data l) | _ => some .str⟩
  | .bin o (.mem a "tag") (.str k) => do
    unless o == "==" || o == "!=" do throw s!"{o} of a tag"
    let x ← go a
    match ← tagOf x with
    | some t => do let q ← Check.eqs t k; return ⟨← if o == "==" then pure q else Check.not q, bool⟩
    | none => do match ← compared o (← field x "tag") (← go (.str k)) with | some v => return v | none => throw o
  | .bin o a b => do
    let due := if comparisons.contains o then none else want
    let x ← go a due; let y ← go b due
    let tx ← held x.ty; let ty ← held y.ty
    if comparisons.contains o then
      if (isBig tx && isSmall ty) || (isSmall tx && isBig ty) then throw s!"{o} of a bigint and a number"
      if o != "==" && o != "!=" && !(isBig tx || isSmall tx) then throw s!"{o} of {repr tx}"
      if let some v ← compared o x y then return v
    match o with
    | "+" =>
      if tx == some .str && ty == some .str then op .strAppend [x, y]
      else if isBig tx && isBig ty then op .intAdd [x, y] else throw s!"+ of {repr tx} and {repr ty}"
    | "-" => if isBig tx && isBig ty then op .intSub [x, y] else throw "- of no bigints"
    | "*" => if isBig tx && isBig ty then op .intMul [x, y] else throw "* of no bigints"
    | o => throw s!"the operator {o}"
  -- (`tsc` checks that the value is of the type)
  | .cast t a => do
    match want with
    | some t => go a (some t)
    | none => go a ((← readThe World).typed (t.replace " " ""))
  | .obj _ (("...", a) :: fs) => do
    let x ← go a
    let all ← match ← shape x, ← Check.node x.id with
      | some ⟨_, .struct, _, _, [(_, all)]⟩, _ => pure all
      | none, .obj _ => pure []
      | _, _ => throw "a copy of no structure"
    return ⟨← Check.spread x.id (← fs.mapM fun (f, e) => return (f, (← go e (all.lookup f)).id)), x.ty⟩
  | .obj _ fs => do
    if (fs.map (·.1)).contains "..." || (fs.map (·.1)).eraseDups.length != fs.length then throw "an object with a field twice"
    let all ← match ← held want with
      | some (.data l) => do
        let d ← Check.dataOf l
        pure <| match fs.lookup "tag", d.shape, d.ctors with
          | some (.str k), .union, cs => (cs.lookup k).getD []
          | _, .struct, [(_, fs)] | _, .nul, [_, (_, fs)] => fs
          | _, _, _ => []
      | _ => pure []
    return ⟨← Check.obj (← fs.mapM fun (f, e) => return (f, (← go e (all.lookup f)).id)) want, want⟩
  | .arr es => do
    match es, ← held want with
    | [], some (.arr t) => op (.arrEmpty t) [] want
    | [], _ => op (.arrEmpty .nat) [] want
    | [.dots a, .dots b], _ => opCall self .arrAppend [a, b] want
    | [.dots a, x], _ => opCall self .arrPush [a, x] want
    | es, some (.data l) => do
      let d ← Check.dataOf l
      let (.pair, [(k, fs)]) := (d.shape, d.ctors) | throw s!"an array where a {l} is due"
      if fs.length ≠ es.length then throw "a pair of another length"
      made l d k fs (← (fs.zip es).mapM fun ((_, t), e) => return (← go e t).id)
    | es, _ => return ⟨← mk (.tup (← es.mapM fun e => return (← go e).id)), none⟩
  | .mem a f => do
    let x ← go a
    if let .obj fs ← Check.node x.id then match fs.lookup f with | some i => return ← val i | none => throw s!"no field {f}"
    field x f
  | .idx a (.int i "") => do nth (← go a) i
  | .idx a i => do element (← go a) (← number i)
  | .call (.id "BigInt") [.mem a "length"] => do
    let x ← go a
    unless (← held x.ty) matches some (.arr _) do throw "the length of no array"
    op .arrSize [x]
  | .call (.id "BigInt") [a] => do
    let x ← go a
    unless isSmall (← held x.ty) do throw "BigInt of no number"
    return ⟨x.id, some .nat⟩
  | .call (.mem (.id "rt") f) es => do
    if f.startsWith "host" then
      -- what a function that was passed in returned, checked to be such a value
      let [.call g es] := es | throw s!"rt.{f} of no call"
      return ← hostOf self hostDue (← go g) es f
    match ops.lookup f with | some o => opCall self o es want | none => throw s!"rt.{f}"
  | .call (.mem a "toString") [] => do
    let x ← go a
    unless isBig (← held x.ty) do throw "toString of no bigint"
    op .natRepr [x]
  | .call (.mem a "slice") [i, j] => do let x ← go a want; op .arrSlice [x, ← number i, ← number j] x.ty
  | .call (.id f) es => do match ρ.lookup f with | some g => hostOf self hostDue g es | none => callOf self f es
  | .call f es => do hostOf self hostDue (← go f) es
  | e => throw s!"the expression {repr e}"

def sem : Sem where
  value ρ e want := match e with
    -- (a switch is on this)
    | .mem a "tag" => do
      let x ← value ρ a none
      match ← tagOf x with | some t => return ⟨t, none⟩ | none => field x "tag"
    | e => value ρ e want
  isCase v ls := do
    let mut q ← mk (.bool false) boolTy
    for l in ls do
      let .str k := l | throw "a case of another value"
      let t ← if (← held v.ty) == some .str then equal v ⟨← mk (.str k), some .str⟩ else Check.eqs v.id k
      q ← Check.either q (Check.again t)
    return q

/-- `text` does what `f` does, or why it might not. -/
def check (w : World) (name : String) (f : JFn) (text : String) : Except String Unit := do
  let g ← read text
  Leanto.Backend.Check.checkFn sem w name f ⟨g.name, g.params.map (·, ""), ← ofB g.body⟩
end Check
end Leanto.Backend.TypeScript
