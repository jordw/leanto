import Leanto.Verification.JS
import Leanto.Core.Names
/-!
# Core to JavaScript

`toJS` gives the JavaScript of a core program, or nothing when a check fails. It is proved right
in Leanto/Verification/ToJSProof.lean, once, for every program. `ex` writes a term as one expression if it can;
`st` writes it as statements. `σ` says what JavaScript reads each core variable, and its type.
-/
namespace Leanto.Verification.ToJS
open Leanto.Verification Leanto.Core

abbrev Sub := List (String × (JE × Ty))
/-- Each function's parameter types and result type. -/
abbrev Sigs := List (String × (List Ty × Ty))
/-- `D.get l`, by the names' numbers: the kernel evaluates this for every value of a type. -/
def typeAt (D : Types) (l : String) : Option TyDef := if Names.same l "Bool" then some boolDef else Names.look l D
theorem typeAt_eq (D : Types) (l : String) : typeAt D l = D.get l := by
  simp only [typeAt, Types.get, Names.same_eq, Names.look_eq, beq_iff_eq]

structure Cfg where
  D : Types
  S : Sigs
  /-- The language has `c ? a : b` and `{ ...e, f: v }`; without them a choice is statements and a
  copy names every field. -/
  forms : Bool := true
  /-- The types whose values are built whole, with no `{ ...e }`: Rust can't move fields out of a value of a type that has
  an `impl Drop` (Leanto/Backend/Rust/RustFree.lean). -/
  whole : List String := []
  /-- `S` and `D` again, to search: the kernel finds a name here without comparing it with every other. -/
  sigT : Names.Tree (List Ty × Ty) := .ofList S
  tyT : Names.Tree TyDef := .ofList D

/-- The signature of `f`. -/
def Cfg.sig (C : Cfg) (f : String) : Option (List Ty × Ty) := C.sigT.find (Names.key f)
/-- `f` is a function of the program: no variable takes its name. -/
def Cfg.isFn (C : Cfg) (f : String) : Bool := (C.sig f).isSome
/-- `C.D.get l` (`TypesOK`). -/
def Cfg.ty (C : Cfg) (l : String) : Option TyDef := if Names.same l "Bool" then some boolDef else C.tyT.find (Names.key l)
/-- The search tree of the types holds the types. -/
def Cfg.TypesOK (C : Cfg) : Prop := C.tyT.All fun l d => C.D.lookup l = some d
theorem Cfg.ty_ok {C : Cfg} (h : C.TypesOK) {l d} (hl : C.ty l = some d) : C.D.get l = some d := by
  unfold Cfg.ty at hl; unfold Types.get
  rw [Names.same_eq] at hl
  by_cases e : l = "Bool"
  · simpa [e] using hl
  · simp only [beq_iff_eq, e, ite_false] at hl ⊢; exact Names.Tree.find_ok h hl

/-! ## Operations: argument types and result type -/

def boolTy : Ty := .data "Bool"
def width (w : Nat) : Bool := w == 8 || w == 16 || w == 32 || w == 64
/-- The element type of a list type. -/
def elemOf (D : Types) (l : String) : Option Ty :=
  match typeAt D l with
  | some d => match d.ctors with
    | [_, (_, (_, t) :: _)] => if d = listDef t l then some t else none
    | _ => none
  | none => none
def listOf (D : Types) (t : Ty) : Option Ty :=
  let l := "List<" ++ t.key ++ ">"
  if typeAt D l = some (listDef t l) then some (.data l) else none

def opTy (D : Types) (o : Op) (ts : List Ty) : Option Ty :=
  match o, ts with
  | .natAdd, [.nat, .nat] | .natSub, [.nat, .nat] | .natMul, [.nat, .nat] | .natDiv, [.nat, .nat]
  | .natMod, [.nat, .nat] => some .nat
  | .natLt, [.nat, .nat] | .natLe, [.nat, .nat] | .natEq, [.nat, .nat] => some boolTy
  | .intAdd, [.int, .int] | .intSub, [.int, .int] | .intMul, [.int, .int] | .intDiv, [.int, .int]
  | .intMod, [.int, .int] => some .int
  | .intLt, [.int, .int] | .intLe, [.int, .int] | .intEq, [.int, .int] => some boolTy
  | .intOfNat, [.nat] => some .int
  | .intToNat, [.int] => some .nat
  | .uOfNat w, [.nat] => if width w then some (.u w) else none
  | .uToNat w, [.u w'] => if width w ∧ w = w' then some .nat else none
  | .uAdd w, [.u a, .u b] | .uSub w, [.u a, .u b] | .uMul w, [.u a, .u b] | .uXor w, [.u a, .u b]
  | .uShr w, [.u a, .u b] => if width w ∧ w = a ∧ w = b then some (.u w) else none
  | .strEq, [.str, .str] | .strLt, [.str, .str] => some boolTy
  | .strAppend, [.str, .str] => some .str
  | .strChars, [.str] => listOf D .char
  | .strOfChars, [.data l] => if elemOf D l = some .char then some .str else none
  | .natRepr, [.nat] => some .str
  | .charToNat, [.char] => some .nat
  | .charOfNat, [.nat] => some .char
  | .arrEmpty t, [] => some (.arr t)
  | .arrSize, [.arr _] => some .nat
  | .arrGet, [.arr t, .nat] => some t
  | .arrSet, [.arr t, .nat, t'] => if t = t' then some (.arr t) else none
  | .arrPush, [.arr t, t'] => if t = t' then some (.arr t) else none
  | .arrOfList, [.data l] => (elemOf D l).map .arr
  | .arrToList, [.arr t] => listOf D t
  | .arrAppend, [.arr t, .arr t'] => if t = t' then some (.arr t) else none
  | .arrSlice, [.arr t, .nat, .nat] => some (.arr t)
  | .listRevAppend, [.data l, .data l'] => if l = l' ∧ (elemOf D l).isSome then some (.data l) else none
  | _, _ => none

/-! ## Expressions -/

/-- Reading `e` twice costs nothing. -/
def _root_.Leanto.Verification.JE.isPath : JE → Bool
  | .var _ | .big _ _ | .bool _ | .null => true
  | .mem e _ | .idx e _ => e.isPath
  | _ => false

/-- Field `i`, named `f`, of the value `e` of a type of shape `s`. -/
def fieldE (s : Shape) (i : Nat) (f : String) (e : JE) : JE :=
  match s with
  | .opt => e
  | .pair => .idx e i
  | _ => .mem e f

/-- Constructor `t`, named `c`, with fields `ns`, at `es`. -/
def buildE (s : Shape) (t : Nat) (c : String) (ns : List String) (es : List JE) : JE :=
  match s with
  | .bool => .bool (t == 1)
  | .opt => es.headD .null
  | .nul => if ns.isEmpty then .null else .obj ns es
  | .pair => .arr es
  | .enum => .str c
  | .struct => .obj ns es
  | .union => .obj ("tag" :: ns) (.str c :: es)

def mkNot : JE → JE
  | .not e => e
  | .bool b => .bool !b
  | e => .not e
/-- The BigInt `e` as a number, when it is one already (a character, a fixed width) or a small constant. -/
def asNum (char : Bool) : JE → Option JE
  | .prim .charToNat [e] => some e
  | .prim (.uToNat w) [e] => if w = 64 then none else some e
  | .big i true => if 0 ≤ i ∧ i < 2 ^ 53 then some (.num i.toNat char) else none
  | _ => none
def isChar : JE → Bool | .prim .charToNat _ => true | _ => false
def cmpOf : Op → Option Cmp
  | .natLt => some .lt | .natLe => some .le | .natEq => some .eq | _ => none
/-- An operation; on characters and small numbers, without going through BigInt. -/
def mkPrim (o : Op) (js : List JE) : JE :=
  match o, js with
  | .charOfNat, [.big i true] => if 0 ≤ i ∧ i.toNat.isValidChar then .num i.toNat true else .prim o js
  | _, [a, b] =>
    match cmpOf o, asNum (isChar b) a, asNum (isChar a) b with
    | some c, some x, some y => .ncmp c x y
    | _, _, _ => .prim o js
  | _, _ => .prim o js

def isCond : JE → Bool | .cond .. => true | _ => false
def isB (b : Bool) : JE → Bool | .bool c => b == c | _ => false
/-- Whether `e` is `b` whatever its variables are, as `x > 3 && false` is false. -/
def always (b : Bool) : JE → Bool
  | .bool c => b == c
  | .not e => always (!b) e
  | .and x y => if b then always true x && always true y else always false x || always false y
  | .or x y => if b then always true x || always true y else always false x && always false y
  | _ => false
/-- `c ? a : b`, or something shorter. -/
def mkCond (c a b : JE) : JE :=
  if always true c then a
  else if always false c then b
  else if isB true a && isB false b then c
  else if isB false a && isB true b then mkNot c
  else if isB false b then .and c a
  else if isB true a then .or c b
  else if isB false a then .and (mkNot c) b
  else if isB true b then .or (mkNot c) a
  else .cond c a b

/-- One of two values, by which constructor `e` is; `c`: it is the first. -/
def choice (s : Shape) (e c a b : JE) : JE := if s = .bool then mkCond e b a else mkCond c a b

/-- `e`, of a type with constructors named `cs` (two or more) of shape `s`, is the first one. -/
def isFirst (s : Shape) (c0 : String) (e : JE) : Option JE :=
  match s with
  | .bool => some (mkNot e)
  | .opt | .nul => some (.isNull e)
  | .enum => some (.eqs e c0)
  | .union => some (.eqs (.mem e "tag") c0)
  | _ => none

/-- What tells the constructors of a type with names apart: the name. -/
def keyE (s : Shape) (e : JE) : Option JE :=
  match s with
  | .enum => some e
  | .union => some (.mem e "tag")
  | _ => none

/-- The variables of an arm: what reads each field. -/
def armSub (s : Shape) (e : JE) : Nat → List String → List (String × Ty) → Sub
  | i, x :: xs, (f, t) :: fs => (x, (fieldE s i f e, t)) :: armSub s e (i + 1) xs fs
  | _, _, _ => []

def litE : V → Option (JE × Ty)
  | .nat n => some (.big n true, .nat)
  | .int i => some (.big i false, .int)
  | .str s => some (.str s, .str)
  | _ => none

/-- `e` is variable `x`'s field `i`. -/
def isFieldOf (l x : String) (i : Nat) : E → Bool
  | .field l' i' (.var y) => l' == l && i' == i && y == x
  | _ => false
/-- The variable most of whose fields a struct's fields `es` are. -/
def copyOf (l : String) (es : List E) : Option String :=
  es.findSome? fun
    | .field _ _ (.var x) =>
      let n := (List.range es.length).countP fun i => match es[i]? with
        | some e => isFieldOf l x i e
        | none => false
      if 2 ≤ n ∧ es.length ≤ 2 * n ∧ n < es.length then some x else none
    | _ => none
/-- The fields from the `i`th that are not just read from `x`. -/
def changed (l x : String) : Nat → List E → List String → List JE → List (String × JE)
  | i, e :: es, n :: ns, j :: js =>
    if isFieldOf l x i e then changed l x (i + 1) es ns js else (n, j) :: changed l x (i + 1) es ns js
  | _, _, _, _ => []

/-- A value of a type: a struct most of whose fields are another's is a copy of it. -/
def conE (σ : Sub) (l : String) (d : TyDef) (t : Nat) (c : String) (ns : List String) (es : List E) (js : List JE) : JE :=
  if d.shape = .struct then
    match copyOf l es with
    | some x => match σ.lookup x with
      | some (j, t') =>
        if t' = .data l then
          let ch := changed l x 0 es ns js
          .spread j (ch.map (·.1)) (ch.map (·.2))
        else buildE d.shape t c ns js
      | none => buildE d.shape t c ns js
    | none => buildE d.shape t c ns js
  else buildE d.shape t c ns js

mutual
/-- `n`: fuel, more than the depth of the term. -/
def ex (C : Cfg) : Nat → Sub → E → Option (JE × Ty)
  | 0, _, _ => none
  | n + 1, σ, e => match e with
    | .var x => σ.lookup x
    | .lit v => litE v
    | .con l t es => do
      let d ← C.ty l
      let (c, fs) ← d.ctors[t]?
      let (js, ts) ← exs C n σ es
      if ts = fs.map (·.2) then some (if C.forms && !C.whole.contains l then conE σ l d t c (fs.map (·.1)) es js else buildE d.shape t c (fs.map (·.1)) js, .data l)
      else none
    | .field l i e => do
      let d ← C.ty l
      match d.ctors with
      | [(_, fs)] =>
        let (f, τ) ← fs[i]?
        let (j, t) ← ex C n σ e
        if t = .data l then some (fieldE d.shape i f j, τ) else none
      | _ => none
    | .prim o es => do
      let (js, ts) ← exs C n σ es
      let τ ← opTy C.D o ts
      some (mkPrim o js, τ)
    | .call f es => do
      let (ps, r) ← C.sig f
      let (js, ts) ← exs C n σ es
      if ts = ps then some (.call f js, r) else none
    | .host f es => do
      let (jf, tf) ← ex C n σ f
      let (js, ts) ← exs C n σ es
      match tf with
      | .fn _ _ =>
        let r ← tf.apply ts
        if r.isFn = false then some (.host jf r js, r) else none
      | _ => none
    | .let_ x a b => do
      let (j, t) ← ex C n σ a
      if j.isPath then ex C n ((x, (j, t)) :: σ) b else none
    | .case l s arms => do
      let d ← C.ty l
      let (j, t) ← ex C n σ s
      if t = .data l then
        match d.ctors, arms with
        | [(_, fs)], [(xs, b)] =>
          if j.isPath ∧ xs.length = fs.length then ex C n (armSub d.shape j 0 xs fs ++ σ) b else none
        | [(c0, fs0), (_, fs1)], [(xs0, b0), (xs1, b1)] =>
          if (j.isPath ∨ d.shape = .bool) ∧ xs0.length = fs0.length ∧ xs1.length = fs1.length then do
            let (j0, t0) ← ex C n (armSub d.shape j 0 xs0 fs0 ++ σ) b0
            let (j1, t1) ← ex C n (armSub d.shape j 0 xs1 fs1 ++ σ) b1
            let c ← isFirst d.shape c0 j
            if t0 = t1 ∧ (C.forms || !isCond (choice d.shape j c j0 j1)) = true then
              some (choice d.shape j c j0 j1, t0)
            else none
          else none
        | _, _ => none
      else none
def exs (C : Cfg) : Nat → Sub → List E → Option (List JE × List Ty)
  | 0, _, _ => none
  | _ + 1, _, [] => some ([], [])
  | n + 1, σ, e :: es => do
    let (j, t) ← ex C n σ e
    let (js, ts) ← exs C n σ es
    some (j :: js, t :: ts)
end

/-! ## Statements -/

/-- Where a value goes: returned (`self`: the function being written, if its body is a loop), or
assigned. -/
inductive K where
  | ret (self : Option (String × List String)) | asg (x : String)

def fin (k : K) (e : JE) : JS := match k with | .ret _ => .ret e | .asg x => .set x e

/-- `x` is in `u`, or `fns` has it: a function of the program. -/
def taken (fns : String → Bool) (u : List String) (x : String) : Bool := Names.has u x || fns x
theorem not_taken {fns u x} (h : ¬taken fns u x = true) : x ∉ u := by
  simp only [taken, Names.has_eq, Bool.or_eq_true, not_or] at h; simpa using h.1
/-- A name that is not taken, from `x`. -/
def fresh (fns : String → Bool) (u : List String) (x : String) : String :=
  if taken fns u x then ((List.range 1000).map fun i => x ++ Nat.repr (i + 2)).find? (!taken fns u ·) |>.getD x else x

mutual
/-- How big an expression is, to decide whether to write it on one line. -/
def size : JE → Nat
  | .obj _ es | .arr es | .call _ es | .prim _ es => 1 + sizes es
  | .host f _ es => 1 + size f + sizes es
  | .spread e _ es => 1 + size e + sizes es
  | .mem e _ | .idx e _ | .isNull e | .eqs e _ | .not e => 1 + size e
  | .and a b | .or a b | .ncmp _ a b => 1 + size a + size b
  | .cond a b c => 3 + size a + size b + size c
  | _ => 1
def sizes : List JE → Nat
  | [] => 0
  | e :: es => size e + sizes es
end

/-- Some call of `f` is in tail position. -/
def tailOf (f : String) : Nat → E → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .call g _ => f == g
    | .let_ _ _ b => tailOf f n b
    | .case _ _ arms => arms.any fun a => tailOf f n a.2
    | _ => false

def mentions (p : String) : Nat → JE → Bool
  | 0, _ => true
  | n + 1, e => match e with
    | .var x => p == x
    | .big _ _ | .str _ | .bool _ | .null | .num _ _ => false
    | .obj _ es | .arr es | .call _ es | .prim _ es => es.any (mentions p n)
    | .host f _ es => mentions p n f || es.any (mentions p n)
    | .spread e _ es => mentions p n e || es.any (mentions p n)
    | .mem e _ | .idx e _ | .isNull e | .eqs e _ | .not e => mentions p n e
    | .and a b | .or a b | .ncmp _ a b => mentions p n a || mentions p n b
    | .cond a b c => mentions p n a || mentions p n b || mentions p n c

def isVar (p : String) : JE → Bool | .var x => p == x | _ => false
/-- `p = e` for each, as if at once, and then the next turn of the loop: one still read by a later
`e` is kept in a temporary until the end. -/
def assigns (fns : String → Bool) (T : List (String × Ty)) (u : List String) (late : List (String × String)) : List (String × JE) → Option (List JS)
  | [] => some (late.map (fun p => .set p.1 (.var p.2)) ++ [.cont])
  | (p, e) :: r =>
    if isVar p e then assigns fns T u late r
    else if r.any fun q => mentions p 100 q.2 then
      let t := fresh fns u (p ++ "_")
      if taken fns u t then none else (assigns fns T (t :: u) (late ++ [(p, t)]) r).map (.const t ((T.lookup p).getD .nat) e :: ·)
    else (assigns fns T u late r).map (.set p e :: ·)

mutual
/-- What a statement declares that a language may write beside what comes after it: not what is in the arms of a test. -/
def declaresS : JS → List String
  | .const x _ _ | .decl x _ => [x]
  | .block b => declares b
  | _ => []
def declares : List JS → List String
  | [] => []
  | s :: ss => declaresS s ++ declares ss
end
/-- The value of `a`, as `r` writes it, for `body`: named unless it is a path. What its block declares has other names than what
comes after: in Rust both are in one scope. -/
def bindC (fns : String → Bool) (u : List String) (x : String) (r : Option (JE × Ty))
    (blk : List String → String → Option (List JS × Ty))
    (body : List String → JE → Ty → Option (List JS × Ty)) : Option (List JS × Ty) :=
  match r with
  | some (j, t) =>
    if j.isPath then body u j t
    else
      let y := fresh fns u x
      if taken fns u y then none else do
        let (ss, t') ← body (y :: u) (.var y) t
        some (.const y t j :: ss, t')
  | none =>
    let y := fresh fns u x
    if taken fns u y then none else do
      let (s, t) ← blk (y :: u) y
      let (ss, t') ← body (declares s ++ y :: u) (.var y) t
      some (.decl y t :: .block s :: ss, t')

/-- A case written as one expression: when it is small, and is not where a loop goes round. -/
def isShort (r : Option (JE × Ty)) (k : K) (tail : String → Bool) : Bool :=
  match r, k with
  | some (j, _), .ret (some (f, _)) => decide (size j ≤ 22) && !tail f
  | some (j, _), _ => decide (size j ≤ 22)
  | none, _ => false

mutual
def st (C : Cfg) : Nat → K → List String → Sub → E → Option (List JS × Ty)
  | 0, _, _, _, _ => none
  | n + 1, k, u, σ, e =>
    let plain := (ex C n σ e).map fun (j, t) => ([fin k j], t)
    match e with
    | .let_ x a b =>
      bindC C.isFn u x (ex C n σ a) (fun u y => st C n (.asg y) u σ a) fun u j t => st C n k u ((x, (j, t)) :: σ) b
    | .case l s arms =>
      if isShort (ex C n σ e) k (fun f => tailOf f n e) then plain else do
      let d ← C.ty l
      let go := fun (u : List String) (j : JE) (t : Ty) =>
        if t = .data l then
          match d.ctors, arms with
          | [(_, fs)], [(xs, b)] =>
            if xs.length = fs.length then st C n k u (armSub d.shape j 0 xs fs ++ σ) b else none
          | [(c0, fs0), (_, fs1)], [(xs0, b0), (xs1, b1)] =>
            if xs0.length = fs0.length ∧ xs1.length = fs1.length then do
              let (a0, t0) ← st C n k u (armSub d.shape j 0 xs0 fs0 ++ σ) b0
              let (a1, t1) ← st C n k u (armSub d.shape j 0 xs1 fs1 ++ σ) b1
              let c ← isFirst d.shape c0 j
              if t0 = t1 then
                -- (one of them is never run)
                if always true c then some (a0, t0) else if always false c then some (a1, t0) else
                match k with
                | .ret _ => if a0.length ≤ a1.length then some (.ifS c a0 [] :: a1, t0) else some (.ifS (mkNot c) a1 [] :: a0, t0)
                | .asg _ => some ([.ifS c a0 a1], t0)
              else none
            else none
          | cs, _ => do
            let (as, t) ← arms' C n k u σ d.shape cs arms j
            let key ← keyE d.shape j
            let (_, last) ← as.getLast?
            some ([.switch key as.dropLast last], t)
        else none
      if d.shape = .bool then
        match ex C n σ s with
        | some (j, t) => go u j t
        | none => bindC C.isFn u "c" none (fun u y => st C n (.asg y) u σ s) go
      else bindC C.isFn u "m" (ex C n σ s) (fun u y => st C n (.asg y) u σ s) go
    | .call f es =>
      match k with
      | .ret (some (g, ps)) =>
        if f = g then do
          let (pts, r) ← C.sig f
          let (js, ts) ← exs C n σ es
          if ts = pts ∧ js.length = ps.length then (assigns C.isFn (ps.zip pts) u [] (ps.zip js)).map (·, r) else none
        else plain
      | _ => plain
    | _ => plain
/-- Each arm's statements, by its constructor's name. -/
def arms' (C : Cfg) : Nat → K → List String → Sub → Shape → List (String × List (String × Ty)) →
    List (List String × E) → JE → Option (List (String × List JS) × Ty)
  | 0, _, _, _, _, _, _, _ => none
  | n + 1, k, u, σ, s, (c, fs) :: cs, (xs, b) :: arms, j =>
    if xs.length = fs.length then do
      let (a, t) ← st C n k u (armSub s j 0 xs fs ++ σ) b
      if cs.isEmpty && arms.isEmpty then some ([(c, a)], t)
      else do
        let (as, t') ← arms' C n k u σ s cs arms j
        if t = t' then some ((c, a) :: as, t) else none
    else none
  | _, _, _, _, _, _, _, _ => none
end

/-! ## Programs -/

def okShape (D : Types) (d : TyDef) : Bool :=
  (d.ctors.map (·.1)).Nodup && d.ctors.all (fun c => (c.2.map (·.1)).Nodup && !(c.2.map (·.1)).contains "tag") &&
  match d.shape, d.ctors with
  | .bool, cs => cs == boolDef.ctors
  | .opt, [(_, []), (_, [(_, t)])] => match t with
    | .data l => match typeAt D l with
      | some d => !(d.shape == .opt || d.shape == .nul)
      | none => false
    | _ => true
  | .nul, [(_, []), (_, _ :: _)] => true
  | .pair, [_] | .struct, [_] => true
  | .enum, cs => cs.all (·.2.isEmpty)
  | .union, _ => true
  | _, _ => false

/-- A function: its parameters, each with the JavaScript name it gets, and its code. -/
def fnJS (C : Cfg) (fuel : Nat) (f : String) (ps : List String) (e : E) : Option JFn := do
  let (ts, r) ← C.sig f
  let loop := tailOf f fuel e
  let σ : Sub := ps.zip ((ps.map JE.var).zip ts)
  if ps.length = ts.length ∧ ps.Nodup then
    let (b, t) ← st C fuel (.ret (if loop then some (f, ps) else none)) ps σ e
    if t = r then some ⟨ps, loop, b⟩ else none
  else none

def fnsJS (C : Cfg) (fuel : Nat) : Prog → Option JProg
  | [] => some []
  | (f, ps, e) :: P => do
    let g ← fnJS C fuel f ps e
    some ((f, g) :: (← fnsJS C fuel P))

/-- How deep in one another a function's expressions can be: an argument of an operator is up to three levels down. -/
def levels : Nat := 1000

def toJS (C : Cfg) (P : Prog) : Option JProg :=
  if C.D.all (fun (_, d) => okShape C.D d) then fnsJS C levels P else none

end Leanto.Verification.ToJS
