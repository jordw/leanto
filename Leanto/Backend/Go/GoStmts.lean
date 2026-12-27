import Leanto.Backend.Go.GoTree
import Leanto.Backend.Flow.BodyWrite
import Leanto.Backend.Flow.Cases
import Leanto.Backend.File
/-!
# Go's statements

How Go puts code together (`code`), and how it writes a test and a `switch` (`splits`): the rest is Flow/BodyWrite.lean's.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read Leanto.Backend.Tree

mutual
/-- Whether `e` mentions the variable `x`. -/
def uses (x : String) : X → Bool
  | .id y => y == x
  | .int .. | .chr _ | .str _ | .sym _ | .cls _ => false
  | .un _ e | .mem e _ | .cast _ e | .isNull e | .dots e | .kw _ e | .isA e _ _ => uses x e
  | .bin _ a b | .idx a b => uses x a || uses x b
  | .cond a b c | .slice a b c => uses x a || uses x b || uses x c
  | .call f es => uses x f || usesL x es
  | .tup es | .arr es | .new _ es => usesL x es
  | .obj _ fs => usesF x fs
def usesL (x : String) : List X → Bool | [] => false | e :: es => uses x e || usesL x es
def usesF (x : String) : List (String × X) → Bool | [] => false | (_, e) :: es => uses x e || usesF x es
end
mutual
def uses1 (x : String) : S → Bool
  | .decl _ _ (some e) | .set _ e | .ret e | .run e => uses x e
  | .setF y _ e => y == x || uses x e
  | .decl _ _ none | .cont | .brk => false
  | .setAt y i e => y == x || uses x i || uses x e
  | .block b | .loop b => usesS x b
  | .whileS q b => uses x q || usesS x b
  | .ifS q a b => uses x q || usesS x a || usesS x b
  | .switch e cs none => uses x e || usesC x cs
  | .switch e cs (some d) => uses x e || usesC x cs || usesS x d
def usesS (x : String) : List S → Bool | [] => false | s :: ss => uses1 x s || usesS x ss
def usesC (x : String) : List (List X × Option String × List S) → Bool | [] => false | (_, _, b) :: cs => usesS x b || usesC x cs
end
mutual
/-- Whether `x` gets a new value, which isn't a use of it. -/
def puts1 (x : String) : S → Bool
  | .set y _ => y == x
  | .block b | .loop b => putsS x b
  | .ifS _ a b => putsS x a || putsS x b
  | .switch _ cs none => putsC x cs
  | .switch _ cs (some d) => putsC x cs || putsS x d
  | _ => false
def putsS (x : String) : List S → Bool | [] => false | s :: ss => puts1 x s || putsS x ss
def putsC (x : String) : List (List X × Option String × List S) → Bool | [] => false | (_, _, b) :: cs => putsS x b || putsC x cs
end
mutual
def sameS : S → S → Bool
  | .decl x _ e, .decl y _ f => x == y && sameO e f
  | .set x e, .set y f => x == y && sameX e f
  | .setF x f e, .setF y g e' => x == y && f == g && sameX e e'
  | .ret e, .ret f | .run e, .run f => sameX e f
  | .cont, .cont => true
  | .block a, .block b | .loop a, .loop b => sameSs a b
  | .ifS p a b, .ifS q a' b' => sameX p q && sameSs a a' && sameSs b b'
  | .switch e cs none, .switch f cs' none => sameX e f && sameCs cs cs'
  | .switch e cs (some d), .switch f cs' (some d') => sameX e f && sameCs cs cs' && sameSs d d'
  | _, _ => false
/-- One text, but for types. -/
def sameSs : List S → List S → Bool
  | [], [] => true
  | a :: as, b :: bs => sameS a b && sameSs as bs
  | _, _ => false
def sameCs : List (List X × Option String × List S) → List (List X × Option String × List S) → Bool
  | [], [] => true
  | (ls, _, a) :: as, (ks, _, b) :: bs => sameL ls ks && sameSs a b && sameCs as bs
  | _, _ => false
end

/-- `ss`, which are to give `y` no new value: it is no variable of the proved tree. -/
def keeps (y : String) (ss : List S) : Option (List S) := if putsS y ss then none else some ss
/-- The names that some statements declare, not inside anything. -/
def declared (ss : List S) : List String := ss.filterMap fun | .decl x _ _ => if x == "_" then none else some x | _ => none
/-- Some statements, then others: a block only if both declare some name. -/
def sequence (a b : List S) : List S := if (declared a).any (declared b).contains then .block a :: b else a ++ b
def blank (y : String) : S := .decl "_" "" (some (.id y))
/-- `b` after `y := x`. Go refuses a variable that nothing uses. -/
def first (y : String) (x : X) (b : List S) : List S :=
  if usesS y b then .decl y "" (some x) :: b else if putsS y b then .decl y "" (some x) :: blank y :: b else .decl "_" "" (some x) :: b
/-- `mayUse`: a mention of `y` after the statement that gives it its value, if what comes then has none. -/
def mention (y : String) : List S → List S
  | [] => [blank y]
  | s :: ss => if puts1 y s then s :: (if usesS y ss then ss else blank y :: ss) else s :: mention y ss
/-- The variables that some statements declare, the last first. -/
def news (ss : List S) : List String :=
  (ss.filterMap fun | .decl x _ none => some x | .decl x _ (some _) => if x == "_" then none else some x | _ => none).reverse

/-- Go's code. An expression comes with the statements before it. -/
@[reducible] def code : Flow.Body.Code where
  B := List S
  X := List S × X
  empty := []
  names x := news x.1
  inner := false
  letE _ y x b := x.1 ++ first y x.2 b
  letN _ y b := .decl y "" none :: mention y b
  assign y x b := x.1 ++ if sameX x.2 (.id y) then b else .set y x.2 :: b
  ret x := x.1 ++ [.ret x.2]
  cont := [.cont]
  seq := sequence
  tail := false
  value _ := []
  letB _ a b := a ++ b
/-- Statements, where that is known. -/
abbrev To := Cx → Option (List S)
/-- What a case is for, what it does, and whether it uses the value's name. -/
abbrev Arm := List String × List S × Bool
/-- Whether two cases are written alike, and neither uses that name. -/
def alike (a b : List S × Bool) : Bool := !a.2 && !b.2 && sameSs a.1 b.1
/-- What a case does; `y`: the value's name in it, if its constructor has a type. -/
def swArm (c : Cx) (e : JE) (kt : Ty) (y : String) (tagged : Bool) (p : String × To) : Option Arm :=
  if tagged then do
    let q ← key e
    let ss ← p.2 { c with facts := (q, kt, p.1, some y) :: c.facts, taken := y :: c.taken } >>= keeps y
    some ([p.1], ss, usesS y ss)
  else do let ss ← p.2 c; some ([p.1], ss, false)

/-- What `r` writes, and before it; and what it writes where nothing can go before it. -/
def before (r : Rec) (c : Cx) (t : Ty) (e : JE) : Option (List S × X) := (r c true t e { taken := c.taken }).map fun (x, o) => (o.before, x)
def bare (r : Rec) (c : Cx) (t : Ty) (e : JE) : Option X := (r c false t e { taken := c.taken }).map (·.1)

section
variable (r : Rec)
/-- `b`, where the values at `es` whose constructors `c'` knows and `c` doesn't get names, if they are used. -/
def settle (c : Cx) (b : To) : Cx → List (List String) → List JE → Option (List S)
  | c', _, [] => b c'
  | c', seen, e :: es => match key e, (ty c e) with
    | some p, some t => match c.data t with
      | some d => if seen.contains p || d.shape != .union || (c.known t d e).isSome then settle c b c' (p :: seen) es else match c'.known t d e with
        | none => settle c b c' (p :: seen) es
        | some (k, _) => do
          let y := c'.other c'.taken (c.hint e)
          let x ← bare r c' t e
          let ss ← settle c b { c' with facts := (p, t, k, some y) :: c'.facts, taken := y :: c'.taken } (p :: seen) es >>= keeps y
          if usesS y ss then some (.decl y "" (some (.cast (c.ctor d k) x)) :: ss) else some ss
      | none => settle c b c' seen es
    | _, _ => settle c b c' seen es
def learns (c : Cx) (qs : List (Bool × JE)) : Cx := qs.foldl (fun c (v, q) => c.learn v q) c
/-- `b` where each of the tests `qs` came out as said. -/
def assuming (c : Cx) (qs : List (Bool × JE)) (b : To) : Option (List S) :=
  settle r c b (learns c qs) [] (qs.flatMap fun (v, q) => let s := says v q; (s.1 ++ s.2).map (·.1))
/-- `if q { a } else { b }`, and the names that it needs before it. -/
def testPlain (c : Cx) (q : JE) (a : To) (b : List S) : Option (List String × List S) := do
  let (p, x) ← before r c boolTy q
  let a ← assuming r (Body.uses (news p) c) [(true, q)] a
  some (news p, p ++ [.ifS x a b])
/-- The same; a value whose constructor `q` tests is named as that constructor's. -/
def test (c : Cx) (q : JE) (a : To) (b : List S) : Option (List String × List S) := match q with
  | .eqs (.mem e "tag") n => do
    let t ← ty c e; let d ← c.data t; let p ← key e
    if (c.known t d e).isSome then testPlain r c q a b else if (d.ctors.lookup n).isNone then none else do
      let y := c.other c.taken (c.hint e)
      let x ← bare r c t e
      let a ← a { c with facts := (p, t, n, some y) :: c.facts, taken := y :: c.taken } >>= keeps y
      some ([], [.block [.ifS (.isA x [c.ctor d n] (if usesS y a then some y else none)) a b]])
  | _ => testPlain r c q a b
def branch (c : Cx) (q : JE) (yes no : To) (rest : List String → Option (List S)) : Option (List S) := do
  let b ← assuming r c [(false, q)] no
  let (ns, s) ← test r c q yes b
  some (s ++ (← rest ns))
def guard (c : Cx) (q : JE) (yes no : To) : Option (List S) := do
  let (ns, s) ← test r c q yes []
  some (s ++ (← assuming r (Body.uses ns c) [(false, q)] no))
/-- `switch` on `x`, which is what `e` gives, or tells its constructor. -/
def swBody (out : String → Bool) (c : Cx) (k e : JE) (tagged : Bool) (kt : Ty) (data : Data) (x : X) (cs : List (String × To)) (d : To) (more : List S) : Option (List S) := do
  let y := c.other c.taken (c.hint e)
  let dl ← assuming r (if tagged then { c with taken := y :: c.taken } else c) (cs.map fun (n, _) => (false, .eqs k n)) d
  let arms ← cs.mapM (swArm c e kt y tagged)
  if cs.any (fun (n, _) => (data.ctors.lookup n).isNone) then none else
  let arms := arms.filter fun a => !alike a.2 (dl, false)
  match arms, cs.filter (fun (n, _) => arms.any (·.1 == [n])) with
  | [], _ => some (sequence dl more)
  | [_], (n, b) :: _ => if out n then (test r c (.eqs k n) b []).map (·.2 ++ dl) else (test r c (.eqs k n) b dl).map (·.2 ++ more)
  | arms, _ =>
    let body (ss : List S) : List S := if arms.any (·.2.2) then .decl y "" (some x) :: ss else ss
    some (.switch x ((Flow.merge alike arms).map fun (ns, ss, _) => (ns.map fun n => .id (c.ctor data n), none, body ss)) (some (body dl)) :: more)
def swOn (out : String → Bool) (c : Cx) (k e : JE) (tagged : Bool) (cs : List (String × To)) (d : To) (rest : List String → Option (List S)) : Option (List S) := do
  let kt ← ty c e; let data ← c.data kt
  let (p, x) ← before r c kt e
  let more ← rest (news p)
  some (p ++ (← swBody r out (Body.uses (news p) c) k e tagged kt data x cs d more))
end
/-- `r`: what writes the expressions. -/
def splits (r : Rec) : Body.Splits String code where
  branch _ := branch r
  guard _ := guard r
  cases last lv _ _ c _ k cs d rest := let out n := last && lv n; match k with
    | .mem e "tag" => swOn r out c k e true cs d rest
    | k => swOn r out c k k false cs d rest

/-- The name in `N` of a variable, or, if that is in use, one that isn't; what is no variable gets a name like `like' x`, which isn't in `N` either. -/
def naming (like' : String → String) (N : List (String × String × Ty)) (l : List String) (x : String) : String :=
  let other (_ : Unit) := let l := l ++ N.map (·.2.1); freeFrom l (like' x) (l.length + 1) 1
  match l with
  | "" :: _ => other ()
  | _ => match Names.look x N with
    | some (y, _) => if Names.has l y then other () else y
    | none => other ()

/-- The body of a function that gives a `T`, or some statements of it. -/
def write (T : Ty) (n : Nat) : Body.GoOf String code := Body.sts T (fun n => before (ex n)) (Body.branches (fun n => splits (ex n)) (fun n => before (ex n)) Body.nothing) n
/-- A function of type `ts → r`. -/
def fn (fuel : Nat) (c : Cx) (name : String) (f : JFn) (ts : List Ty) (r : Ty) : Option Fun :=
  (Body.fnBody (write r fuel) c f ts).map fun (ps, b) => ⟨name, ps.map (·, ""), if f.loop then [.loop b] else b⟩

end Leanto.Backend.Go.Tree
