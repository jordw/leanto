import Leanto.Backend.Go.GoTree
import Leanto.Backend.Flow.Stmts
/-!
# Go's statements

What Go does in its own way where the shared `sts` (Flow/Stmts.lean) writes statements.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read Leanto.Backend.Tree
open Flow hiding Cx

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
  | .decl _ _ none | .cont => false
  | .block b | .loop b => usesS x b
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
/-- `mayUse`: the statements after a declaration, and a mention of the variable if they have none. -/
def mention (y : String) (ss : List S) : List S := if usesS y ss then ss else .decl "_" "" (some (.id y)) :: ss
/-- What a case is for, what it does, and whether it uses the value's name. -/
abbrev Arm := List String × List S × Bool
def merge (as : List Arm) : List Arm := as.foldl (init := []) fun gs (ns, b, used) =>
  if !used && gs.any (fun g => !g.2.2 && sameSs g.2.1 b) then gs.map fun g => if !g.2.2 && sameSs g.2.1 b then (g.1 ++ ns, g.2) else g
  else gs ++ [(ns, b, used)]
/-- What a case does; `y`: the value's name in it, if its constructor has a type. -/
def swArm (go : Flow.Go) (c : Cx) (e : JE) (kt : Ty) (y : String) (tagged : Bool) (p : String × List JS) : Option Arm :=
  if tagged then do
    let q ← key e
    let ss ← go { c with facts := (q, kt, p.1, some y) :: c.facts, taken := y :: c.taken } false p.2 >>= keeps y
    some ([p.1], ss, usesS y ss)
  else do let ss ← go c false p.2; some ([p.1], ss, false)

/-- What `r` writes, and before it. -/
def write (r : Rec) : Write := fun c sure t e => (r c sure t e { taken := c.taken }).map fun (x, o) => (o.taken, o.before, x)

section
variable (ex : Write) (go : Flow.Go)
/-- `b`, where the values at `es` whose constructors `c'` knows and `c` doesn't get names, if they are used. -/
def settle (c : Cx) (last : Bool) (b : List JS) : Cx → List (List String) → List JE → Option (List S)
  | c', _, [] => go c' last b
  | c', seen, e :: es => match key e, (ty c e) with
    | some p, some t => match c.data t with
      | some d => if seen.contains p || d.shape != .union || (c.known t d e).isSome then settle c last b c' (p :: seen) es else match c'.known t d e with
        | none => settle c last b c' (p :: seen) es
        | some (k, _) => do
          let y := c'.free c'.taken (c.hint e)
          let (_, _, x) ← ex c' false t e
          let ss ← settle c last b { c' with facts := (p, t, k, some y) :: c'.facts, taken := y :: c'.taken } (p :: seen) es >>= keeps y
          if usesS y ss then some (.decl y "" (some (.cast (c.ctor d k) x)) :: ss) else some ss
      | none => settle c last b c' seen es
    | _, _ => settle c last b c' seen es
/-- `b` where each of the tests `qs` came out as said. -/
def assuming (c : Cx) (last : Bool) (qs : List (Bool × JE)) (b : List JS) : Option (List S) :=
  settle ex go c last b (qs.foldl (fun c (v, q) => c.learn v q) c) [] (qs.flatMap fun (v, q) => let s := says v q; (s.1 ++ s.2).map (·.1))
def testPlain (c : Cx) (q : JE) (a : List JS) (b : List S) : Option (List String × List S) := do
  let (l, p, x) ← ex c true boolTy q
  let a ← assuming ex go { c with taken := l } false [(true, q)] a
  some (l, p ++ [.ifS x a b])
/-- `if q { a } else { b }`; a value whose constructor `q` tests is named as that constructor's. -/
def test (c : Cx) (q : JE) (a : List JS) (b : List S) : Option (List String × List S) := match q with
  | .eqs (.mem e "tag") n => do
    let t ← ty c e; let d ← c.data t; let p ← key e
    if (c.known t d e).isSome then testPlain ex go c q a b else if (d.ctors.lookup n).isNone then none else do
      let y := c.free c.taken (c.hint e)
      let (_, _, x) ← ex c false t e
      let a ← go { c with facts := (p, t, n, some y) :: c.facts, taken := y :: c.taken } false a >>= keeps y
      some (c.taken, [.block [.ifS (.isA x [c.ctor d n] (if usesS y a then some y else none)) a b]])
  | _ => testPlain ex go c q a b
/-- `switch` on `x`, which is what `e` gives, or tells its constructor. -/
def swBody (c : Cx) (last : Bool) (k e : JE) (tagged : Bool) (kt : Ty) (data : Data) (x : X) (cs : List (String × List JS)) (d rest : List JS) : Option (List S) := do
  let y := c.free c.taken (c.hint e)
  let dl ← assuming ex go (if tagged then { c with taken := y :: c.taken } else c) false (cs.map fun (n, _) => (false, .eqs k n)) d
  let arms ← cs.mapM (swArm go c e kt y tagged)
  if !decide (cs.map (·.1)).Nodup || cs.any (fun (n, _) => (data.ctors.lookup n).isNone) then none else do
  let more ← go (c.past (.switch k cs d)) last rest
  let arms := arms.filter fun a => a.2.2 || !sameSs a.2.1 dl
  match arms, cs.filter (fun (n, _) => arms.any (·.1 == [n])) with
  | [], _ => some (sequence dl more)
  | [_], (n, b) :: _ =>
    if TypeScript.leaves b && rest.isEmpty then (test ex go c (.eqs k n) b []).map (·.2 ++ dl) else (test ex go c (.eqs k n) b dl).map (·.2 ++ more)
  | arms, _ =>
    let body (ss : List S) : List S := if arms.any (·.2.2) then .decl y "" (some x) :: ss else ss
    some (.switch x ((merge arms).map fun (ns, ss, _) => (ns.map fun n => .id (c.ctor data n), none, body ss)) (some (body dl)) :: more)
def swOn (c : Cx) (last : Bool) (k e : JE) (tagged : Bool) (cs : List (String × List JS)) (d rest : List JS) : Option (List S) := do
  let kt ← ty c e; let data ← c.data kt
  let (l, p, x) ← ex c true kt e
  let ss ← swBody ex go { c with taken := l } last k e tagged kt data x cs d rest
  some (p ++ ss)
end
def how : How where
  inner := false
  first y _ x ss := if usesS y ss then some (.decl y "" (some x) :: ss) else if putsS y ss then none else some (.decl "_" "" (some x) :: ss)
  decl go c last x y u b := match b with
    | .block a :: b => if giving x a then do
        let c := { c.forget x with vars := (x, y, u) :: c.vars, unset := x :: c.unset }
        let a' ← go c false a
        let b ← go (c.past (.block a)) last b
        some (.decl y "" none :: sequence a' (mention y b))
      else none
    | _ => none
  set y x := if sameX x (.id y) then [] else [.set y x]
  seq _ a b := some (sequence a b)
  within := assuming
  test ex go c _ := test ex go c
  switch ex go c last k cs d b := match k with
    | .mem e "tag" => swOn ex go c last k e true cs d b
    | k => swOn ex go c last k k false cs d b

/-- A function's body; `c` has the names and the types of all its variables. -/
abbrev fn (fuel : Nat) (c : Cx) (name : String) (f : JFn) (ts : List Ty) (r : Ty) : Option Fun := Flow.fn (fun n => write (ex n)) how fuel c name f ts r

end Leanto.Backend.Go.Tree
