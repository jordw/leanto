import Leanto.Backend.Go.GoTree
import Leanto.Backend.Flow.Stmts
/-!
# Go's statements

What Go does in its own way where the shared `sts` (Flow/Stmts.lean) writes statements.
-/
namespace Leanto.Backend.Go.Stmts
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read Leanto.Backend.Tree
open Tree (Cx keeps uses usesS putsS sameSs sequence mention Arm merge)
open Flow hiding Cx

/-- What `r` writes, and before it. -/
def write (r : Tree.Rec) : Write := fun c sure t e => (r c sure t e { taken := c.taken }).map fun (x, o) => (o.taken, o.before, x)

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
  let arms ← cs.mapM (Tree.swArm go c e kt y tagged)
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

end Leanto.Backend.Go.Stmts
