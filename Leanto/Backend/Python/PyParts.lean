import Leanto.Backend.File
import Leanto.Backend.TypeScript.TSTree
/-!
# Naming a part that is tested

`x[1] is None` narrows `x[1]` for a type checker only until `x` is given a new value, and mypy loses the narrowing across a
loop's later tests and branches that give `x` one. A part of a variable that a test looks at, that the code goes on to use, and
whose variable the code changes, is read into a name first. `parted` does that to the proved tree; the printer and the proofs
both use it.
-/
namespace Leanto.Backend.Python.Parts
open Leanto.Core Leanto.Verification Leanto.Backend.Tree
open Leanto.Backend.TypeScript (leaves)

/-- The values that a condition tests before anything else. -/
def looked : JE → List JE
  | .isNull e | .eqs (.mem e "tag") _ => [e]
  | .not x | .and x _ | .or x _ => looked x
  | _ => []
def rootOf : JE → Option String | .var x => some x | .mem e _ | .idx e _ => rootOf e | _ => none

mutual
/-- `e` reads the part at the path `k`. -/
def reads (k : List String) (e : JE) : Bool := key e == some k || match e with
  | .ncmp _ a b | .and a b | .or a b => reads k a || reads k b
  | .obj _ es | .arr es | .call _ es | .prim _ es => readsL k es
  | .host e _ es | .spread e _ es => reads k e || readsL k es
  | .mem e _ | .idx e _ | .isNull e | .eqs e _ | .not e => reads k e
  | .cond q a b => reads k q || reads k a || reads k b
  | _ => false
def readsL (k : List String) : List JE → Bool | [] => false | e :: es => reads k e || readsL k es
end
mutual
def reads1 (k : List String) : JS → Bool
  | .const _ _ e | .set _ e | .ret e => reads k e
  | .block b => readsS k b
  | .ifS q a b => reads k q || readsS k a || readsS k b
  | .switch e cs d => reads k e || readsC k cs || readsS k d
  | _ => false
def readsS (k : List String) : List JS → Bool | [] => false | s :: ss => reads1 k s || readsS k ss
def readsC (k : List String) : List (String × List JS) → Bool | [] => false | (_, b) :: cs => readsS k b || readsC k cs
end
mutual
def declared1 : JS → List String
  | .const x _ _ | .decl x _ => [x]
  | .block b => declared b
  | .ifS _ a b => declared a ++ declared b
  | .switch _ cs d => declaredC cs ++ declared d
  | _ => []
def declared : List JS → List String | [] => [] | s :: ss => declared1 s ++ declared ss
def declaredC : List (String × List JS) → List String | [] => [] | (_, b) :: cs => declared b ++ declaredC cs
end
mutual
/-- `e`, with `n` for the part at the path `k`. -/
def renameE (k : List String) (n : String) (e : JE) : JE :=
  if key e = some k then .var n else match e with
  | .ncmp o a b => .ncmp o (renameE k n a) (renameE k n b)
  | .obj fs es => .obj fs (renameL k n es)
  | .arr es => .arr (renameL k n es)
  | .spread e fs es => .spread (renameE k n e) fs (renameL k n es)
  | .mem e f => .mem (renameE k n e) f
  | .idx e i => .idx (renameE k n e) i
  | .isNull e => .isNull (renameE k n e)
  | .eqs e s => .eqs (renameE k n e) s
  | .not e => .not (renameE k n e)
  | .and a b => .and (renameE k n a) (renameE k n b)
  | .or a b => .or (renameE k n a) (renameE k n b)
  | .cond q a b => .cond (renameE k n q) (renameE k n a) (renameE k n b)
  | .call f es => .call f (renameL k n es)
  | .host f t es => .host (renameE k n f) t (renameL k n es)
  | .prim o es => .prim o (renameL k n es)
  | e => e
def renameL (k : List String) (n : String) : List JE → List JE | [] => [] | e :: es => renameE k n e :: renameL k n es
end
mutual
/-- `ss`, with `n` for the part at the path `k` of `v`, up to where `v` has a new value; and whether what comes after them runs
with the old `v` still. -/
def renameS (k : List String) (n v : String) : List JS → List JS × Bool
  | [] => ([], true)
  | s :: ss => match rename1 k n v s with
    | (s, true) => match renameS k n v ss with | (ss, ok) => (s :: ss, ok)
    | (s, false) => (s :: ss, false)
def rename1 (k : List String) (n v : String) : JS → JS × Bool
  | .const x t e => (.const x t (renameE k n e), x != v)
  | .decl x t => (.decl x t, x != v)
  | .set x e => (.set x (renameE k n e), x != v)
  | .ret e => (.ret (renameE k n e), false)
  | .cont => (.cont, false)
  | .block b => match renameS k n v b with | (b, ok) => (.block b, ok)
  | .ifS q a b => match renameS k n v a, renameS k n v b with
    | (a', ca), (b', cb) => (.ifS (renameE k n q) a' b', (ca || leaves a) && (cb || leaves b))
  | .switch e cs d => match renameC k n v cs, renameS k n v d with
    | (cs', cc), (d', cd) => (.switch (renameE k n e) cs' d', cc && (cd || leaves d))
def renameC (k : List String) (n v : String) : List (String × List JS) → List (String × List JS) × Bool
  | [] => ([], true)
  | (m, b) :: cs => match renameS k n v b, renameC k n v cs with
    | (b', cb), (cs', cc) => ((m, b') :: cs', (cb || leaves b) && cc)
end

/-- The part `p` of type `t`, as a variable of the tree: no variable that the tree has has such a name. -/
def nameOf (vars : List String) (k : List String) (t : Ty) : String := freeFrom vars (".".intercalate k.reverse ++ ":" ++ t.key) 100 1
/-- When the first statement tests a part that the code goes on to use and to change the variable of, the statements with that
part read into a variable first. `vars`: those that there are. -/
def parted (typeOf : JE → Option Ty) (vars : List String) : List JS → Option (List JS)
  | [] => none
  | s :: rest => do
    let (seen, inside) : List JE × List JS := match s with
      | .ifS q a b => (looked q, a ++ b)
      | .switch (.mem e "tag") cs d => ([e], cs.flatMap (·.2) ++ d)
      | _ => ([], [])
    let pick (p : JE) : Bool := match p, rootOf p, key p with
      | .mem .., some v, some k | .idx .., some v, some k => (sets inside).contains v && readsS k (inside ++ rest)
      | _, _, _ => false
    let p ← seen.find? pick
    let v ← rootOf p; let k ← key p; let t ← typeOf p
    let n := nameOf vars k t
    if vars.contains n || (declared (s :: rest)).contains n || (sets (s :: rest)).contains n then none else
    some (.const n t p :: (renameS k n v (s :: rest)).1)

end Leanto.Backend.Python.Parts
