import Leanto.Frontend.Translate
import Leanto.Verification.ToJSProof
/-! The types of a program, for every language: which of them are the user's, and the shapes that `toJS` gives their values, which all
languages are printed from. -/
namespace Leanto.Backend
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS

/-- The types of users' own that `t` mentions, after those they mention. -/
partial def userTypes (t : Expr) (seen : Array Name) (within : List Name := []) : MetaM (Array Name) := do
  let t ← whnfR (noId t)
  let mut seen := seen
  for a in ← typeArgs t do seen ← userTypes a seen within
  let some c := t.getAppFn.constName? | return seen
  if c.getRoot ∈ [`Nat, `Int, `String, `Bool, `List, `Array, `Option, `Prod, `Char, `UInt8, `UInt16, `UInt32, `UInt64] ||
    c == ``Map || c == ``Set || seen.contains c || within.contains c then return seen
  let some (.inductInfo iv) := (← getEnv).find? c | return seen
  for cn in iv.ctors do
    seen ← forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let mut s := seen
      for y in ys do
        let yt ← inferType y
        unless yt.isAppOf c || (← isProp yt) do s ← userTypes yt s (c :: within)
      return s
  return seen.push c

/-- How a type's values are written. -/
def shapeOf (t : TyInfo) : Shape :=
  if t.lean.isAppOf ``List || t.lean.isAppOf ``Map then .nul
  else if t.lean.isAppOf ``Option then .opt
  else if t.lean.isAppOf ``Prod then .pair
  else match t.ctors with
    | cs => if cs.all (·.2.isEmpty) then .enum else if cs.length == 1 then .struct else .union

/-- An option of a type that has `null` itself is `null` or a box. -/
def isBoxed (st : St) (t : TyInfo) : Bool := t.lean.isAppOf ``Option && match t.ctors with
  | [_, (_, [(_, .data l)])] => st.types.any fun t' => t'.label == l && (shapeOf t' matches .opt | .nul)
  | _ => false
def cfgOf (st : St) (wrapped : List String := []) : Cfg where
  D := st.types.toList.map fun t => (t.label, ⟨if isBoxed st t then .nul else shapeOf t, t.ctors⟩)
  S := st.fns.toList.map fun f => ((if wrapped.contains f.name then f.name ++ "Core" else f.name), f.sig)
  forms := st.forms

deriving instance ToExpr for Shape
deriving instance ToExpr for TyDef

end Leanto.Backend
