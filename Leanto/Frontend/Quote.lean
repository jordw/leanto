import Lean
import Leanto.Core.Strings
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! The core's code and values, as Lean terms that theorems are stated with. -/
namespace Leanto.Frontend
open Leanto.Core
open Lean Meta Elab Command

partial def qV : V → Expr
  | .arr vs => mkApp (mkConst ``V.arr) (qList (mkConst ``V) (vs.map qV))
  | .int i => mkApp (mkConst ``V.int) (toExpr i)
  | .nat n => mkApp (mkConst ``V.nat) (mkRawNatLit n)
  | .str s => mkApp (mkConst ``V.str) (mkStrLit s)
  | .con t vs => mkApp2 (mkConst ``V.con) (mkRawNatLit t) (qList (mkConst ``V) (vs.map qV))
where qList (α : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) α x r) (mkApp (mkConst ``List.nil [0]) α)

def mkL (α : Expr) (xs : List Expr) : Expr := qV.qList α xs
def tStr := mkConst ``String
def tArm : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) tStr) (mkConst ``E)
def qNames (xs : List String) : Expr := mkL tStr (xs.map mkStrLit)
def qArm (xs : List String) (b : Expr) : Expr :=
  mkApp4 (mkConst ``Prod.mk [0, 0]) (mkApp (mkConst ``List [0]) tStr) (mkConst ``E) (qNames xs) b

/-- `natAdd`, `uAdd32`: the name its rule starts with. -/
def opName (op : Op) : String := (((toString (repr op)).splitOn ".").getLast!).replace " " ""
deriving instance ToExpr for Ty
deriving instance ToExpr for Op
def qOp (op : Op) : Expr := toExpr op

partial def qE : E → Expr
  | .var x => mkApp (mkConst ``E.var) (mkStrLit x)
  | .lit v => mkApp (mkConst ``E.lit) (qV v)
  | .let_ x e b => mkApp3 (mkConst ``E.let_) (mkStrLit x) (qE e) (qE b)
  | .con ty t es => mkApp3 (mkConst ``E.con) (mkStrLit ty) (mkRawNatLit t) (mkL (mkConst ``E) (es.map qE))
  | .field ty i e => mkApp3 (mkConst ``E.field) (mkStrLit ty) (mkRawNatLit i) (qE e)
  | .call f es => mkApp2 (mkConst ``E.call) (mkStrLit f) (mkL (mkConst ``E) (es.map qE))
  | .prim op es => mkApp2 (mkConst ``E.prim) (qOp op) (mkL (mkConst ``E) (es.map qE))
  | .case ty e arms => mkApp3 (mkConst ``E.case) (mkStrLit ty) (qE e) (mkL tArm (arms.map fun (xs, b) => qArm xs (qE b)))
  | .host f es => mkApp2 (mkConst ``E.host) (qE f) (mkL (mkConst ``E) (es.map qE))

end Leanto.Frontend
