import Leanto.Backend.Rust.RustRead
import Leanto.Frontend.Translate
/-!
# A Rust tree as a term

What a file was read as, for the theorems about it.
-/
namespace Leanto.Backend.Rust.Read
open Lean

deriving instance ToExpr for Pat
deriving instance ToExpr for Ast.Ty
private def list (t : Expr) (es : List Expr) : Expr := es.foldr (mkApp3 (mkConst ``List.cons [0]) t) (mkApp (mkConst ``List.nil [0]) t)
private def opt (t : Expr) : Option Expr → Expr | none => mkApp (mkConst ``Option.none [0]) t | some e => mkApp2 (mkConst ``Option.some [0]) t e
private def pairT (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b
private def pair (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
private def re := mkConst ``RE
private def bt := mkConst ``B
private def str := mkConst ``String
private def patsT := toTypeExpr (List Pat)
mutual
partial def RE.quote : RE → Expr
  | .path p => mkApp (mkConst ``RE.path) (toExpr p)
  | .int n w => mkApp2 (mkConst ``RE.int) (toExpr n) (toExpr w)
  | .chr n => mkApp (mkConst ``RE.chr) (toExpr n)
  | .str s => mkApp (mkConst ``RE.str) (toExpr s)
  | .un o e => mkApp2 (mkConst ``RE.un) (toExpr o) e.quote
  | .bin o a b => mkApp3 (mkConst ``RE.bin) (toExpr o) a.quote b.quote
  | .cast e t => mkApp2 (mkConst ``RE.cast) e.quote (toExpr t)
  | .call f es => mkApp2 (mkConst ``RE.call) f.quote (list re (es.map RE.quote))
  | .method e m es => mkApp3 (mkConst ``RE.method) e.quote (toExpr m) (list re (es.map RE.quote))
  | .field e f => mkApp2 (mkConst ``RE.field) e.quote (toExpr f)
  | .index e i => mkApp2 (mkConst ``RE.index) e.quote i.quote
  | .tuple es => mkApp (mkConst ``RE.tuple) (list re (es.map RE.quote))
  | .struct p fs b => mkApp3 (mkConst ``RE.struct) (toExpr p) (list (pairT str re) (fs.map fun (f, e) => pair str re (toExpr f) e.quote)) (opt re (b.map RE.quote))
  | .isMatch e ps => mkApp2 (mkConst ``RE.isMatch) e.quote (toExpr ps)
  | .unreachable => mkConst ``RE.unreachable
  | .ifE q a b => mkApp3 (mkConst ``RE.ifE) q.quote a.quote (opt bt (b.map B.quote))
  | .ifLet p e a b => mkApp4 (mkConst ``RE.ifLet) (toExpr p) e.quote a.quote (opt bt (b.map B.quote))
  | .matchE e as => mkApp2 (mkConst ``RE.matchE) e.quote (list (pairT patsT re) (as.map fun (ps, e) => pair patsT re (toExpr ps) e.quote))
  | .block b => mkApp (mkConst ``RE.block) b.quote
  | .ret e => mkApp (mkConst ``RE.ret) e.quote
  | .cont => mkConst ``RE.cont
partial def St.quote : St → Expr
  | .letS x t e => mkApp3 (mkConst ``St.letS) (toExpr x) (toExpr t) (opt re (e.map RE.quote))
  | .letElse p e b => mkApp3 (mkConst ``St.letElse) (toExpr p) e.quote b.quote
  | .assign x e => mkApp2 (mkConst ``St.assign) (toExpr x) e.quote
  | .run e => mkApp (mkConst ``St.run) e.quote
partial def B.quote : B → Expr
  | .mk ss e => mkApp2 (mkConst ``B.mk) (list (mkConst ``St) (ss.map St.quote)) (opt re (e.map RE.quote))
end
def Fn.quote (f : Fn) : Expr := mkApp4 (mkConst ``Fn.mk) (toExpr f.name) (toExpr f.params) (toExpr f.loop) f.body.quote
instance : ToExpr Fn := ⟨Fn.quote, mkConst ``Fn⟩
end Leanto.Backend.Rust.Read
