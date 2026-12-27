import Leanto.Backend.Check.Read
import Lean.ToExpr
/-!
# A tree that Read.lean read, as a term

What a file was read as, for the theorems about it.
-/
namespace Leanto.Backend.Check.Read
open Lean

private def list (t : Expr) (es : List Expr) : Expr := es.foldr (mkApp3 (mkConst ``List.cons [0]) t) (mkApp (mkConst ``List.nil [0]) t)
private def opt (t : Expr) : Option Expr → Expr | none => mkApp (mkConst ``Option.none [0]) t | some e => mkApp2 (mkConst ``Option.some [0]) t e
private def pairT (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b
private def pair (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
private def xT := mkConst ``X
private def strT := mkConst ``String
private def blockT := mkApp (mkConst ``List [0]) (mkConst ``S)
partial def X.quote : X → Expr
  | .id x => mkApp (mkConst ``X.id) (toExpr x)
  | .int n s => mkApp2 (mkConst ``X.int) (toExpr n) (toExpr s)
  | .chr n => mkApp (mkConst ``X.chr) (toExpr n)
  | .str s => mkApp (mkConst ``X.str) (toExpr s)
  | .sym s => mkApp (mkConst ``X.sym) (toExpr s)
  | .un o e => mkApp2 (mkConst ``X.un) (toExpr o) e.quote
  | .bin o a b => mkApp3 (mkConst ``X.bin) (toExpr o) a.quote b.quote
  | .cond q a b => mkApp3 (mkConst ``X.cond) q.quote a.quote b.quote
  | .call f es => mkApp2 (mkConst ``X.call) f.quote (list xT (es.map X.quote))
  | .mem e f => mkApp2 (mkConst ``X.mem) e.quote (toExpr f)
  | .idx e i => mkApp2 (mkConst ``X.idx) e.quote i.quote
  | .slice e i j => mkApp3 (mkConst ``X.slice) e.quote i.quote j.quote
  | .tup es => mkApp (mkConst ``X.tup) (list xT (es.map X.quote))
  | .arr es => mkApp (mkConst ``X.arr) (list xT (es.map X.quote))
  | .dots e => mkApp (mkConst ``X.dots) e.quote
  | .kw f e => mkApp2 (mkConst ``X.kw) (toExpr f) e.quote
  | .new c es => mkApp2 (mkConst ``X.new) (toExpr c) (list xT (es.map X.quote))
  | .obj c fs => mkApp2 (mkConst ``X.obj) (toExpr c) (list (pairT strT xT) (fs.map fun (f, e) => pair strT xT (toExpr f) e.quote))
  | .isA e cs y => mkApp3 (mkConst ``X.isA) e.quote (toExpr cs) (toExpr y)
  | .cast t e => mkApp2 (mkConst ``X.cast) (toExpr t) e.quote
  | .isNull e => mkApp (mkConst ``X.isNull) e.quote
  | .cls c => mkApp (mkConst ``X.cls) (mkStrLit c)
partial def S.quote : S → Expr
  | .decl x t e => mkApp3 (mkConst ``S.decl) (toExpr x) (toExpr t) (opt xT (e.map X.quote))
  | .set x e => mkApp2 (mkConst ``S.set) (toExpr x) e.quote
  | .setF x f e => mkApp3 (mkConst ``S.setF) (toExpr x) (toExpr f) e.quote
  | .ret e => mkApp (mkConst ``S.ret) e.quote
  | .cont => mkConst ``S.cont
  | .block b => mkApp (mkConst ``S.block) (body b)
  | .ifS q a b => mkApp3 (mkConst ``S.ifS) q.quote (body a) (body b)
  | .switch e cs d =>
    let named := mkApp (mkConst ``Option [0]) strT
    let one : List X × Option String × List S → Expr := fun (ls, y, b) =>
      pair (mkApp (mkConst ``List [0]) xT) (pairT named blockT) (list xT (ls.map X.quote)) (pair named blockT (toExpr y) (body b))
    mkApp3 (mkConst ``S.switch) e.quote (list (pairT (mkApp (mkConst ``List [0]) xT) (pairT named blockT)) (cs.map one)) (opt blockT (d.map body))
  | .loop b => mkApp (mkConst ``S.loop) (body b)
  | .run e => mkApp (mkConst ``S.run) e.quote
  | .brk => mkConst ``S.brk
  | .whileS q b => mkApp2 (mkConst ``S.whileS) q.quote (body b)
  | .setAt x i e => mkApp3 (mkConst ``S.setAt) (toExpr x) i.quote e.quote
where body (b : List S) : Expr := list (mkConst ``S) (b.map S.quote)
def Fun.quote (f : Fun) : Expr := mkApp3 (mkConst ``Fun.mk) (toExpr f.name) (toExpr f.params) (S.quote.body f.body)
instance : ToExpr X := ⟨X.quote, xT⟩
instance : ToExpr S := ⟨S.quote, mkConst ``S⟩
instance : ToExpr Fun := ⟨Fun.quote, mkConst ``Fun⟩
end Leanto.Backend.Check.Read
