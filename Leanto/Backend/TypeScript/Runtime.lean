import Leanto.Backend.TypeScript.Model
import Leanto.Backend.TypeScript.TS
/-!
# rt.ts, read

`rtText` is the runtime that gen writes beside generated code, and `rt` its functions, as `read` reads them from that text
when this file is built. The theorems are about `rt`, so a change to a function in rt.ts is a change to what they say.
-/
namespace Leanto.Backend.TypeScript
open Lean

/-- The runtime, as gen writes it. -/
def rtText : String := include_str "rt.ts"

/-- The text of each function: from `function` at the start of a line to the `}` that ends it. -/
def functionTexts (text : String) : List String :=
  let rec go : List String → Option (List String) → List String
    | [], _ => []
    | l :: ls, none =>
      if l.startsWith "export function " || l.startsWith "function " then
        if l.endsWith "}" then l :: go ls none else go ls (some [l])
      else go ls none
    | l :: ls, some b => if l == "}" then "\n".intercalate (b ++ [l]) :: go ls none else go ls (some (b ++ [l]))
  go (text.splitOn "\n") none
/-- What a file has besides functions, imports, types and comments, which is code that `functionTexts` passes over. -/
partial def strays (text : String) : List String :=
  let rec go : List String → List String
    | [] => []
    | l :: ls =>
      if l.isEmpty || l.startsWith "//" || l.startsWith "import " then go ls
      else if l.startsWith "/*" then
        let (c, rest) := upTo (fun l => (l.splitOn "*/").length > 1) (l :: ls)
        if (c.getLastD "").endsWith "*/" && ((c.getLastD "").splitOn "*/").length == 2 then go rest else (c.getLastD l) :: go rest
      else if l.startsWith "export function " || l.startsWith "function " then
        go (if l.endsWith "}" then ls else (upTo (· == "}") ls).2)
      else
        let (t, rest) := upTo (if (l.splitOn "interface ").length > 1 then (· == "}") else (·.endsWith ";")) (l :: ls)
        if isType (" ".intercalate t) then go rest else l :: go ls
  go (text.splitOn "\n")
where
  /-- The lines to the first that `p` holds of, and the rest. -/
  upTo (p : String → Bool) (ls : List String) : List String × List String :=
    match ls.findIdx? p with
    | some i => (ls.take (i + 1), ls.drop (i + 1))
    | none => (ls, [])
def nameIn (text : String) : String :=
  let r := (text.splitOn "function ")[1]?.getD ""
  String.ofList (r.toList.takeWhile inWord)

partial def X.quote : X → Expr
  | .id x => mkApp (mkConst ``X.id) (toExpr x)
  | .big n => mkApp (mkConst ``X.big) (toExpr n)
  | .num n c => mkApp2 (mkConst ``X.num) (toExpr n) (toExpr c)
  | .str s => mkApp (mkConst ``X.str) (toExpr s)
  | .bool b => mkApp (mkConst ``X.bool) (toExpr b)
  | .null => mkConst ``X.null
  | .obj fs => mkApp (mkConst ``X.obj) (list (mkApp2 (mkConst ``Prod [0, 0]) (toTypeExpr (Option String)) x)
      (fs.map fun (f, e) => mkApp4 (mkConst ``Prod.mk [0, 0]) (toTypeExpr (Option String)) x (toExpr f) e.quote))
  | .arr es => mkApp (mkConst ``X.arr) (list x (es.map X.quote))
  | .dots e => mkApp (mkConst ``X.dots) e.quote
  | .mem e f => mkApp2 (mkConst ``X.mem) e.quote (toExpr f)
  | .idx e i => mkApp2 (mkConst ``X.idx) e.quote i.quote
  | .call f es => mkApp2 (mkConst ``X.call) f.quote (list x (es.map X.quote))
  | .neg e => mkApp (mkConst ``X.neg) e.quote
  | .not e => mkApp (mkConst ``X.not) e.quote
  | .bin o a b => mkApp3 (mkConst ``X.bin) (toExpr o) a.quote b.quote
  | .cond c a b => mkApp3 (mkConst ``X.cond) c.quote a.quote b.quote
  | .as e t => mkApp2 (mkConst ``X.as) e.quote (toExpr t)
  | .bang e => mkApp (mkConst ``X.bang) e.quote
  | .typeof e => mkApp (mkConst ``X.typeof) e.quote
where
  x := mkConst ``X
  list (t : Expr) (es : List Expr) : Expr := es.foldr (mkApp3 (mkConst ``List.cons [0]) t) (mkApp (mkConst ``List.nil [0]) t)
partial def S.quote : S → Expr
  | .const x e => mkApp2 (mkConst ``S.const) (toExpr x) e.quote
  | .decl x => mkApp (mkConst ``S.decl) (toExpr x)
  | .set x e => mkApp2 (mkConst ``S.set) (toExpr x) e.quote
  | .ret e => mkApp (mkConst ``S.ret) e.quote
  | .cont => mkConst ``S.cont
  | .brk => mkConst ``S.brk
  | .block b => mkApp (mkConst ``S.block) (ss b)
  | .ifS c a b => mkApp3 (mkConst ``S.ifS) c.quote (ss a) (match b with
    | none => mkApp (mkConst ``Option.none [0]) st | some b => mkApp2 (mkConst ``Option.some [0]) st (ss b))
  | .switch k cs d => mkApp3 (mkConst ``S.switch) k.quote
      (X.quote.list (mkApp2 (mkConst ``Prod [0, 0]) (toTypeExpr (List String)) st)
        (cs.map fun (ns, b) => mkApp4 (mkConst ``Prod.mk [0, 0]) (toTypeExpr (List String)) st (toExpr ns) (ss b))) (ss d)
  | .loop b => mkApp (mkConst ``S.loop) (ss b)
  | .letE x e => mkApp2 (mkConst ``S.letE) (toExpr x) e.quote
  | .whileS c b => mkApp2 (mkConst ``S.whileS) c.quote (ss b)
  | .push x e => mkApp2 (mkConst ``S.push) (toExpr x) e.quote
  | .setAt x i e => mkApp3 (mkConst ``S.setAt) (toExpr x) i.quote e.quote
where
  st := mkApp (mkConst ``List [0]) (mkConst ``S)
  ss (b : List S) : Expr := X.quote.list (mkConst ``S) (b.map S.quote)
def Func.quote (f : Func) : Expr :=
  mkApp3 (mkConst ``Func.mk) (toExpr f.name) (toExpr f.params) (S.quote.ss f.body)

/-- The functions of rt.ts that `read` can read, and the names of the others. -/
def readFunctions (text : String) : List Func × List String :=
  (functionTexts text).foldr (fun t (fs, no) => match read t with | .ok f => (f :: fs, no) | .error _ => (fs, nameIn t :: no)) ([], [])

elab "rt_functions" : term => return X.quote.list (mkConst ``Func) ((readFunctions rtText).1.map Func.quote)

/-- The functions of rt.ts. -/
def rt : List Func := rt_functions

end Leanto.Backend.TypeScript
