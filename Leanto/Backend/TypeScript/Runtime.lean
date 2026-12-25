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

/-- What the text of a file is made of. -/
inductive Part where
  | function (text : String) | import_ (line : String) | type (text : String) | comment (text : String)
  /-- anything else, which is code outside of a function -/
  | stray (line : String)
/-- The parts, in order. gen writes each at the start of a line, and what is after it on its last line is a stray. -/
partial def parts (text : String) : List Part :=
  let rec go : List String → List Part
    | [] => []
    | l :: ls =>
      -- the lines to the first that `p` holds of; without one, `l` is a stray
      let to (p : String → Bool) (ls : List String) (k : String → Part) : List Part := match ls.findIdx? p with
        | some i => k ("\n".intercalate (ls.take (i + 1))) :: go (ls.drop (i + 1))
        | none => .stray l :: go (ls.drop 1)
      if l.isEmpty then go ls
      -- after these characters JavaScript begins a line, and the comment is over
      else if l.startsWith "//" then (if l.any (['\r', '\u2028', '\u2029'].contains ·) then .stray l else .comment l) :: go ls
      else if l.startsWith "/*" then
        -- (the `/*` itself doesn't begin its end: `/*/`)
        match ((l.drop 2).toString :: ls).findIdx? fun l => (l.splitOn "*/").length > 1 with
        | some i =>
          let c := (l.drop 2).toString :: ls.take i
          (if ((c.getLastD "").splitOn "*/").drop 1 == [""] then .comment ("\n".intercalate (l :: ls.take i)) else .stray (c.getLastD l)) :: go (ls.drop i)
        | none => [.stray l]
      else if l.startsWith "import " then .import_ l :: go ls
      else if l.startsWith "export function " || l.startsWith "function " then
        if l.endsWith "}" then .function l :: go ls else to (· == "}") (l :: ls) .function
      else
        let ws := (l.splitOn " ").filter (· != "export")
        -- (JavaScript ends a statement after `type` at the end of a line)
        let isT t := (match ws with | k :: x :: _ :: _ => (k == "type" || k == "interface") && !x.isEmpty | _ => false) && (t.splitOn "//").length == 1 && isType (t.replace "\n" " ")
        match (l :: ls).findIdx? (if ws.head? == some "interface" then (· == "}") else (·.endsWith ";")) with
        | some i => let t := "\n".intercalate ((l :: ls).take (i + 1)); if isT t then .type t :: go (ls.drop i) else .stray l :: go ls
        | none => .stray l :: go ls
  go (text.splitOn "\n")
def functionTexts (text : String) : List String := (parts text).filterMap fun | .function t => some t | _ => none
def strays (text : String) : List String := (parts text).filterMap fun | .stray t => some t | _ => none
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

/-- The two that the model itself has a meaning for (`eval`): what they do with an object's mark isn't in it. -/
def ofModel : List String := ["made", "asked"]
elab "rt_functions" : term => return X.quote.list (mkConst ``Func) (((readFunctions rtText).1.filter (!ofModel.contains ·.name)).map Func.quote)

/-- The functions of rt.ts. -/
def rt : List Func := rt_functions

end Leanto.Backend.TypeScript
