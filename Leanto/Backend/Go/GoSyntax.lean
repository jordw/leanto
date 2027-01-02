import Leanto.Backend.Go.GoAst
import Leanto.Backend.Check.Code
import Leanto.Backend.Letters
/-!
# A generated Go file, as a tree

`GoFile.text` is its text (GoAst.lean). `Ast.Fn.erase` is what a function of it is to the proofs (Check/Code.lean): without types, which only
Go's compiler looks at. `GoFile.odd` is what in it can't be written so that Go reads the same tree, or has no meaning there.
-/
namespace Leanto.Backend.Go
open Check.Code (X Fun)

/-- The parts of a name: `a.B`. -/
def path (x : String) : List String := x.splitOn "."

namespace Ast

/-! ## What the proofs are about -/

/-- A type's name, without its arguments. -/
def Ty.base : Ty → String
  | .app p _ => ".".intercalate p | .ptr t | .dots t => t.base | .slice _ | .array .. => "[]" | .func .. => "func"
/-- `none`: what the model has no word for. -/
partial def E.erase : E → Option X
  | .name p _ => some (.id (".".intercalate p))
  | .int n => some (.int n) | .chr n => some (.chr n) | .str s => some (.str s)
  | .un o e => return .un o (← e.erase) | .bin o a b => return .bin o (← a.erase) (← b.erase)
  | .call (.name ["rt", "Is"] [t]) [e] false => return .isA (← e.erase) [t.base] none
  | .call f es dots => do
    let es ← es.mapM E.erase
    return .call (← f.erase) (match dots, es.getLast? with | true, some e => es.dropLast ++ [.dots e] | _, _ => es)
  -- (Go writes a conversion as a call)
  | .conv (.app p []) e => return .call (.id (".".intercalate p)) [← e.erase]
  | .mem e f => return .mem (← e.erase) f | .idx e i => return .idx (← e.erase) (← i.erase)
  | .lit t fs => return .obj t.base (← fs.mapM fun (f, e) => return (f, ← e.erase))
  | .is e t => return .cast t.base (← e.erase)
  | .conv .. | .type _ | .slice .. => none
partial def S.erase : S → Option Check.Code.S
  | .decl [x] [e] | .var [x] _ (some e) => return .decl x "" (some (← e.erase))
  | .var [x] _ none => some (.decl x "" none)
  | .set [.name ["_"] _] [e] => return .decl "_" "" (some (← e.erase))
  | .set [.name [x] _] [e] => return .set x (← e.erase)
  | .set [.mem (.name [x] _) f] [e] => return .setF x f (← e.erase)
  | .ret [e] => return .ret (← e.erase)
  -- `panic("…")`: what comes of it isn't told
  | .run (.call (.name ["panic"] []) es false) => return .run (.call (.id "panic") (← es.mapM E.erase))
  | .cont => some .cont
  | .block b => return .block (← b.mapM S.erase)
  | .ifS none q a b => return .ifS (← q.erase) (← a.mapM S.erase) (← b.mapM S.erase)
  -- `if y, ok := e.(T); ok {`: `y` is there in both branches, and not after them
  | .ifS (some (.decl [y, "ok"] [.is e t])) (.name ["ok"] []) a b =>
    return .block [.ifS (.isA (← e.erase) [t.base] (if y == "_" then none else some y)) (← a.mapM S.erase) (← b.mapM S.erase)]
  | .forS none none none b => return .loop (← b.mapM S.erase)
  | .switch (some e) cs (some d) => return .switch (← e.erase) (← cs.mapM fun (ls, b) => return (← ls.mapM E.erase, none, ← b.mapM S.erase)) (some (← d.mapM S.erase))
  | .typeSwitch y e cs (some d) => do
    let e ← e.erase
    -- in each case the name is the value
    let named (b : List Check.Code.S) : List Check.Code.S := match y with | some y => .decl y "" (some e) :: b | none => b
    return .switch e (← cs.mapM fun (ts, b) => return (ts.map fun t => .id t.base, none, named (← b.mapM S.erase))) (some (named (← d.mapM S.erase)))
  | _ => none
def Fn.erase (f : Fn) : Option Fun := do
  if f.recv.isSome || !f.generics.isEmpty || f.rets.length != 1 then none
  return ⟨f.name, f.params.map fun (x, _) => (x, ""), ← f.body.mapM S.erase⟩

/-! ## From the trees of the checks (GoChecks.lean) -/

/-- (A form that these haven't is `?`, which is no name: `GoFile.odd` refuses it.) -/
partial def E.ofX : X → E
  | .id x => .name (path x) []
  | .int n _ => .int n
  | .str s => .str s
  | .un o e => .un o (ofX e)
  | .bin o a b => .bin o (ofX a) (ofX b)
  | .mem e f => .mem (ofX e) f
  | .idx a i => .idx (ofX a) (ofX i)
  | .call f es => .call (ofX f) (es.map ofX) false
  | _ => .id "?"
/-- `args`: the type arguments of a `switch`'s types. -/
partial def S.ofX (args : List Ty) : Check.Code.S → S
  | .decl x _ (some e) => .decl [x] [E.ofX e]
  | .set x e => .set [.id x] [E.ofX e]
  | .ret e => .ret [E.ofX e]
  | .run e => .run (E.ofX e)
  | .ifS q a b => .ifS none (E.ofX q) (a.map (S.ofX args)) (b.map (S.ofX args))
  | .loop b => .forS none none none (b.map (S.ofX args))
  | .switch e cs d =>
    let y := match d with | some (.decl y _ _ :: _) => some y | _ => none
    let body (b : List Check.Code.S) : List S := (if y.isSome then b.drop 1 else b).map (S.ofX args)
    .typeSwitch y (E.ofX e) (cs.map fun (ls, _, b) => (ls.map fun | .id x => .app (path x) args | _ => .name "?", body b)) (d.map body)
  | _ => .run (.id "?")

/-! ## The names in a tree -/

structure Names where
  /-- of functions, types and variables that are used -/
  paths : Array (List String) := #[]
  /-- what is declared, and fields -/
  names : Array String := #[]
  /-- what can't be written -/
  odd : Array String := #[]
abbrev Look := StateM Names
def saw (p : List String) : Look Unit := modify fun s => { s with paths := s.paths.push p }
def noted (x : String) : Look Unit := modify fun s => { s with names := s.names.push x }
def strange (x : String) : Look Unit := modify fun s => { s with odd := s.odd.push x }
partial def Ty.look : Ty → Look Unit
  | .app p as => do saw p; as.forM Ty.look
  | .ptr t | .slice t => t.look
  | .func ps rs => do ps.forM Ty.look; rs.forM Ty.look
  | .array .. | .dots _ => strange "a type that no generated file has"
partial def E.look (e : E) : Look Unit := do
  match e with
  -- (`f[T]` is what an element of `f` would be written as too: type arguments are those of the runtime's functions alone)
  | .name p ts => saw p; ts.forM Ty.look; unless ts.isEmpty || p.head? == some "rt" do strange s!"{".".intercalate p} with types"
  | .int _ | .str _ => pure ()
  | .chr n => unless n.isValidChar do strange s!"the character {n}"
  | .un o e => unless ["!", "-", "*", "&"].contains o do strange o
               e.look
  | .bin o a b => unless ["||", "&&", "==", "!=", "<", "<=", ">", ">=", "+", "-", "^", "*", ">>", "&"].contains o do strange o
                  a.look; b.look
  | .call f es dots => do
    if dots && es.isEmpty then strange "`...` of no argument"
    f.look; es.forM E.look
  | .conv t e => t.look; e.look
  | .mem e f => e.look; noted f
  | .idx e i => e.look; i.look
  | .lit t fs => do
    -- (`*T{}` is what `T{}` points to, and `func(){}` a function)
    unless t matches .app .. | .slice _ do strange "a literal of what is no struct or slice"
    t.look; fs.forM fun (f, e) => do noted f; e.look
  | .is e t => e.look; t.look
  | .type _ | .slice .. => strange "an expression that no generated file has"
/-- Before a block, whose `{` would be a literal's. -/
def E.before (e : E) : Look Unit := do
  if e matches .lit .. | .un _ (.lit ..) then strange "a literal before a block"
  e.look
partial def S.look (s : S) : Look Unit := do
  let all (b : List S) : Look Unit := b.forM S.look
  let var (x : String) : Look Unit := unless x == "_" do noted x
  let to (l : E) : Look Unit := unless l == .id "_" do l.look
  match s with
  | .decl xs es => do
    if xs.all (· == "_") then strange "`:=` that declares nothing"
    xs.forM var; es.forM E.look
  | .var xs t e => xs.forM var; t.look; e.toList.forM E.look
  | .set ls es => ls.forM to; es.forM E.look
  | .ret es => es.forM E.look
  | .run e => e.look
  | .cont => pure ()
  | .block b | .forS none none none b => all b
  | .ifS i q a b => i.toList.forM S.look; q.before; all a; all b
  | .switch e cs d => do
    if cs.any (·.1.isEmpty) then strange "a case of no label"
    e.toList.forM E.before; cs.forM (fun (ls, b) => do ls.forM E.look; all b); all (d.getD [])
  | .typeSwitch y e cs d => do
    if cs.any (·.1.isEmpty) then strange "a case of no type"
    y.toList.forM noted; e.look; cs.forM (fun (ts, b) => do ts.forM Ty.look; all b); all (d.getD [])
  | .setOp .. | .inc .. | .brk | .forS .. | .range .. => strange "a statement that no generated file has"
def Item.docs : Item → List String
  | .struct d _ _ fs => d ++ fs.flatMap (·.doc) | .enum d .. | .iface d .. | .const d .. | .var d .. => d | .fn f => f.doc
/-- The names that it declares for the file. -/
def Item.declares : Item → List String
  | .struct _ n .. | .iface _ n .. | .const _ n _ | .var _ n _ => [n] | .enum _ n cs => n :: cs | .fn f => if f.recv.isSome then [] else [f.name]
def Item.look (i : Item) : Look Unit := do
  i.declares.forM noted
  if i.docs.any (·.any (['\n', '\r', '\x00', '\uFEFF'].contains ·)) then strange "a comment's line"
  match i with
  | .struct _ _ gs fs => gs.forM noted; fs.forM fun f => do noted f.name; f.type.look
  | .enum _ n cs => if cs.isEmpty || cs.length > 2 ^ 16 then strange s!"{n}, of {cs.length} constants"
  | .iface _ _ gs m => gs.forM noted; noted m
  | .fn f => do
    match f.recv with
    -- that a type is one of an interface's: a method that does nothing
    | some (x, t) => do
      unless t matches .app .. | .ptr (.app ..) do strange s!"the method {f.name} of what has none"
      -- (all of the parameters are named, or none)
      unless f.params.all (·.1.isEmpty) || f.params.all (!·.1.isEmpty) do strange s!"the parameters of {f.name}"
      t.look; noted f.name; f.params.forM fun (y, t) => do (unless y.isEmpty do noted y); t.look
      unless x.isEmpty && f.body.isEmpty && f.rets.isEmpty && f.generics.isEmpty do strange s!"the method {f.name}"
    | none => do
      f.params.forM fun (x, t) => do noted x; t.look
      f.rets.forM Ty.look; f.body.forM S.look
      if f.erase.isNone then strange s!"{f.name}, which has a part that the model has no word for"
  | .const .. | .var .. => strange "a constant or a variable of the file"
def namesOf (items : List Item) : Names := (items.forM Item.look |>.run {}).2
end Ast

/-! ## A file -/

structure GoFile where
  package : String := "p"
  /-- rt.go's package -/
  rt : String := "leanto/rt"
  /-- the other generated files' packages that it names: what it calls each, and the package -/
  imports : List (String × String) := []
  items : List Ast.Item := []
  deriving Inhabited

def GoFile.functions (f : GoFile) : List Fun := f.items.filterMap fun | .fn g => g.erase | _ => none
/-- The names that it declares. -/
def GoFile.names (f : GoFile) : List String := f.items.flatMap (·.declares)
def GoFile.text (f : GoFile) : String :=
  let rt := if (Ast.namesOf f.items).paths.any (·.head? == some "rt") then [("", f.rt)] else []
  Ast.file ["// Code generated by leanto. DO NOT EDIT.", "", s!"// Package {f.package} is generated by leanto from Lean."] f.package (f.imports ++ rt) f.items

def keywords : List String :=
  ["break", "case", "chan", "const", "continue", "default", "defer", "else", "fallthrough", "for", "func", "go", "goto", "if", "import", "interface", "map",
   "package", "range", "return", "select", "struct", "switch", "type", "var"]
def isName (x : String) : Bool :=
  let letter (c : Char) : Bool := 'a' ≤ c && c ≤ 'z' || 'A' ≤ c && c ≤ 'Z' || c == '_' || Backend.letter c
  (match x.toList with | c :: cs => letter c && cs.all fun c => letter c || '0' ≤ c && c ≤ '9' | [] => false) && x != "_" && !keywords.contains x
/-- What keeps the file from being written: a name that is none, or a word of the language; a package that isn't imported; a form that no
generated file has. -/
def GoFile.odd (f : GoFile) : List String :=
  let n := Ast.namesOf f.items
  let gs := "rt" :: f.imports.map (·.1)
  let pathOk : List String → Bool | [x] => isName x && !gs.contains x | [g, x] => gs.contains g && isName x | _ => false
  (f.package :: f.imports.map (·.1) ++ n.names.toList).filter (!isName ·) ++ (n.paths.toList.filter (!pathOk ·)).map (".".intercalate ·) ++ n.odd.toList

end Leanto.Backend.Go
