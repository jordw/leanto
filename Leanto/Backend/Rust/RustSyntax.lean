import Leanto.Backend.Rust.RustRead
/-!
# A generated Rust file, as a tree

The functions are the trees that the model of Rust is about (`Read.Fn`); `Read.Fn.ast` is what they are in the syntax that is written
(RustAst.lean), and `RsFile.text` is the file's text. A name of another file is written with its path, `crate::a::b::f`.
-/
namespace Leanto.Backend.Rust.Read

def Pat.ast : Pat → Ast.P
  | .wild => .wild
  | .path p => .path p
  | .struct p fs more => .struct p (fs.map fun (f, x) => (f, .bind false x)) more
  | .tuple p x => .con p [match x with | some x => .bind false x | none => .wild]

mutual
partial def RE.ast : RE → Ast.E
  | .path p => .path p
  | .int n w => .int n (match w with | some w => s!"u{w}" | none => "")
  | .chr n => .chr n
  | .str s => .str s
  | .un o e => if o == arcNew then .call (.path (arcNew.splitOn "::")) [e.ast] else .un o e.ast
  | .bin o a b => .bin o a.ast b.ast
  | .cast e t => .cast e.ast (.path [t])
  | .call f es => .call f.ast (es.map (·.ast))
  | .method e m es => .method e.ast m [] (es.map (·.ast))
  | .field e f => .field e.ast f
  | .index e i => .index e.ast i.ast
  | .tuple es => .tup (es.map (·.ast))
  | .struct p fs b => .struct p (fs.map fun (f, e) => (f, e.ast)) (b.map (·.ast))
  | .isMatch e ps => .isMatch e.ast (ps.map (·.ast))
  | .unreachable => .unreachable
  | .ifE q a b => .ifE [.is q.ast] a.ast (b.map (·.ast))
  | .ifLet p e a b => .ifE [.isP p.ast e.ast] a.ast (b.map (·.ast))
  | .matchE e as => .matchE e.ast (as.map fun (ps, e) => (ps.map (·.ast), none, e.ast))
  | .block b => .block b.ast
  | .ret e => .ret (some e.ast)
  | .cont => .cont
partial def St.ast : St → Ast.S
  | .letS x t e => .letS (.bind false x) t (e.map (·.ast))
  | .letElse p e b => .letElse p.ast e.ast b.ast
  | .assign x e => .set (.path [x]) e.ast
  | .run e => .run e.ast
partial def B.ast : B → Ast.B
  | .mk ss e => .mk (ss.map (·.ast)) (e.map (·.ast))
end
def Fn.ast (f : Fn) : Ast.B := if f.loop then .mk [.loop f.body.ast] none else f.body.ast
def B.lines (b : B) : List String := b.ast.lines

end Leanto.Backend.Rust.Read

namespace Leanto.Backend.Rust
open Read (inWord)

/-! ## The names in a tree -/
namespace Ast
structure Names where
  /-- of functions, types, constants and variables that are used -/
  paths : Array (List String) := #[]
  /-- what is declared, and fields -/
  names : Array String := #[]
abbrev Look := StateM Names
def saw (p : List String) : Look Unit := modify fun s => { s with paths := s.paths.push p }
def noted (x : String) : Look Unit := modify fun s => { s with names := s.names.push x }
partial def Ty.look : Ty → Look Unit
  | .app p as => do saw p; as.forM Ty.look
  | .ref _ _ t | .slice t => t.look
  | .bind x t => do noted x; t.look
  | .tup ts => ts.forM Ty.look
  | .life _ => pure ()
  | .dynFn as r => do as.forM Ty.look; r.look
partial def P.look : P → Look Unit
  | .wild => pure ()
  | .bind _ x => noted x
  | .path p => saw p
  | .con p ps => do saw p; ps.forM P.look
  | .struct p fs _ => do saw p; fs.forM fun (f, q) => do noted f; q.look
  | .tup ps => ps.forM P.look
mutual
partial def E.look (e : E) : Look Unit := do
  let all (es : List E) : Look Unit := es.forM E.look
  match e with
  | .path p => saw p
  | .of t f => t.look; noted f
  | .int .. | .chr _ | .str _ | .unreachable | .cont | .ret none => pure ()
  | .un _ e | .ret (some e) | .ask e => e.look
  | .bin _ a b | .index a b => a.look; b.look
  | .cast e t => e.look; t.look
  | .call f es => f.look; all es
  | .method e m ts es => e.look; noted m; ts.forM Ty.look; all es
  -- (a pair's fields are numbers)
  | .field e f => do e.look; unless f.toNat?.map toString == some f do noted f
  | .range a b => all a.toList; all b.toList
  | .tup es | .vec es | .arr es => all es
  | .struct p fs b => saw p; fs.forM (fun (f, e) => do noted f; e.look); all b.toList
  | .isMatch e ps => e.look; ps.forM P.look
  | .fn ps e => ps.forM P.look; e.look
  | .ifE qs a b => qs.forM Q.look; a.look; b.toList.forM B.look
  | .matchE e as => e.look; as.forM fun (ps, g, e) => do ps.forM P.look; all g.toList; e.look
  | .block b => b.look
partial def Q.look : Q → Look Unit
  | .is e => e.look
  | .isP p e => do p.look; e.look
partial def S.look : S → Look Unit
  | .letS p t e => do p.look; t.toList.forM Ty.look; e.toList.forM E.look
  | .letElse p e b => do p.look; e.look; b.look
  | .set l e | .setOp _ l e => do l.look; e.look
  | .run e => e.look
  | .whileS qs b => do qs.forM Q.look; b.look
  | .loop b => b.look
partial def B.look : B → Look Unit
  | .mk ss e => do ss.forM S.look; e.toList.forM E.look
end
def Param.look (p : Param) : Look Unit := do noted p.name; p.bounds.forM Ty.look
def Fn.look (f : Fn) : Look Unit := do
  noted f.name; f.generics.forM Param.look; f.params.forM fun (p, t) => do p.look; t.look
  f.ret.toList.forM Ty.look; f.body.look
def Fields.look : Fields → Look Unit
  | .none => pure ()
  | .named fs => fs.forM fun f => do noted f.name; f.type.look
  | .tuple ts => ts.forM Ty.look
def Item.look : Item → Look Unit
  | .comment _ | .use .. => pure ()
  | .struct _ _ _ _ n gs fs => do noted n; gs.forM Param.look; fs.look
  | .enum _ _ _ _ n gs cs => do noted n; gs.forM Param.look; cs.forM fun (_, c, fs) => do noted c; fs.look
  | .fn f => f.look
  | .impl _ _ gs tr t types consts fns => do
    gs.forM Param.look; tr.toList.forM Ty.look; t.look
    types.forM fun (x, t) => do noted x; t.look
    consts.forM fun (x, t, e) => do noted x; t.look; e.look
    fns.forM Fn.look
def Item.docs : Item → List String
  | .comment ls => ls
  | .use .. => []
  | .struct d _ _ _ _ _ fs => d ++ (match fs with | .named fs => fs.flatMap (·.doc) | _ => [])
  | .enum d _ _ _ _ _ cs => d ++ cs.flatMap (·.1)
  | .fn f => f.doc
  | .impl d _ _ _ _ _ _ fns => d ++ fns.flatMap (·.doc)
def namesOf (items : List Item) : Names := (items.forM Item.look |>.run {}).2
end Ast

/-! ## A file -/

/-- A function: what its signature says, and the tree that the proofs are about. -/
structure RsFn where
  doc : List String := []
  pub : Bool
  params : List (Ast.P × Ast.Ty)
  ret : Ast.Ty
  fn : Read.Fn
def RsFn.ast (f : RsFn) : Ast.Fn := { doc := f.doc, pub := f.pub, name := f.fn.name, params := f.params, ret := some f.ret, body := f.fn.ast }
def RsFn.text (f : RsFn) : String := "\n".intercalate f.ast.lines

inductive RsItem where
  /-- a type -/
  | type (i : Ast.Item)
  /-- what frees a value (RustFree.lean) -/
  | free (i : Ast.Item)
  | fn (f : RsFn)
def RsItem.ast : RsItem → Ast.Item | .type i | .free i => i | .fn f => .fn f.ast

structure RsFile where
  items : List RsItem := []
  /-- the paths of the other generated files that it names -/
  imports : List String := []
instance : Inhabited RsFile := ⟨{}⟩

def RsFile.functions (f : RsFile) : List Read.Fn := f.items.filterMap fun | .fn g => some g.fn | _ => none
/-- The names of the types that it declares. -/
def RsFile.types (f : RsFile) : List String := f.items.filterMap fun | .type (.struct _ _ _ _ n ..) | .type (.enum _ _ _ _ n ..) => some n | _ => none
/-- A path's names: some of those in a tree are several. -/
def parts (p : List String) : List String := p.flatMap (·.splitOn "::")
/-- What it takes from rt.rs. -/
def RsFile.uses (names : Ast.Names) : List Ast.Item :=
  let has (p : List String → Bool) : Bool := names.paths.any fun q => p (parts q)
  let ns := (if has (·.head? == some "rt") then ["self"] else []) ++ ["Int", "Nat"].filter fun n => has (·.head? == some n)
  if ns.isEmpty then [] else if ns == ["self"] then [.use false ["crate", "rt"] []] else [.use false ["crate", "rt"] ns]
def RsFile.text (f : RsFile) : String :=
  let items := f.items.map (·.ast)
  Ast.file ["// Generated by leanto. Do not edit."] (RsFile.uses (Ast.namesOf items) ++ items)

def isName (x : String) : Bool := !x.isEmpty && x.all inWord && !x.front.isDigit && x != "_" && !Read.keywords.contains x
/-- What keeps the file from being written: a name that is none, or a word of the language; a comment of two lines in one; a function that
says other parameters than its tree has; and an item that is none of a generated file. -/
def RsFile.odd (f : RsFile) : List String :=
  let items := f.items.map (·.ast)
  let n := Ast.namesOf items
  let pathOk (p : List String) : Bool := !p.isEmpty && (parts p).zipIdx.all fun (x, i) => isName x || i == 0 && ["crate", "self", "Self", "true", "false"].contains x
  n.names.toList.filter (fun x => !isName x && x != "self") ++ (n.paths.toList.filter (!pathOk ·)).map Ast.join ++
    (if items.any (·.docs.any (·.any (['\n', '\r'].contains ·))) then ["a comment's line"] else []) ++
    f.items.flatMap fun
      | .type (.struct ..) | .type (.enum ..) | .free (.enum ..) | .free (.impl ..) => []
      | .type _ | .free _ => ["an item that is no type"]
      | .fn g => if g.params.map (fun | (.bind _ x, _) => x | _ => "") == g.fn.params then [] else [s!"{g.fn.name}'s parameters"]

end Leanto.Backend.Rust
