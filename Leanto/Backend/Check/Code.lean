import Leanto.Core.Core
/-!
# The trees of generated code

What function bodies are to the models, the proofs and, for TypeScript, Python and Ruby, the printers. Rust has a tree of its own; the files of
Go and Java are trees with more in them, of which these are made (Go/GoSyntax.lean, Java/JavaFile.lean).
-/
namespace Leanto.Backend.Check.Code
open Leanto.Core

inductive X where
  | id (x : String)
  /-- `suffix`: what is written after the digits -/
  | int (n : Nat) (suffix : String := "")
  | chr (n : Nat)
  | str (s : String)
  /-- `:name`; of TypeScript, `true`, `false` or `null` -/
  | sym (s : String)
  /-- `!` `-` `*` `&` -/
  | un (o : String) (e : X)
  /-- with the operators of C: `&&`, `||`, `==`, … -/
  | bin (o : String) (a b : X)
  | cond (q a b : X)
  | call (f : X) (es : List X)
  | mem (e : X) (f : String)
  | idx (e i : X) | slice (e i j : X)
  | tup (es : List X)
  /-- `[a, b]` -/
  | arr (es : List X)
  /-- every part of `e` -/
  | dots (e : X)
  /-- `f: e`, among arguments -/
  | kw (f : String) (e : X)
  | new (cls : String) (es : List X)
  /-- `T{f: e}` -/
  | obj (cls : String) (fs : List (String × X))
  /-- `y`: a name for `e` where it is one of these -/
  | isA (e : X) (cls : List String) (y : Option String)
  | cast (ty : String) (e : X)
  | isNull (e : X)
  /-- a class, as a value -/
  | cls (c : String)
  deriving BEq, Repr, Inhabited
inductive S where
  | decl (x ty : String) (e : Option X)
  | set (x : String) (e : X)
  /-- `x.f = e` -/
  | setF (x f : String) (e : X)
  | ret (e : X)
  | cont
  | block (b : List S)
  | ifS (q : X) (a b : List S)
  /-- Cases, each with its labels and a name for the value; a default, unless the cases are all there are. -/
  | switch (e : X) (cs : List (List X × Option String × List S)) (d : Option (List S))
  | loop (b : List S)
  /-- a value that nothing keeps -/
  | run (e : X)
  -- (only in TypeScript:)
  | brk
  | whileS (q : X) (b : List S)
  /-- `x[i] = e` -/
  | setAt (x : String) (i e : X)
  deriving Repr, Inhabited
structure Fun where
  name : String
  params : List (String × String)
  body : List S
  deriving Inhabited
/-- The parameters' names. -/
def Fun.args (f : Fun) : List String := f.params.map (·.1)

/-- `f` of every part of an expression, the inner ones first. -/
partial def mapX (f : X → X) (e : X) : X :=
  let m := mapX f
  f <| match e with
  | .un o e => .un o (m e) | .bin o a b => .bin o (m a) (m b) | .cond q a b => .cond (m q) (m a) (m b)
  | .call f es => .call (m f) (es.map m) | .mem e f => .mem (m e) f | .idx e i => .idx (m e) (m i) | .slice e i j => .slice (m e) (m i) (m j)
  | .tup es => .tup (es.map m) | .arr es => .arr (es.map m) | .dots e => .dots (m e) | .kw f e => .kw f (m e) | .new c es => .new c (es.map m)
  | .obj c fs => .obj c (fs.map fun (f, e) => (f, m e)) | .isA e cs y => .isA (m e) cs y | .cast t e => .cast t (m e) | .isNull e => .isNull (m e)
  | .id _ | .int .. | .chr _ | .str _ | .sym _ | .cls _ => e
/-- `f` of every expression. -/
partial def mapS (f : X → X) : S → S
  | .decl x t e => .decl x t (e.map f) | .set x e => .set x (f e) | .setF x g e => .setF x g (f e)
  | .ret e => .ret (f e) | .cont => .cont | .brk => .brk | .run e => .run (f e) | .setAt x i e => .setAt x (f i) (f e)
  | .block b => .block (b.map (mapS f)) | .loop b => .loop (b.map (mapS f)) | .whileS q b => .whileS (f q) (b.map (mapS f))
  | .ifS q a b => .ifS (f q) (a.map (mapS f)) (b.map (mapS f))
  | .switch e cs d => .switch (f e) (cs.map fun (ls, y, b) => (ls.map f, y, b.map (mapS f))) (d.map (·.map (mapS f)))

end Leanto.Backend.Check.Code
