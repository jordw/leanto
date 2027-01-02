import Leanto.Backend.Check.Code
/-! What is in a tree. -/
namespace Leanto.Backend.Check.Code

/-- The expressions that one is made of. -/
def X.kids : X → List X
  | .id _ | .int .. | .chr _ | .str _ | .sym _ | .cls _ => []
  | .un _ e | .mem e _ | .dots e | .kw _ e | .isA e _ _ | .cast _ e | .isNull e => [e]
  | .bin _ a b | .idx a b => [a, b]
  | .cond a b c | .slice a b c => [a, b, c]
  | .call f es => f :: es
  | .tup es | .arr es | .new _ es => es
  | .obj _ fs => fs.map (·.2)
/-- Whether `p` is so of the expression or of one in it. -/
partial def X.has (p : X → Bool) (e : X) : Bool := p e || e.kids.any (X.has p)
/-- What `f` says of the expression and of all in it. -/
partial def X.all {α} (f : X → List α) (e : X) : List α := f e ++ e.kids.flatMap (X.all f)

/-- The expressions of a statement, and the statements in it. -/
def S.kids : S → List X × List S
  | .decl _ _ e => (e.toList, [])
  | .set _ e | .setF _ _ e | .ret e | .run e => ([e], [])
  | .setAt _ i e => ([i, e], [])
  | .cont | .brk => ([], [])
  | .block b | .loop b => ([], b)
  | .ifS q a b => ([q], a ++ b)
  | .whileS q b => ([q], b)
  | .switch e cs d => (e :: cs.flatMap (·.1), cs.flatMap (·.2.2) ++ d.getD [])
partial def S.all {α} (f : S → List α) (g : X → List α) (s : S) : List α := f s ++ s.kids.1.flatMap (X.all g) ++ s.kids.2.flatMap (S.all f g)

end Leanto.Backend.Check.Code
