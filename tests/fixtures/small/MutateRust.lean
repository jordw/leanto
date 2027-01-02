import tests.fixtures.small.MutateTree
import Leanto.Backend.Rust.RustText
/-! # Trees of Rust with one thing changed: as MutateTree.lean, of the trees that the model of Rust is about -/
namespace Small
open Leanto.Backend.Rust Code

/-- What a path can be another for: of those in the function, the next two. -/
def nexts (all : List String) (x : String) : List String := ((all.dropWhile (· != x)).drop 1 ++ all.takeWhile (· != x)).take 2
structure Words where
  vars : List String
  ctors : List String
def Words.path (w : Words) (p : List String) : List (String × List String) := match p.reverse with
  | ["true"] => [("true", ["false"])] | ["false"] => [("false", ["true"])]
  | x :: r =>
    let to (xs : List String) := (nexts xs x).map fun y => (s!"{x} as {y}", (y :: r).reverse)
    if r.isEmpty && w.vars.contains x then to w.vars else if w.ctors.contains x then to w.ctors else []
  | [] => []
def patMutants (w : Words) : Pat → List (String × Pat)
  | .wild => []
  | .path p => (w.path p).map fun (s, p) => (s, .path p)
  | .struct p fs m => (w.path p).map (fun (s, p) => (s, .struct p fs m)) ++
      (oneOf (fun (f, x) => (nexts (fs.map (·.2)) x).map fun y => (s!"{x} for {y}", (f, y))) fs).map fun (s, fs) => (s, .struct p fs m)
  | .tuple p x => (w.path p).map fun (s, p) => (s, .tuple p x)
mutual
partial def reMutants (w : Words) (e : RE) : List (String × RE) :=
  let one (x : RE) (f : RE → RE) : List (String × RE) := (reMutants w x).map fun (s, y) => (s, f y)
  let on (xs : List RE) (f : List RE → RE) : List (String × RE) := (oneOf (reMutants w) xs).map fun (s, xs) => (s, f xs)
  let body (b : B) (f : B → RE) : List (String × RE) := (bMutants w b).map fun (s, b) => (s, f b)
  let els (b : Option B) (f : Option B → RE) : List (String × RE) := match b with | some b => body b (f ∘ some) | none => []
  match e with
  | .path p => (w.path p).map fun (s, p) => (s, .path p)
  | .int n s => [(s!"{n} + 1", .int (n + 1) s)]
  | .chr n => [(s!"character {n} + 1", .chr (n + 1))]
  | .str s => [("a string", .str (s ++ "x"))]
  | .un o e => (if o == "!" || o == "-" then [(s!"no {o}", e)] else []) ++ one e (.un o)
  | .bin o a b => (others o).map (fun p => (s!"{o} as {p}", .bin p a b)) ++ [(s!"the left of {o}", a), (s!"the right of {o}", b)] ++ one a (.bin o · b) ++ one b (.bin o a)
  | .cast e t => one e (.cast · t)
  | .call f es => one f (.call · es) ++ on es (.call f) ++ (fewer "argument" es).map fun (s, es) => (s, .call f es)
  | .method e m es =>
    (match m with | "is_some" => [("is_some", .method e "is_none" es)] | "is_none" => [("is_none", .method e "is_some" es)] | "tail" | "head" | "node" => [(s!"no {m}", e)] | _ => []) ++
      one e (.method · m es) ++ on es (.method e m) ++ (fewer "argument" es).map fun (s, es) => (s, .method e m es)
  | .field e f => (s!"no .{f}", e) :: one e (.field · f)
  | .index a b => one a (.index · b) ++ one b (.index a)
  | .tuple es => on es .tuple ++ (fewer "part" es).map fun (s, es) => (s, .tuple es)
  | .struct p fs b => (w.path p).map (fun (s, p) => (s, .struct p fs b)) ++ (oneOf (fun (f, e) => (reMutants w e).map fun (s, e) => (s, (f, e))) fs).map (fun (s, fs) => (s, .struct p fs b)) ++
      (List.range fs.length).map fun i => (s!"field {i} left out", .struct p (fs.eraseIdx i) b)
  | .isMatch e ps => one e (.isMatch · ps) ++ (oneOf (patMutants w) ps).map fun (s, ps) => (s, .isMatch e ps)
  | .ifE q a b => [("the other way", .ifE q (b.getD (.mk [] none)) (some a))] ++ one q (.ifE · a b) ++ body a (.ifE q · b) ++ els b (.ifE q a)
  | .ifLet p e a b => (patMutants w p).map (fun (s, p) => (s, .ifLet p e a b)) ++ one e (.ifLet p · a b) ++ body a (.ifLet p e · b) ++ els b (.ifLet p e a)
  | .matchE e as => one e (.matchE · as) ++ (oneOf (fun (ps, e) => (oneOf (patMutants w) ps).map (fun (s, ps) => (s, (ps, e))) ++ (reMutants w e).map fun (s, e) => (s, (ps, e))) as).map (fun (s, as) => (s, .matchE e as)) ++
      (List.range as.length).map fun i => (s!"arm {i} left out", .matchE e (as.eraseIdx i))
  | .block b => body b .block
  | .ret e => one e .ret
  | .unreachable | .cont => []
partial def stMutants (w : Words) (s : St) : List (String × St) :=
  let one (x : RE) (f : RE → St) : List (String × St) := (reMutants w x).map fun (s, y) => (s, f y)
  match s with
  | .letS x t e => (match e with | some e => one e (.letS x t ∘ some) | none => [])
  | .letElse p e b => (patMutants w p).map (fun (s, p) => (s, .letElse p e b)) ++ one e (.letElse p · b)
  | .assign x e => (nexts w.vars x).map (fun y => (s!"{x} as {y}", .assign y e)) ++ one e (.assign x)
  | .run e => one e .run
partial def bMutants (w : Words) : B → List (String × B)
  | .mk ss e => (oneOf (stMutants w) ss).map (fun (s, ss) => (s, .mk ss e)) ++ (match e with | some e => (reMutants w e).map fun (s, e) => (s, .mk ss (some e)) | none => []) ++
      (List.range ss.length).map fun i => (s!"statement {i} left out", .mk (ss.eraseIdx i) e)
end
/-- A function with one thing changed. -/
def rustMutants (f : Code.Fn) : List (String × Code.Fn) :=
  let n := Ast.namesOf [.fn { name := "f", params := [], ret := none, body := f.ast }]
  let ends := n.paths.toList.filterMap fun p => p.getLast?
  let w : Words := { vars := (f.params ++ f.body.names).eraseDups, ctors := (ends.filter fun x => x.front.isUpper).eraseDups }
  -- (two equal arguments changed for each other are no change)
  ((bMutants w f.body).filter fun (_, b) => b.ast.lines != f.body.ast.lines).map (fun (s, b) => (s, { f with body := b })) ++ [("a loop, or none", { f with loop := !f.loop })]
end Small
