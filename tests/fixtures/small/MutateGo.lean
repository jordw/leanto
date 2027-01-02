import Leanto.Backend.Go.GoSyntax
import tests.fixtures.small.MutateTree
/-!
# Functions of Go with one thing changed

As MutateTree.lean, of Go's own trees (GoAst.lean). Types that only Go's compiler looks at stay as they are.
-/
namespace Small
open Leanto.Backend.Go.Ast

/-- Another type of the same form, where a program asks which one a value has, or makes one. -/
def otherTy : Ty → Ty
  | .app p as => .app (p.dropLast ++ [p.getLastD "" ++ "X"]) as | t => t
partial def goE (e : E) : List (String × E) :=
  let on (xs : List E) : List (String × List E) := oneOf goE xs
  let one (x : E) (f : E → E) : List (String × E) := (goE x).map fun (w, y) => (w, f y)
  match e with
  | .name ["true"] [] => [("true", .id "false")] | .name ["false"] [] => [("false", .id "true")]
  | .name p ts => [(s!"{".".intercalate p} renamed", .name (p.dropLast ++ [p.getLastD "" ++ "_x"]) ts)]
  | .int n => [(s!"{n} + 1", .int (n + 1))] | .chr n => [(s!"{n} + 1", .chr (n + 1))] | .str s => [(s!"{repr s} and more", .str (s ++ "x"))]
  | .un o e => (s!"no {o}", e) :: one e (.un o)
  | .bin o a b => (others o).map (fun p => (s!"{o} as {p}", .bin p a b)) ++ [(s!"the left of {o}", a), (s!"the right of {o}", b)] ++ one a (.bin o · b) ++ one b (.bin o a)
  | .call f@(.name ["rt", "Is"] [t]) es d => ("another type", .call (.name ["rt", "Is"] [otherTy t]) es d) :: (on es).map fun (w, es) => (w, .call f es d)
  | .call f es d => (if es.isEmpty then [] else [("with dots, or without", .call f es (!d))]) ++ (fewer "argument" es).map (fun (w, es) => (w, .call f es (d && !es.isEmpty))) ++
      one f (.call · es d) ++ (on es).map fun (w, es) => (w, .call f es d)
  | .conv t e => [("no conversion", e), ("another conversion", .conv (otherTy t) e)] ++ one e (.conv t)
  | .mem e f => [(s!".{f} renamed", .mem e (f ++ "_x")), (s!"without .{f}", e)] ++ one e (.mem · f)
  | .idx e i => one e (.idx · i) ++ one i (.idx e)
  | .lit t fs => (match t with | .app .. => [("another type", .lit (otherTy t) fs)] | _ => []) ++ (fewer "field" fs).map (fun (w, fs) => (w, .lit t fs)) ++
      (oneOf (fun (f, e) => (goE e).map fun (w, e) => (w, (f, e))) fs).map fun (w, fs) => (w, .lit t fs)
  | .is e t => [("another type", .is e (otherTy t)), ("as it is", e)] ++ one e (.is · t)
  | .type _ | .slice .. => []
mutual
partial def goS (s : S) : List (String × S) :=
  let one (x : E) (f : E → S) : List (String × S) := (goE x).map fun (w, y) => (w, f y)
  match s with
  | .decl (x :: xs) [e] => (s!"{x} renamed", .decl ((x ++ "_x") :: xs) [e]) :: one e (.decl (x :: xs) [·])
  | .var [x] t e => (s!"{x} renamed", .var [x ++ "_x"] t e) :: (e.toList.flatMap fun e => one e (.var [x] t ∘ some))
  | .set [l] [e] => one l (.set [·] [e]) ++ one e (.set [l] [·])
  | .ret [e] => one e (.ret [·]) | .run e => one e .run
  | .cont => [("continue as return", .ret [])]
  | .block b => (goBody b).map fun (w, b) => (w, .block b)
  | .ifS i q a b => ("the other way", .ifS i q b a) :: (if i.isSome then [] else one q (.ifS i · a b)) ++ (i.toList.flatMap fun i => (goS i).map fun (w, i) => (w, .ifS (some i) q a b)) ++
      (goBody a).map (fun (w, a) => (w, .ifS i q a b)) ++ (goBody b).map fun (w, b) => (w, .ifS i q a b)
  | .forS i q p b => (goBody b).map fun (w, b) => (w, .forS i q p b)
  | .switch e cs d => (e.toList.flatMap fun e => one e fun e => .switch (some e) cs d) ++ (fewer "case" cs).map (fun (w, cs) => (w, .switch e cs d)) ++
      (oneOf (fun (ls, b) => (oneOf goE ls).map (fun (w, ls) => (w, ls, b)) ++ (goBody b).map fun (w, b) => (w, ls, b)) cs).map (fun (w, cs) => (w, .switch e cs d)) ++
      d.toList.flatMap fun d => ("no default", .switch e cs none) :: (goBody d).map fun (w, d) => (w, .switch e cs (some d))
  | .typeSwitch y e cs d => one e (.typeSwitch y · cs d) ++ (fewer "case" cs).map (fun (w, cs) => (w, .typeSwitch y e cs d)) ++
      (oneOf (fun ((ts, b) : List Ty × List S) => (oneOf (fun (t : Ty) => [("another type", otherTy t)]) ts).map (fun (w, ts) => (w, ts, b)) ++ (goBody b).map fun (w, b) => (w, ts, b)) cs).map (fun (w, cs) => (w, .typeSwitch y e cs d)) ++
      d.toList.flatMap fun d => ("no default", .typeSwitch y e cs none) :: (goBody d).map fun (w, d) => (w, .typeSwitch y e cs (some d))
  | _ => []
/-- Of a body: one statement changed, or left out, or after the next. -/
partial def goBody (b : List S) : List (String × List S) := oneOf goS b ++ fewer "statement" b
end
/-- A function with one thing changed. (Two that are the same beside each other, in the other order, are no change.) -/
def goMutants (f : Fn) : List (String × Fn) :=
  let bodies : List (String × Fn) := (goBody f.body).map fun (w, b) => (w, { f with body := b })
  let params : List (String × Fn) := (fewer "parameter" f.params).map fun (w, ps) => (w, { f with params := ps })
  (bodies ++ params).filter (·.2 != f)

end Small
