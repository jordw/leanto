import Leanto.Backend.Java.JavaAst
import tests.fixtures.small.MutateTree
/-!
# Methods of Java with one thing changed

As MutateTree.lean, of Java's own trees (JavaAst.lean). Types that only javac looks at stay as they are, and so does what an error says, and a name
that a `case` gives (what uses it is changed).
-/
namespace Small
open Leanto.Backend.Java.Ast

/-- Another type of the same form, where a program asks which one a value has, or makes one. -/
def otherClass : Ty → Ty | .app c as => .app (c ++ "X") as | t => t
partial def javaE (e : E) : List (String × E) :=
  let on (xs : List E) : List (String × List E) := oneOf javaE xs
  let one (x : E) (f : E → E) : List (String × E) := (javaE x).map fun (w, y) => (w, f y)
  match e with
  | .id "true" => [("true", .id "false")] | .id "false" => [("false", .id "true")]
  | .id x => [(s!"{x} renamed", .id (x ++ "_x"))]
  | .int n l => [(s!"{n} + 1", .int (n + 1) l)] | .chr c => [(s!"{repr c} + 1", .chr (Char.ofNat (c.toNat + 1)))] | .str s => [(s!"{repr s} and more", .str (s ++ "x"))]
  | .un o e => (s!"no {o}", e) :: one e (.un o)
  | .bin o a b => (others o).map (fun p => (s!"{o} as {p}", .bin p a b)) ++ [(s!"the left of {o}", a), (s!"the right of {o}", b)] ++ one a (.bin o · b) ++ one b (.bin o a)
  | .cond q a b => [("the other way", .cond q b a), ("the first", a), ("the second", b)] ++ one q (.cond · a b) ++ one a (.cond q · b) ++ one b (.cond q a)
  | .call f es => (fewer "argument" es).map (fun (w, es) => (w, .call f es)) ++ one f (.call · es) ++ (on es).map fun (w, es) => (w, .call f es)
  | .mem e f => (s!".{f} renamed", .mem e (f ++ "_x")) :: one e (.mem · f)
  | .new c d es => ("another class", .new (c ++ "X") d es) :: (fewer "argument" es).map (fun (w, es) => (w, .new c d es)) ++ (on es).map fun (w, es) => (w, .new c d es)
  | .is e t y => ("another class", .is e (otherClass t) y) :: one e (.is · t y)
  | .cast t e => ("another class", .cast (otherClass t) e) :: one e (.cast t)
  | .lambda x e => one e (.lambda x)
  | .idx .. | .array .. | .type _ => []
mutual
partial def javaS (s : S) : List (String × S) :=
  let one (x : E) (f : E → S) : List (String × S) := (javaE x).map fun (w, y) => (w, f y)
  match s with
  | .decl x t e => (s!"{x} renamed", .decl (x ++ "_x") t e) :: e.toList.flatMap fun e => one e (.decl x t ∘ some)
  | .set l e => one l (.set · e) ++ one e (.set l)
  | .ret e => one e .ret | .run e => one e .run
  | .cont => [("continue as return", .ret (.id "null"))]
  | .block b => (javaBody b).map fun (w, b) => (w, .block b)
  | .ifS q a b => ("the other way", .ifS q b a) :: one q (.ifS · a b) ++ (javaBody a).map (fun (w, a) => (w, .ifS q a b)) ++ (javaBody b).map fun (w, b) => (w, .ifS q a b)
  | .whileS q b => one q (.whileS · b) ++ (javaBody b).map fun (w, b) => (w, .whileS q b)
  | .switch e cs d => one e (.switch · cs d) ++ (fewer "case" cs).map (fun (w, cs) => (w, .switch e cs d)) ++
      (oneOf javaCase cs).map (fun (w, cs) => (w, .switch e cs d)) ++
      d.toList.flatMap fun d => ("no default", .switch e cs none) :: (javaBody d).map fun (w, d) => (w, .switch e cs (some d))
  | .throw _ | .forS .. => []
partial def javaCase : Case × List S → List (String × Case × List S)
  | (c, b) =>
    let named : List (String × Case × List S) := match c with
      | .consts cs => (oneOf (fun (x : String) => [(s!"{x} renamed", x ++ "_x")]) cs).map fun (w, cs) => (w, .consts cs, b)
      | .type t y => [("another class", .type (otherClass t) y, b)]
    named ++ (javaBody b).map fun (w, b) => (w, c, b)
/-- Of a body: one statement changed, or left out, or after the next. -/
partial def javaBody (b : List S) : List (String × List S) := oneOf javaS b ++ fewer "statement" b
end
/-- A method with one thing changed. (Two that are the same beside each other, in the other order, are no change.) -/
def javaMutants (m : Method) : List (String × Method) :=
  let bodies : List (String × Method) := (javaBody m.body).map fun (w, b) => (w, { m with body := b })
  let params : List (String × Method) := (fewer "parameter" m.params).map fun (w, ps) => (w, { m with params := ps })
  (bodies ++ params).filter (·.2 != m)
/-- Without the checks that refuse what the host passes in. -/
def javaBare (b : List S) : List S := b.filter fun
  -- (or nothing, where the change left that out)
  | .ifS _ [.throw _] [] | .ifS _ [] [] => false
  | _ => true

end Small
