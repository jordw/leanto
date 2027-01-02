import Leanto.Backend.Check.Kids
/-!
# Trees with one thing changed

For the tests that the comparison of a generated file with the proved program refuses a file that does something else: `S.mutants` and
`X.mutants` have the tree with one operator, number, name or part changed, for each place where there is one.
-/
namespace Small
open Leanto.Backend.Check.Code

/-- Each list that has one of `xs` changed as `f` does. -/
def oneOf {α} (f : α → List (String × α)) (xs : List α) : List (String × List α) :=
  xs.zipIdx.flatMap fun (x, i) => (f x).map fun (w, y) => (w, xs.set i y)
/-- With parts that are left out, and two beside each other in the other order. -/
def fewer {α} (what : String) (xs : List α) : List (String × List α) :=
  (List.range xs.length).map (fun i => (s!"{what} {i} left out", xs.eraseIdx i)) ++
    (List.range (xs.length - 1)).filterMap fun i => match xs[i]?, xs[i + 1]? with | some a, some b => some (s!"{what} {i} after the next", (xs.set i b).set (i + 1) a) | _, _ => none

def others : String → List String
  | "+" => ["-"] | "-" => ["+"] | "*" => ["+"] | "<" => ["<=", ">"] | "<=" => ["<", ">="] | ">" => [">=", "<"] | ">=" => [">", "<="]
  | "&&" => ["||"] | "||" => ["&&"] | "==" => ["!="] | "!=" => ["=="] | "===" => ["!=="] | "!==" => ["==="] | "/" => ["%"] | "//" => ["%"] | "%" => ["*"] | _ => []

/-- `same`: what doesn't count as a change (`a == b` for `b == a`, say). -/
partial def X.mutants (e : X) : List (String × X) :=
  let on (xs : List X) : List (String × List X) := oneOf X.mutants xs
  let one (x : X) (f : X → X) : List (String × X) := (X.mutants x).map fun (w, y) => (w, f y)
  let here : List (String × X) := match e with
    | .id x => [(s!"{x} renamed", .id (x ++ "_x"))]
    | .int n s => [(s!"{n} + 1", .int (n + 1) s)]
    | .chr n => [(s!"{n} + 1", .chr (n + 1))]
    | .str s => [(s!"{repr s} and more", .str (s ++ "x"))]
    | .sym "true" => [("true", .sym "false")] | .sym "false" => [("false", .sym "true")]
    | .sym s => [(s!":{s} renamed", .sym (s ++ "_x"))] | .cls c => [(s!"{c} renamed", .cls (c ++ "X"))] | .kw f e => [(s!"{f}: renamed", .kw (f ++ "_x") e)]
    | .un o e => [(s!"no {o}", e)]
    | .bin o a b => (others o).map (fun p => (s!"{o} as {p}", .bin p a b)) ++ [(s!"the left of {o}", a), (s!"the right of {o}", b)]
    | .cond q a b => [("the other way", .cond q b a), ("always", a)]
    | .mem e f => [(s!".{f} renamed", .mem e (f ++ "_x")), (s!"without .{f}", e)]
    | .isNull e => [("not null", .un "!" (.isNull e))]
    | .isA e cs y => [("another class", .isA e (cs.map (· ++ "X")) y), ("not one", .un "!" (.isA e cs y))]
    | .call f es => (fewer "argument" es).map fun (w, es) => (w, .call f es)
    | .new c es => (c ++ "X", .new (c ++ "X") es) :: (fewer "argument" es).map fun (w, es) => (w, .new c es)
    | .tup es => (fewer "part" es).map fun (w, es) => (w, .tup es)
    | .arr es => (fewer "part" es).map fun (w, es) => (w, .arr es)
    | .obj c fs => (fewer "field" fs).map fun (w, fs) => (w, .obj c fs)
    | _ => []
  here ++ match e with
    | .un o e => one e (.un o) | .mem e f => one e (.mem · f) | .dots e => one e .dots | .kw f e => one e (.kw f) | .isA e cs y => one e (.isA · cs y)
    | .cast t e => one e (.cast t) | .isNull e => one e .isNull
    | .bin o a b => one a (.bin o · b) ++ one b (.bin o a) | .idx a b => one a (.idx · b) ++ one b (.idx a)
    | .cond a b c => one a (.cond · b c) ++ one b (.cond a · c) ++ one c (.cond a b) | .slice a b c => one a (.slice · b c) ++ one b (.slice a · c) ++ one c (.slice a b)
    | .call f es => one f (.call · es) ++ (on es).map fun (w, es) => (w, .call f es)
    | .tup es => (on es).map fun (w, es) => (w, .tup es) | .arr es => (on es).map fun (w, es) => (w, .arr es) | .new c es => (on es).map fun (w, es) => (w, .new c es)
    | .obj c fs => (oneOf (fun (f, e) => (X.mutants e).map fun (w, e) => (w, (f, e))) fs).map fun (w, fs) => (w, .obj c fs)
    | _ => []
mutual
partial def S.mutants (s : S) : List (String × S) :=
  let one (x : X) (f : X → S) : List (String × S) := (X.mutants x).map fun (w, y) => (w, f y)
  match s with
  | .decl x t (some e) => (s!"{x} renamed", .decl (x ++ "_x") t (some e)) :: one e (.decl x t ∘ some)
  | .decl x t none => [(s!"{x} renamed", .decl (x ++ "_x") t none)]
  | .set x e => (s!"{x} renamed", .set (x ++ "_x") e) :: one e (.set x)
  | .setF x f e => one e (.setF x f) | .setAt x i e => one i (.setAt x · e) ++ one e (.setAt x i)
  | .ret e => one e .ret | .run e => one e .run
  | .cont => [("continue as break", .brk)] | .brk => [("break as continue", .cont)]
  | .block b => (bodies b).map fun (w, b) => (w, .block b)
  | .loop b => (bodies b).map fun (w, b) => (w, .loop b)
  | .whileS q b => one q (.whileS · b) ++ (bodies b).map fun (w, b) => (w, .whileS q b)
  | .ifS q a b => ("the other way", .ifS q b a) :: one q (.ifS · a b) ++ (bodies a).map (fun (w, a) => (w, .ifS q a b)) ++ (bodies b).map fun (w, b) => (w, .ifS q a b)
  | .switch e cs d => one e (.switch · cs d) ++ (fewer "case" cs).map (fun (w, cs) => (w, .switch e cs d)) ++
      (oneOf (fun (ls, y, b) => (oneOf X.mutants ls).map (fun (w, ls) => (w, ls, y, b)) ++ (bodies b).map fun (w, b) => (w, ls, y, b)) cs).map (fun (w, cs) => (w, .switch e cs d)) ++
      match d with | some d => ("no default", .switch e cs none) :: (bodies d).map fun (w, d) => (w, .switch e cs (some d)) | none => []
/-- Of a body: one statement changed, or left out, or after the next. -/
partial def bodies (b : List S) : List (String × List S) := oneOf S.mutants b ++ fewer "statement" b
end
/-- A function with one thing changed. -/
def Fun.mutants (f : Fun) : List (String × Fun) :=
  (bodies f.body).map (fun (w, b) => (w, { f with body := b })) ++ (fewer "parameter" f.params).map fun (w, ps) => (w, { f with params := ps })

end Small
