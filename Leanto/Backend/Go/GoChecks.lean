import Leanto.Backend.Go.GoSame
import Leanto.Backend.TypeScript.Checks
/-!
# The checks of what a caller passes: how they are written

Go's compiler checks an argument's type, but a type of Go's can have more values than Lean's: a number that no constant of an
enumeration has, an interface that is `nil`, text that isn't UTF-8, a rune that is no character. For each type that has such values in
it, a file has a function that says whether there are none: `isRule(v)`. `checkBody` is what it is written as; GoChecksProof.lean shows
that a value which holds one of Lean's is let through.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification
open Leanto.Backend.Go (Data)
open Check.Read Leanto.Backend.Tree
open TypeScript (Ty.same)

/-- The function that asks it of a type. -/
abbrev Checkers := List (Ty × String)
/-- `Map<…>`: the runtime remembers which it asked about (`Map.Asked`, rt.go). -/
def isMap : Ty → Bool | .data l => l.toList.take 4 == ['M', 'a', 'p', '<'] | _ => false
/-- Whether `e` is one of `t`'s values, if that has to be asked. -/
def ask (T : Checkers) (t : Ty) (e : X) : Option X := match t with
  | .str => some (rt "IsStr" [e])
  | .char => some (rt "IsChar" [e])
  | t => (T.find? fun p => Ty.same p.1 t).map fun p => if isMap t then .call (.mem e "Asked") [.id p.2] else .call (.id p.2) [e]
def vX : X := .id "v"
def ands : List X → X | [] => .id "true" | a :: xs => xs.foldl (.bin "&&") a
def ors : List X → X | [] => .id "false" | a :: xs => xs.foldl (.bin "||") a
def asks (W : Tree.W) (T : Checkers) (e : X) (fs : List (String × Ty)) : List X := fs.filterMap fun (f, t) => ask T t (.mem e (W.field f))
def orNil (q : X) : X := .bin "||" (.bin "==" vX (.id "nil")) q
/-- … where `d` is no list, option or map. -/
def plainBody (W : Tree.W) (T : Checkers) (d : Data) : Option (List S) := match d.shape with
  | .enum => if Names.has (d.ctors.map (W.ctor d ·.1)) "v" then none else some [.ret (ors (d.ctors.map fun p => .bin "==" vX (.id (W.ctor d p.1))))]
  | .pair => match d.ctors with
    | [(_, [(_, a), (_, b)])] => some [.ret (ands ((ask T a (.mem vX "A")).toList ++ (ask T b (.mem vX "B")).toList))]
    | _ => none
  | .struct => match d.ctors with
    | [(_, fs)] => some [.ret (ands (asks W T vX fs))]
    | _ => none
  | .union =>
    -- `switch v := v.(type)`, where one of the cases looks at `v`
    let named (b : List S) : List S := if d.ctors.any fun p => !(asks W T vX p.2).isEmpty then .decl "v" "" (some vX) :: b else b
    some [.switch vX (d.ctors.map fun p => ([.id (W.ctor d p.1)], none, named [.ret (ands (asks W T vX p.2))])) (some (named [.ret (.id "false")]))]
  | _ => none
/-- The body of the function that asks whether `v` is one of `t`'s values; none where every value of Go's is. -/
def checkBody (W : Tree.W) (T : Checkers) (t : Ty) : Option (List S) := match t with
  | .arr a => (ask T a (.idx vX (meth (.id "i") "Int"))).map fun q =>
    [.decl "i" "" (some (rt "NatOf" [.int 0])),
     .loop [.ifS (.un "!" (meth (.id "i") "Lt" [rt "Len" [vX]])) [.ret (.id "true")] [],
            .ifS (.un "!" q) [.ret (.id "false")] [],
            .set "i" (meth (.id "i") "Add" [rt "NatOf" [.int 1]])]]
  | t => (W.data t).bind fun d => match d.kind with
    | .list | .chars => none
    | .opt => match d.ctors with
      | [_, (_, [(_, a)])] => (ask T a (.un "*" vX)).map fun q => [.ret (orNil q)]
      | _ => none
    | .map => match d.ctors with
      | [_, (_, fs)] => some [.ret (orNil (ands (asks W T vX fs)))]
      | _ => none
    | _ => plainBody W T d

/-! ## Their text -/

/-- The text of what is above, and how tightly it binds. -/
partial def showX : X → String × Nat
  | .id x => (x, 7)
  | .int n _ => (toString n, 7)
  | .un o e => (o ++ at_ 6 e, 6)
  | .bin o a b => let n := if o == "||" then 1 else if o == "&&" then 2 else 3; (s!"{at_ n a} {o} {at_ (n + 1) b}", n)
  | .mem e f => (s!"{at_ 7 e}.{f}", 7)
  | .idx a i => (s!"{at_ 7 a}[{(showX i).1}]", 7)
  | .call f es => (s!"{at_ 7 f}({", ".intercalate (es.map (showX · |>.1))})", 7)
  | .str s => (TypeScript.quote s, 7)
  | _ => ("?", 7)
where at_ (n : Nat) (e : X) : String := let (s, m) := showX e; if m < n then s!"({s})" else s
/-- … and of statements; `args`: the type arguments of a `switch`'s types. -/
partial def showS (args : String) : S → List String
  | .decl x _ (some e) => [s!"{x} := {(showX e).1}"]
  | .set x e => [s!"{x} = {(showX e).1}"]
  | .ret e => [s!"return {(showX e).1}"]
  | .run e => [(showX e).1]
  | .ifS q a _ => s!"if {(showX q).1} \{" :: inside a ++ ["}"]
  | .loop b => "for {" :: inside b ++ ["}"]
  | .switch e cs d =>
    let as := cs.map (fun (ls, _, b) => (s!"case {", ".intercalate (ls.map fun l => (showX l).1 ++ args)}:", b)) ++ d.toList.map ("default:", ·)
    let named := as.any fun (_, b) => b matches .decl .. :: _
    s!"switch {if named then "v := " else ""}{(showX e).1}.(type) \{" :: as.flatMap (fun (l, b) => l :: inside (if named then b.drop 1 else b)) ++ ["}"]
  | _ => ["?"]
where inside (b : List S) : List String := (b.flatMap (showS args)).map ("\t" ++ ·)
def showBody (b : List S) (args : String := "") : String := String.join ((b.flatMap (showS args)).map fun l => s!"\t{l}\n")

/-! ## The functions that a host calls -/

/-- Of `ts`, those of which it has to be asked whether a value is one: which hold a type of which it has to. -/
partial def toCheck (W : Tree.W) (ts : List Ty) (found : List Ty := []) : List Ty :=
  let T : Checkers := found.map (·, "")
  let part (t : Ty) : Bool := (ask T t vX).isSome
  let more := ts.filter fun t => !found.contains t && match t with
    | .arr a => part a
    | t => match W.data t with
      | none => false
      | some d => if d.kind == .list || d.kind == .chars then false else d.shape == .enum || d.shape == .union || d.ctors.any (·.2.any (part ·.2))
  if more.isEmpty then found else toCheck W ts (found ++ more)
/-- What a type's values are, in words. -/
def inWords (W : Tree.W) (text : Ty → String) : Nat → Ty → String
  | 0, t => text t
  | n + 1, t => match t with
    | .str => "a string of UTF-8" | .char => "a character"
    | .arr a => s!"a slice, each element {inWords W text n a}"
    | t => match W.data t with
      | none => text t
      | some d => match d.kind, d.shape, d.ctors with
        | .opt, _, [_, (_, [(_, a)])] => s!"a pointer to {inWords W text n a}, or nil"
        | .map, _, [_, (_, _ :: (_, k) :: (_, v) :: _)] => s!"a map from {inWords W text n k} to {inWords W text n v}"
        | .map, _, _ | .list, _, _ | .chars, _, _ => text t
        | _, .enum, cs => s!"one of {", ".intercalate (cs.map fun (k, _) => W.ctor d k)}"
        | _, .pair, [(_, [(_, a), (_, b)])] => s!"a pair of {inWords W text n a} and {inWords W text n b}"
        | _, .union, cs => s!"one of {", ".intercalate (cs.map fun (k, _) => W.ctor d k)}{if cs.all (·.2.isEmpty) then "" else ", each field with a value of its type"}"
        | _, _, _ => let x := text t; s!"{if ["A", "E", "I", "O", "U"].contains (x.take 1).toString then "an" else "a"} {x}, each field with a value of its type"

/-- One `if !isT(x) { panic(…) }` for each argument that has to be asked about, and then `last`. -/
def guarded (T : Checkers) (last : S) (why : String → Ty → String) : List (String × Ty) → List S
  | [] => [last]
  | (p, t) :: ps => match ask T t (.id p) with
    | some q => .ifS (.un "!" q) [.run (.call (.id "panic") [.str (why p t)])] [] :: guarded T last why ps
    | none => guarded T last why ps
end Leanto.Backend.Go.Tree
