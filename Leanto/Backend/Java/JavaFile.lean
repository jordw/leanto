import Leanto.Backend.Java.JavaReal
import Leanto.Backend.Java.JavaPrint
import Leanto.Backend.Java.JavaRead
import Leanto.Backend.Text
/-!
# What a generated Java file means

JavaRead.lean says how a file is written; `read` says what is meant: which class, method or number each name stands for, and what Java
does because of the types without the text saying so. It takes the `long` out of a `Long`, and fails if there is none, where a variable
is declared `long`, and in both sides of a `?:` if one is a number; and `==` of two objects asks whether they are one object, which is
refused here. A name for a value whose class is known (`x instanceof C y`) is `(C) x`.
-/
namespace Leanto.Backend.Java
open Leanto.Backend.Text
open Leanto.Backend.Dyn (Cls)
open Check.Read (X S Fun)
namespace File
open Read (Parts Class)

/-! ## Types -/

inductive T where
  /-- `long`, `int`, `boolean` -/
  | prim (x : String)
  /-- a class, by its name in what is proved, and its arguments; none are known of `new C<>(…)` -/
  | cls (c : String) (args : List T)
  /-- a parameter of a type -/
  | par (x : String)
  /-- `null` -/
  | nul
  | any
  deriving BEq, Repr, Inhabited
partial def splitArgs (depth : Nat) (acc : List Char) : List Char → List String
  | [] => [String.ofList acc.reverse]
  | ',' :: r => if depth == 0 then String.ofList acc.reverse :: splitArgs 0 [] r else splitArgs depth (',' :: acc) r
  | c :: r => splitArgs (if c == '<' then depth + 1 else if c == '>' then depth - 1 else depth) (c :: acc) r
/-- A type's name and its arguments; `C<>` has none. -/
def apart (s : String) : String × List String := match s.splitOn "<" with
  | [x] => (x, [])
  | x :: _ => let a := ((s.drop (x.length + 1)).dropEnd 1).toString; (x, if a.isEmpty then [] else splitArgs 0 [] a.toList)
  | [] => (s, [])

/-- A file: how the names of what it has begin, and what it has. -/
structure At where
  as : String
  has : Parts
/-- `m.x`; of the file that is proved the names are as they are written. -/
def pathed (m x : String) : String := if m.isEmpty then x else m ++ "." ++ x
def Parts.types (p : Parts) : List String := p.classes.map (·.name) ++ p.unions ++ p.enums.map (·.1)
/-- A record of an interface goes by its constructor's name: that is `NValue` if `N` would hide something. -/
def plain (c : String) : String := match c.splitOn "." with
  | [i, r] => if r.endsWith "Value" then let n := (r.dropEnd 5).toString; if n == i || reservedTypes.contains n then i ++ "." ++ n else c else c
  | _ => c
def runtimeTypes : List String := ["Rt.List", "Rt.Array", "Rt.Pair", "Rt.Some", "Rt.Map", "Rt.Set"]
/-- What the type `c` is, where it is written in the interface `of` (or not in one) of the file `f`. -/
def resolve (f : At) (others : List At) (of : Option String) (c : String) : Option String :=
  if runtimeTypes.contains c || ["BigInteger", "String", "Long", "Integer", "Boolean", "Object"].contains c then some c
  else if ["java.util.function.Function", "java.util.function.BiFunction"].contains c then some c else
  let own (c : String) : Option String := if (Parts.types f.has).contains c then some (pathed f.as (plain c)) else none
  if (c.takeWhile (· != '.')).toString.front.isUpper then
    -- (what the interface has comes first)
    match of with
    | some i => if (Parts.types f.has).contains (i ++ "." ++ (c.splitOn ".").headD "") then own (i ++ "." ++ c) else top c own
    | none => top c own
  else match others.filterMap fun g => if c.startsWith (g.has.path ++ ".") then
      let x := (c.drop (g.has.path.length + 1)).toString; if (Parts.types g.has).contains x then some (pathed g.as (plain x)) else none else none with
    | [x] => some x | _ => none
where top (c : String) (own : String → Option String) : Option String :=
  if c.startsWith (f.has.outer ++ ".") then own (c.drop (f.has.outer.length + 1)).toString
  else if c == "List" && !(Parts.types f.has).contains c then some "java.util.List" else own c
partial def typeOf (f : At) (others : List At) (of : Option String) (params : List String) (s : String) : T :=
  if ["long", "int", "boolean"].contains s then .prim s else
  if params.contains s then .par s else
  let (c, as) := apart s
  match resolve f others of c with | some c => .cls c (as.map (typeOf f others of params)) | none => .any

/-- The type with what the parameters stand for. -/
partial def T.with (ps : List (String × T)) : T → T | .par x => (ps.lookup x).getD .any | .cls c as => .cls c (as.map (T.with ps)) | t => t

/-- What is known of all of the files: the records' parameters and components, the constants, and what the methods give. -/
structure Known where
  records : List (String × List String × List (String × T))
  enums : List String
  methods : List (String × String × T)
def ofRuntime : List (String × List String × List (String × T)) :=
  let A := T.par "A"; let B := T.par "B"; let tree := T.cls "Rt.Map" [A, B]
  [("Rt.List", ["A"], [("head", A), ("tail", .cls "Rt.List" [A])]), ("Rt.Pair", ["A", "B"], [("first", A), ("second", B)]), ("Rt.Some", ["A"], [("val", A)]),
    ("Rt.Map", ["A", "B"], [("size", .cls "BigInteger" []), ("key", A), ("val", B), ("left", tree), ("right", tree)]),
    ("Rt.Set", ["A"], [("tree", .cls "Rt.Map" [A, .cls "Boolean" []])])]
/-- Of the file `f`; the methods by the names that it has for them itself, with their names in what is proved. -/
def knownOf (f : At) (others : List At) : Known :=
  let rest (g : At) := (f :: others).filter (·.has.path != g.has.path)
  let records (g : At) := g.has.classes.map fun c => (pathed g.as (plain c.name), c.params, c.fields.map fun (x, t) => (x, typeOf g (rest g) c.of c.params t))
  { records := ofRuntime ++ (f :: others).flatMap records
    enums := (f :: others).flatMap fun g => g.has.enums.map fun (n, _) => pathed g.as n
    methods := (f.has.fns.map fun m => (m.fn.name, pathed f.as m.fn.name, typeOf f others none [] m.gives)) ++
      others.flatMap fun g => (g.has.fns.filter (·.shown)).map fun m => (g.has.path ++ "." ++ m.fn.name, pathed g.as m.fn.name, typeOf g (rest g) none [] m.gives) }

/-! ## Expressions -/

structure Env where
  f : At
  others : List At
  /-- the interface that the text is in -/
  of : Option String := none
  known : Known
  vars : List (String × T) := []
  /-- names for a variable's parts: what each is, its type, and the variable -/
  names : List (String × X × T × String) := []
abbrev Ex := Except String
def number : T → Option String
  | .prim x => some x | .cls "Long" _ => some "long" | .cls "Integer" _ => some "int" | .cls "Boolean" _ => some "boolean" | _ => none
def isPrim : T → Bool | .prim _ => true | _ => false
def isBox (t : T) : Bool := (number t).isSome && !isPrim t
/-- `x` where Java wants a `t`: a number is taken out of its object, or none is there. -/
def as_ (t : T) (x : X × T) : X := match t with | .prim p => if x.2 == t && Tree.isCall x.1 then x.1 else .cast p x.1 | _ => x.1
def path? : X → Option String := X.path?
/-- The variable that `x` is a part of, if it is one: it is the same whenever it is read, until that variable is another. -/
partial def root : X → Option String
  | .id x => some x | .mem e _ => root e | .call (.mem e f) [] => if f == "apply" then none else root e | .cast _ e => root e | _ => none
def big (n : Int) : X := if n < 0 then .un "-" (.int n.natAbs "B") else .int n.natAbs "B"
/-- What a function of Rt.java gives. -/
def gives (f : String) (ts : List T) : T :=
  let int := T.cls "BigInteger" []
  let of (c : String) : T := match ts with | .cls _ [a] :: _ => .cls c [a] | _ => .cls c []
  if ["natSub", "natDiv", "natMod", "intDiv", "intMod", "intToNat", "ofU64"].contains f then int
  else if f == "charOfNat" then .prim "int" else if ["strLt", "badNat", "badChar", "badString", "badArray", "badList"].contains f then .prim "boolean"
  else if f == "string" then .cls "String" [] else if f == "chars" then .cls "Rt.List" [.cls "Integer" []]
  else if f == "listOf" then of "Rt.List" else if ["array", "Array.copyOf"].contains f then of "Rt.Array" else if f == "empty" then .cls "Rt.Array" []
  else if ["set", "push", "append", "slice", "reverse", "reverseOnto", "hostResult"].contains f then ts.headD .any else .any
def Env.type (E : Env) (t : String) : T := typeOf E.f E.others E.of [] t
def Env.known? (E : Env) (t : String) : Except String T := match E.type t with | .any => .error s!"the type {t}" | t => .ok t
def nameOfT : T → String | .prim x | .par x => x | .cls c _ => c | _ => "?"

mutual
partial def expr (E : Env) (e : X) : Ex (X × T) := match e with
  | .id "true" => return (.id "true", .prim "boolean")
  | .id "false" => return (.id "false", .prim "boolean")
  | .id "null" => return (.id "null", .nul)
  | .id x => do
    if let some (e, t, _) := E.names.lookup x then return (e, t)
    if let some t := E.vars.lookup x then return (.id x, t)
    if let some n := E.f.has.numbers.lookup x then return (big n, .cls "BigInteger" [])
    throw s!"the name {x}"
  | .int n s => return (.int n s, .prim (if s == "L" then "long" else "int"))
  | .str s => return (.str s, .cls "String" [])
  | .chr _ => throw "a character that is compared with nothing"
  | .un o a => do let (a, t) ← expr E a; return (.un o a, match number t with | some p => .prim p | none => .any)
  | .bin o a b => bin E o a b
  | .cond q a b => do
    let (q, _) ← expr E q; let (a, s) ← expr E a; let (b, t) ← expr E b
    match number s, number t with
    | some x, some y =>
      -- (an `int` would be made a `long`)
      if x != y then throw "a number or another"
      if isPrim s || isPrim t then return (.cast "there" (.cond q a b), .prim x)
      -- two objects are no numbers; (that `null` is none of them is said of more than Java does)
      if asObject a && asObject b then return (.cond q a b, s) else return (.cast "there" (.cond q a b), s)
    | some x, none => if t == .nul then return (.cond q a b, .cls (box x) []) else throw "a number or something else"
    | none, some y => if s == .nul then return (.cond q a b, .cls (box y) []) else throw "a number or something else"
    | none, none =>
      if s == .any && t == .any then throw "one of two things that aren't known"
      return (.cond q a b, if s == .nul || s == .any then t else s)
  | .new c es => do
    let (c', _) := apart c
    let some n := resolve E.f E.others E.of c' | throw s!"new {c}"
    unless (E.known.records.lookup n).isSome do throw s!"new {c}"
    return (.new n (← es.mapM fun e => return (← expr E e).1), match E.type c with | .cls n as => .cls n as | t => t)
  | .isA e cs none => do
    let (e, _) ← expr E e
    return (.isA e (← cs.mapM E.record) none, .prim "boolean")
  | .isA _ _ (some y) => throw s!"{y}, a name for what may not be there"
  | .cast t e => do
    let (e, _) ← expr E e
    let t ← E.known? t
    return (.cast (nameOfT t) e, t)
  | .mem .. => match path? e with
    | some p => do
      if let some n := [("BigInteger.ZERO", 0), ("BigInteger.ONE", 1), ("BigInteger.TWO", 2), ("BigInteger.TEN", 10)].lookup p then return (big n, .cls "BigInteger" [])
      let c := (p.splitOn ".").getLastD ""
      let some n := resolve E.f E.others E.of (p.dropEnd (c.length + 1)).toString | throw s!"the name {p}"
      unless E.known.enums.contains n do throw s!"the name {p}"
      return (.sym c, .cls n [])
    | none => throw "a part"
  | .call g es => call E g es
  | _ => throw "an expression"
where
  asObject : X → Bool | .cast "there" _ => false | .cast t _ => ["Long", "Integer", "Boolean"].contains t | .cond .. | .id "null" => true | _ => false
  box (p : String) : String := if p == "long" then "Long" else if p == "int" then "Integer" else "Boolean"
partial def Env.record (E : Env) (t : String) : Ex String := match resolve E.f E.others E.of (apart t).1 with
  | some c => if (E.known.records.lookup c).isSome then .ok c else .error s!"the class {t}"
  | none => .error s!"the class {t}"
partial def bin (E : Env) (o : String) (a b : X) : Ex (X × T) := do
  let side (e : X) : Ex (X × T) := match e with | .chr n => return (.int n, .prim "int") | e => expr E e
  if ["==", "!="].contains o then
    if b == .id "null" then
      let (x, t) ← expr E a
      if isPrim t then throw "a number that is compared with null"
      return (if o == "==" then .isNull x else .un "!" (.isNull x), .prim "boolean")
    let (x, s) ← side a; let (y, t) ← side b
    -- one of the two has to be a number, or both a constant
    let ok : Bool := match number s, number t with
      | some _, some _ => isPrim s || isPrim t
      | none, none => match s, t with | .cls c _, .cls d _ => c == d && E.known.enums.contains c | _, _ => false
      | some _, none => isPrim s && t == .any | none, some _ => isPrim t && s == .any
    unless ok do throw s!"{o} of two objects"
    return (.bin o (taken E a x s) (taken E b y t), .prim "boolean")
  let (x, s) ← side a; let (y, t) ← side b
  if ["<", "<=", ">", ">=", "&&", "||"].contains o then return (.bin o x y, .prim "boolean")
  if o == ">>>" then return (.bin o x y, (number s).elim .any .prim)
  let t := match number s, number t with
    | some "long", some _ | some _, some "long" => T.prim "long" | some x, some _ => .prim x
    | _, _ => if o == "+" && (s == .cls "String" [] || t == .cls "String" []) then .cls "String" [] else .any
  return (.bin o x y, t)
/-- A side of `==`: that a `Long` is made a `long` there is so without saying it. -/
partial def taken (E : Env) (e x : X) (t : T) : X := match e, x, t with
  | .cast _ e, .cast _ y, .prim p => match expr E e with | .ok (_, u) => if isBox u && number u == some p then y else x | _ => x
  | _, x, _ => x
partial def call (E : Env) (g : X) (es : List X) : Ex (X × T) := do
  let int := T.cls "BigInteger" []
  if let some p := path? g then
    -- (a variable's method is none of a type's)
    let first := (p.splitOn ".").headD ""
    unless (E.vars.lookup first).isSome || (E.names.lookup first).isSome || (E.f.has.numbers.lookup first).isSome || p.startsWith "BigInteger." && p != "BigInteger.valueOf" do
      if p == "BigInteger.valueOf" then
        if let [.call (.mem a "size") []] := es then
          let (a, t) ← expr E a
          if let .cls "Rt.Array" _ := t then return (.mem a "size()", int)
        return (.call (.id p) (← es.mapM fun e => return (← expr E e).1), int)
      if first == "Rt" then
        let f := (p.drop 3).toString
        let mut xs := []; let mut ts := []
        for e in es do
          match e with
          | .obj "lambda" [(y, q)] =>
            if (E.vars.lookup y).isSome || (E.names.lookup y).isSome then throw s!"the variable {y}"
            let t := match f, ts with | "hostResult", t :: _ => t | _, .cls _ [a] :: _ => a | _, _ => .any
            xs := xs ++ [.obj "lambda" [(y, (← expr { E with vars := (y, t) :: E.vars } q).1)]]; ts := ts ++ [.any]
          | e => let (x, t) ← expr E e; xs := xs ++ [x]; ts := ts ++ [t]
        return (.call (.id p) xs, gives f ts)
      -- (a method of the class is out of reach in no record, and none is called there)
      let some (n, t) := E.known.methods.lookup p | throw s!"the method {p}"
      return (.call (.id n) (← es.mapM fun e => return (← expr E e).1), t)
  let .mem a m := g | throw "a call"
  let (x, t) ← expr E a
  match t, m, es with
  | .cls "Rt.Array" as, "get", [i] => do
    let i ← match i with | .call (.mem i "intValue") [] => expr E i | .int n "" => pure (.int n, .prim "int") | _ => throw "an index"
    unless i.2 == int || i.2 == .prim "int" do throw "an index"
    return (.idx x i.1, as.headD .any)
  | .cls c as, m, [] => match E.known.records.lookup c with
    | some (ps, fs) => match fs.lookup m with
      | some t => return (.call (.mem x m) [], if ps.length == as.length then t.with (ps.zip as) else t.with [])
      | none => throw s!"{m} of {c}"
    | none => return (.call (.mem x m) [], method t m [])
  | .any, m, [] => throw s!"{m} of what isn't known"
  | t, m, es => do
    return (.call (.mem x m) (← es.mapM fun e => return (← expr E e).1), method t m es)
where method (t : T) (m : String) (es : List X) : T := match t, m with
  | .cls "BigInteger" _, m => if ["add", "subtract", "multiply", "mod"].contains m then .cls "BigInteger" [] else if ["signum", "compareTo", "intValue"].contains m then .prim "int"
    else if m == "longValue" then .prim "long" else if m == "equals" then .prim "boolean" else if m == "toString" then .cls "String" [] else .any
  | .cls "String" _, "equals" => .prim "boolean"
  | .cls "java.util.function.Function" [_, r], "apply" | .cls "java.util.function.BiFunction" [_, _, r], "apply" => if es.isEmpty then .any else r
  | _, _ => .any
end

/-! ## Statements -/

/-- What the statements give a value is no longer what it was. -/
def Env.past (E : Env) (ss : List S) : Env := let xs := declaredIn ss; { E with names := E.names.filter fun (_, _, _, r) => !xs.contains r }
def Env.var (E : Env) (x : String) (t : T) : Env := { E with vars := (x, t) :: E.vars, names := E.names.filter (·.1 != x) }
/-- `y`: `x`, that is a `c`. -/
def Env.name (E : Env) (y : String) (x : X) (c : String) (t : T) : Ex Env := do
  let some r := root x | throw s!"{y}, a name for a value that may be another"
  if (E.vars.lookup y).isSome then throw s!"the variable {y}"
  return { E with names := (y, .cast c x, t, r) :: E.names }
/-- Whether nothing after these is reached. -/
partial def leaves (ss : List S) : Bool := match ss.getLast? with
  | some (.ret _) | some .cont => true | some (.ifS _ a b) => leaves a && leaves b | some (.block b) => leaves b
  | some (.switch _ cs d) => cs.all (fun c => leaves c.2.2) && d.all leaves | _ => false
/-- What is known after branches `bs`: one that leaves changes nothing for what is after it. -/
def Env.pastAll (E : Env) (bs : List (List S)) : Env := E.past (bs.filter (!leaves ·)).flatten
/-- The statements of a method that returns an `r`. -/
partial def stmts (E : Env) (r : T) : List S → Ex (List S)
  | [] => return []
  | .decl x t e :: b => do
    let t ← E.known? t
    match e with
    -- (a list of the host's that is copied is what it was)
    | some (.call g [.id y]) =>
      if path? g == some "Rt.Array.copyOf" then
        if (declaredIn b).any (fun z => z == y || z == x) then throw s!"{x}, a copy"
        return .run (.call (.id "Rt.Array.copyOf") [.id y]) :: (← stmts { E with names := (x, .id y, t, y) :: E.names } r b)
    | _ => pure ()
    let e ← e.mapM fun e => return as_ t (← expr E e)
    return .decl x (nameOfT t) e :: (← stmts (E.var x t |>.past [.set x (.id "")]) r b)
  | .set x e :: b => do
    let some t := E.vars.lookup x | throw s!"the variable {x}"
    return .set x (as_ t (← expr E e)) :: (← stmts (E.past [.set x e]) r b)
  | .ret e :: b => do return .ret (as_ r (← expr E e)) :: (← stmts E r b)
  | .cont :: b => return .cont :: (← stmts E r b)
  | .block a :: b => do return (← stmts E r a) ++ (← stmts (E.past a) r b)
  | .loop a :: b => do return .loop (← stmts (E.past a) r a) :: (← stmts (E.past a) r b)
  | .ifS q [.run (.call (.id "throw") [e])] [] :: b => do
    unless (match e with | .call g _ => path? g == some "Rt.refused" | _ => false) do throw "throw"
    return .ifS (← expr E q).1 [.run (.call (.id "Rt.refused") [])] [] :: (← stmts E r b)
  | .ifS q a a' :: b => do
    let test (e : X) (c y : String) : Ex (X × Env) := do
      let (x, _) ← expr E e
      let n ← E.record c
      return (.isA x [n] none, ← E.name y x n (E.type c))
    let after := E.pastAll [a, a']
    match q with
    | .isA e [c] (some y) => do
      let (q, E') ← test e c y
      return .ifS q (← stmts E' r a) (← stmts E r a') :: (← stmts after r b)
    | .un "!" (.isA e [c] (some y)) => do
      let (q, E') ← test e c y
      return .ifS (.un "!" q) (← stmts E r a) (← stmts E' r a') :: (← stmts (if leaves a then E'.past a' else after) r b)
    | q => do return .ifS (← expr E q).1 (← stmts E r a) (← stmts E r a') :: (← stmts after r b)
  | .switch e cs d :: b => do
    let (x, t) ← expr E e
    let enum := match t with | .cls c _ => E.known.enums.contains c | _ => false
    -- (without a default one that is no case does nothing)
    if enum && d.isNone then throw "a switch without a default"
    let cs' ← cs.mapM fun (ls, y, b) => do
      if enum then
        let ls ← ls.mapM fun l => match l with | .id c => if c.toList.contains '.' || y.isSome then throw s!"case {c}" else return X.sym c | _ => throw "a case"
        return (ls, none, ← stmts E r b)
      let ns ← ls.mapM fun l => match l with | .id c => return (c, ← E.record c) | _ => throw "a case"
      let E' ← match y, ns with | some y, [(c, n)] => E.name y x n (E.type c) | some y, _ => throw s!"the variable {y}" | none, _ => pure E
      return (ns.map (X.cls ·.2), none, ← stmts E' r b)
    let d' ← d.mapM (stmts E r)
    return .switch (.cast "there" x) cs' d' :: (← stmts (E.pastAll (d.getD [] :: cs.map (·.2.2))) r b)
  | _ => throw "a statement"

/-! ## A file -/

/-- What a file is: its functions and classes, and what isn't as gen writes it. -/
structure FileOf where
  fns : List Fun := []
  classes : List Cls := []
  not : List String := []
/-- What Java does with a parameter that is declared a number. -/
def given (x : X) (t : T) : List S := match t with | .prim p => [.run (.call (.id p) [x])] | _ => []
def envOf (f : At) (others : List At) : Env := { f, others, known := knownOf f others }
def record (E : Env) (c : Class) : Ex Cls := do
  let vars := c.fields.map fun (x, t) => (x, typeOf E.f E.others c.of c.params t)
  -- a check asks what the record holds; it calls no method of the file
  let ss ← stmts { E with of := c.of, known := { E.known with methods := [] }, names := vars.map fun (x, t) => (x, .mem (.id "self") x, t, x) } .any c.checks
  let name := pathed E.f.as (plain c.name)
  return { name, kinds := (c.of.map (pathed E.f.as)).toList, params := c.fields.map (·.1), inits := c.fields.map fun (x, _) => (x, .id x)
           checks := vars.flatMap (fun (x, t) => given (.mem (.id "self") x) t) ++ ss }
def method (E : Env) (m : Read.Method) : Ex Fun := do
  let vars ← m.fn.params.mapM fun (x, t) => return (x, ← E.known? t)
  return { name := pathed E.f.as m.fn.name, params := m.fn.params, body := vars.flatMap (fun (x, t) => given (.id x) t) ++ (← stmts { E with vars } (← E.known? m.gives) m.fn.body) }
def read (f : At) (others : List At) : FileOf := Id.run do
  let E := envOf f others
  let mut out : FileOf := {}
  for c in f.has.classes do match record E c with
    | .ok c => out := { out with classes := out.classes ++ [c] }
    | .error e => out := { out with not := out.not ++ [s!"{c.name}: {e}"] }
  for m in f.has.fns do match method E m with
    | .ok g => out := { out with fns := out.fns ++ [g] }
    | .error e => out := { out with not := out.not ++ [s!"{m.fn.name}: {e}"] }
  return out
def types (p : Parts) : List String := Parts.types p
/-- The file's parts, if no two things have one name. -/
def parse (text : String) : Except String Parts := do
  let p ← Read.file reservedTypes text
  if let some n := (twice (p.outer :: (types p).map plain)).head? <|> (twice (p.fns.map (·.fn.name))).head? <|> (twice (p.numbers.map (·.1))).head? then throw s!"the name {n}, twice"
  if let some n := (types p).find? fun n => !(n.splitOn ".").all (·.front.isUpper) then throw s!"the type {n}"
  if let some n := (p.fns.flatMap fun m => m.fn.name :: m.fn.params.map (·.1) ++ declaredIn m.fn.body).find? (·.front.isUpper) then throw s!"the name {n}"
  for c in p.classes do if let some x := (twice (c.fields.map (·.1))).head? <|> (c.fields.map (·.1)).find? (·.front.isUpper) then throw s!"{c.name}: {x}"
  return p
end File
end Leanto.Backend.Java
