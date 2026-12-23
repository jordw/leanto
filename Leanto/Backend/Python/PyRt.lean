import Leanto.Backend.Check.Quote
import Leanto.Backend.Python.PyModel
import Leanto.Backend.Python.PyRead
/-!
# rt.py, read, and what it does

`rtText` is the runtime that gen writes beside generated code, and `rt` its functions, as `functions` reads them from that text
when this file is built. The theorems (PyRtProof.lean) are about `rt`, so a change to a function in rt.py is a change to what they say.

rt.py is written in more of Python than generated code is: `while` with a test, `for`, `try`, lists that change, `map`. `eval` and
`run` say what that does, on the values of Dyn/Model.lean. Trusted: that Python does this. What has no meaning here (`none`) is
code that rt.py doesn't have, or a call that nothing is proved of.

* A list is changed only by the function that made it, under its one name, so a variable holds what is in it.
* `map` calls its function on each value at once. Python does when it is asked for the next, so not on all of them where `any` has
  found one; what is said here is said of functions that answer on all.
* A name that is no variable, function of rt.py or built-in one has no value.
-/
namespace Leanto.Backend.Python.Rt
open Lean Check.Read
open Leanto.Backend.Dyn (Val Env)

/-- The runtime, as gen writes it. -/
def rtText : String := include_str "rt.py"

inductive St where
  | set (x : String) (e : X)
  /-- `a, b = e` -/
  | unpack (xs : List String) (e : X)
  /-- `x.append(e)` -/
  | push (x : String) (e : X)
  /-- a value that nothing keeps -/
  | run (e : X)
  /-- `x[i] = e` -/
  | setAt (x : String) (i e : X)
  | ret (e : X)
  | raise (e : X)
  | ifS (q : X) (a b : List St)
  | whileS (q : X) (b : List St)
  | forS (x : String) (e : X) (b : List St)
  /-- `try: b` `except c: h` -/
  | tryS (b : List St) (c : String) (h : List St)
  deriving Repr, Inhabited
structure Func where
  name : String
  params : List String
  /-- `*x`, which has the other arguments -/
  rest : Option String
  body : List St
  deriving Repr, Inhabited

/-! ## Reading -/

def lang : Lang := { Read.lang with unused := Read.lang.unused.filter (· != "**") }
def grammar : Grammar := { Read.grammar with
  level w := if w == .sym "**" then some ("**", 11) else Read.grammar.level w
  -- (`a ** b ** c` is grouped from the right: not read)
  once := 11 :: Read.grammar.once
  prefixes w := if w == .sym "*" then some ("*", 5) else Read.grammar.prefixes w
  more self p a := do
    -- `a < x <= b`: both are asked
    if p ≤ 4 then if let .sym o ← peek then if o == "<" || o == "<=" then
      let start ← get
      skip1
      let e ← self 5
      if let .sym o' ← peek then if (o' == "<" || o' == "<=") && e matches .id _ then
        skip1
        let b ← self 5
        if ["==", "!=", "<", "<=", ">", ">="].any ((← peek) == .sym ·) then fail "expected no other comparison"
        return some (.bin "&&" (.bin o a e) (.bin o' e b))
      set start
    Read.grammar.more self p a
  primary self := do if ← isSym "[" then return .arr (← parts (self 0) "]") else Read.grammar.primary self }

mutual
partial def block : R (List St) := do
  let t ← tok
  let rec go (acc : List St) : R (List St) := do
    let u ← tok
    if u.w == .eof || u.col < t.col then return acc.reverse
    if u.col > t.col then fail "expected no more space"
    line
    go ((← stmt u.col) :: acc)
  go []
partial def inner : R (List St) := do
  let outer := (← get).free
  eat ":"
  let t ← tok
  unless t.first && t.w != .eof && t.col > (((← get).toks[outer]?.map (·.col)).getD 0) do fail "expected statements inside"
  block
partial def stmt (col : Nat) : R St := do
  match ← peek with
  | .word "return" => skip1; return .ret (← expr grammar)
  | .word "raise" => skip1; return .raise (← expr grammar)
  | .word "while" => skip1; return .whileS (← expr grammar) (← inner)
  | .word "for" => skip1; let x ← ident grammar; eatWord "in"; return .forS x (← expr grammar) (← inner)
  | .word "if" => skip1; return .ifS (← expr grammar) (← inner) []
  | .word "try" =>
    skip1
    let b ← inner
    let t ← tok
    unless t.first && t.col == col do fail "expected except"
    line; eatWord "except"
    let c ← ident grammar
    return .tryS b c (← inner)
  | .word _ =>
    let x ← ident grammar
    match ← peek with
    | .sym ":" => skip1; discard Read.type; eat "="; return .set x (← expr grammar)
    | .sym "," =>
      let mut xs := [x]
      while ← isSym "," do skip1; xs := xs ++ [← ident grammar]
      eat "="; return .unpack xs (← expr grammar)
    | .sym "." =>
      modify fun s => { s with at_ := s.at_ - 1 }
      match ← expr grammar with
      | .call (.mem (.id y) "append") [e] => return .push y e
      | e => return .run e
    | .sym "[" =>
      match ← parts (expr grammar) "]" with | [i] => eat "="; return .setAt x i (← expr grammar) | _ => fail "expected one index"
    | _ => eat "="; return .set x (← expr grammar)
  | _ => fail "expected a statement"
end
def func : R Func := do
  line
  eatWord "def"
  let name ← ident grammar
  if ← isSym "[" then discard <| parts (ident grammar) "]"
  let ps ← Read.among (do let all ← isSym "*"; if all then skip1
                          let x ← ident grammar; eat ":"; discard Read.type; return (x, all))
  eat "->"; discard Read.type
  modify fun s => { s with free := 0 }
  let b ← inner
  unless (← tok).w == .eof do fail "expected the end"
  let plain := ps.filter (!·.2)
  match ps.drop plain.length with
  | [] => return ⟨name, plain.map (·.1), none, b⟩
  | [(x, true)] => return ⟨name, plain.map (·.1), some x, b⟩
  | _ => fail "expected one * at the end"

/-- A line without the comment at its end. (A `#` after an even number of quotes is in no string: rt.py writes strings with `"`, on one line.) -/
def noComment (l : String) : String := match l.splitOn "  # " with
  | a :: _ :: _ => if (a.splitOn "\"").length % 2 == 1 then a else l
  | _ => l
/-- The text without comments, and without the lines that only say what a function does. -/
def plainText (text : String) : String :=
  let ls := (text.splitOn "\n").map noComment
  "\n".intercalate (ls.filter fun l => !(l.startsWith "    \"\"\"" && l.endsWith "\"\"\"" && (l.splitOn "\"").length == 7))
/-- What starts at the start of a line with `word`, each with what is further in. -/
partial def startsOf (word text : String) : List String :=
  let rec go : List String → List String
    | [] => []
    | l :: ls =>
      let more := ls.takeWhile fun l => l.isEmpty || l.startsWith " " || l.startsWith ")"
      if l.startsWith word then "\n".intercalate (l :: more) :: go (ls.drop more.length) else go ls
  go (text.splitOn "\n")
/-- The functions of a file that can be read, and why the others can't. -/
def functions (text : String) : List Func × List String :=
  (startsOf "def " (plainText text)).foldr (fun t (fs, no) => match Check.Read.run lang func t with
    | .ok f => (f :: fs, no) | .error e => (fs, s!"{(t.splitOn "\n").headD ""}: {e}" :: no)) ([], [])

/-- The classes of a file, by their names in generated code, and why others can't be read. (`@record` is trusted to make them classes whose objects have those fields.) -/
def classesIn (text : String) : List Dyn.Cls × List String :=
  (((plainText text).splitOn "@record\n").drop 1).foldr (fun t (cs, no) => match Check.Read.run Read.lang Read.cls ((startsOf "class " t).headD "") with
    | .ok c => ({ c with name := "rt." ++ c.name } :: cs, no) | .error e => (cs, s!"{(t.splitOn "\n").headD ""}: {e}" :: no)) ([], [])

/-! ## As a term -/

private def list (t : Expr) (es : List Expr) : Expr := es.foldr (mkApp3 (mkConst ``List.cons [0]) t) (mkApp (mkConst ``List.nil [0]) t)
partial def St.quote : St → Expr
  | .set x e => mkApp2 (mkConst ``St.set) (toExpr x) (toExpr e)
  | .unpack xs e => mkApp2 (mkConst ``St.unpack) (toExpr xs) (toExpr e)
  | .push x e => mkApp2 (mkConst ``St.push) (toExpr x) (toExpr e)
  | .run e => mkApp (mkConst ``St.run) (toExpr e)
  | .setAt x i e => mkApp3 (mkConst ``St.setAt) (toExpr x) (toExpr i) (toExpr e)
  | .ret e => mkApp (mkConst ``St.ret) (toExpr e)
  | .raise e => mkApp (mkConst ``St.raise) (toExpr e)
  | .ifS q a b => mkApp3 (mkConst ``St.ifS) (toExpr q) (body a) (body b)
  | .whileS q b => mkApp2 (mkConst ``St.whileS) (toExpr q) (body b)
  | .forS x e b => mkApp3 (mkConst ``St.forS) (toExpr x) (toExpr e) (body b)
  | .tryS b c h => mkApp3 (mkConst ``St.tryS) (body b) (toExpr c) (body h)
where body (b : List St) : Expr := list (mkConst ``St) (b.map St.quote)
instance : ToExpr St := ⟨St.quote, mkConst ``St⟩
deriving instance ToExpr for Func
deriving instance ToExpr for Dyn.Cls

elab "rt_classes" : term => do
  let (cs, no) := classesIn rtText
  unless no.isEmpty do throwError "rt.py has classes that can't be read: {no}"
  return toExpr cs
elab "rt_functions" : term => return toExpr (functions rtText).1
/-- `rt_function "f"`: the function `f` of rt.py, written out. -/
elab "rt_function " n:str : term => do
  let some f := (functions rtText).1.find? (·.name == n.getString) | throwError "rt.py has no function {n.getString} that can be read: {(functions rtText).2}"
  return toExpr f

/-- The functions of rt.py. -/
def rt : List Func := rt_functions

/-! ## What it does -/

/-- How code ends that ends: with a value, or an exception of a class. -/
inductive Out (α : Type) where
  | ok (a : α)
  | raised (c : String)
  deriving Repr, Inhabited
/-- `f` of a value; an exception goes on. -/
def andThen {α β : Type} (a : Option (Out α)) (f : α → Option (Out β)) : Option (Out β) := match a with
  | some (.ok a) => f a | some (.raised c) => some (.raised c) | none => none
def ok {α : Type} (a : Option α) : Option (Out α) := a.map .ok

inductive Ctl where
  | next (ρ : Env)
  | ret (v : Val)
  deriving Repr, Inhabited

/-- A list, a set, or what `map` and `reversed` give: not a tuple, and with values in it. (No class that is declared has a field of this name.) -/
def holding (kind : String) (vs : List Val) : Val := .data kind [("", .tup vs)]
/-- What a `for` goes through. -/
def iter : Val → Option (List Val)
  | .tup vs => some vs
  | .str s => some (s.toList.map fun c => .str (String.singleton c))
  | .data _ [(k, .tup vs)] => if k = "" then some vs else none
  | _ => none
/-- `type(v)`, by its name; of what isn't Python's, nothing that has one. -/
def typeOf : Val → Val
  | .int _ => .str "int" | .bool _ => .str "bool" | .str _ => .str "str" | .tup _ => .str "tuple"
  | .data u _ => if ["int", "bool", "str", "tuple"].contains u then .nil else .str u
  | _ => .nil
def ints? : List Val → Option (List Int) | [] => some [] | .int i :: vs => (ints? vs).map (i :: ·) | _ => none
def global : String → Option Val
  | "True" => some (.bool true) | "False" => some (.bool false) | "None" => some .nil
  | "int" => some (.str "int") | "bool" => some (.str "bool") | "str" => some (.str "str") | "tuple" => some (.str "tuple")
  | _ => none
/-- Python writes numbers of no more digits (Python reference, "Integer string conversion length limitation"). -/
def maxDigits : Nat := 4300
def writable (n : Nat) : Bool := decide (n < 10 ^ maxDigits)
/-- Python's own functions. -/
def builtin (f : String) (vs : List Val) : Option (Out Val) := match f, vs with
  | "type", [v] => some (.ok (typeOf v))
  | "len", [.tup vs] => some (.ok (.int vs.length))
  | "abs", [.int a] => some (.ok (.int (Correctness.Runtime.Python.HostPyAbs a)))
  | "min", [.tup (v :: vs)] => (ints? (v :: vs)).bind fun is => is.min?.map (.ok <| .int ·)
  | "divmod", [.int a, .int b] => if b = 0 then none else some (.ok (.tup [.int (Int.fdiv a b), .int (Int.fmod a b)]))
  | "str", [.int n] => if 0 ≤ n then (if writable n.toNat then some (.ok (.str (Nat.repr n.toNat))) else some (.raised "ValueError")) else none
  | "ord", [.str s] => match s.toList with | [c] => some (.ok (.int c.toNat)) | _ => none
  -- (half of a surrogate pair is one in Python, and none here)
  | "chr", [.int i] => if 0 ≤ i ∧ i.toNat.isValidChar then some (.ok (.str (String.singleton (Char.ofNat i.toNat)))) else none
  | "tuple", [v] => (iter v).map (.ok <| .tup ·)
  | "list", [v] => (iter v).map (.ok <| holding "list" ·)
  | "set", [v] => (iter v).map (.ok <| holding "set" ·)
  | "reversed", [v] => (iter v).map (.ok <| holding "reversed" ·.reverse)
  | "any", [v] => ((iter v).bind Model.bools?).map (.ok <| .bool <| ·.any id)
  | _, _ => none
/-- The methods of its values. -/
def method (v : Val) (m : String) (vs : List Val) : Option (Out Val) := match m, v, vs with
  | "isascii", .str s, [] => some (.ok (.bool (s.toList.all (·.toNat < 128))))
  -- (a string here has no half of a surrogate pair)
  | "encode", .str _, [] => some (.ok (.data "bytes" []))
  | "bit_length", .int n, [] => if 0 < n then some (.ok (.int (n.toNat.log2 + 1 : Nat))) else none
  | "rjust", .str s, [.int k, .str c] => match c.toList with
    | [c] => if 0 ≤ k then some (.ok (.str (String.ofList (List.replicate (k.toNat - s.toList.length) c ++ s.toList)))) else none
    | _ => none
  | "join", .str s, [v] => if s = "" then ((iter v).bind Model.strs?).map (.ok <| .str <| String.join ·) else none
  | _, _, _ => none
def pow : Val → Val → Option Val | .int a, .int b => if 0 ≤ b then some (.int (a ^ b.toNat)) else none | _, _ => none
/-- `<=`: of two sets, whether each of `a` is in `b`, whose elements are names of classes. -/
def atMost : Val → Val → Option Val
  | .data "set" [("", .tup a)], .data "set" [("", .tup b)] => (Model.strs? b).map fun b => .bool (a.all fun v => match v with | .str s => b.contains s | _ => false)
  | a, b => Model.binop "<=" a b
def binop (o : String) (a b : Val) : Option Val := if o = "**" then pow a b else if o = "<=" then atMost a b else Model.binop o a b
def index (a i : Val) : Option Val := Model.index a i
/-- `x[i] = v`, in a list. -/
def setIn (l i v : Val) : Option Val := match l, i with
  | .data "list" [("", .tup vs)], .int i => if 0 ≤ i ∧ i.toNat < vs.length then some (holding "list" (vs.set i.toNat v)) else none
  | _, _ => none
def pushIn (l v : Val) : Option Val := match l with | .data "list" [("", .tup vs)] => some (holding "list" (vs ++ [v])) | _ => none
/-- The variables of a call. -/
def bind (f : Func) (vs : List Val) : Option Env := match f.rest with
  | none => if f.params.length = vs.length then some (f.params.zip vs) else none
  | some r => if f.params.length ≤ vs.length then some (f.params.zip vs ++ [(r, .tup (vs.drop f.params.length))]) else none

/-- What a file has, and what the functions that it is given answer. -/
structure Mod where
  fns : List Func
  host : Nat → List Val → Option Val

mutual
def eval : Nat → Mod → Env → X → Option (Out Val)
  | 0, _, _, _ => none
  | n + 1, M, ρ, e => match e with
    | .id x => match ρ.lookup x with | some v => some (.ok v) | none => ok (global x)
    | .int k s => if s = "" then some (.ok (.int k)) else none
    | .str s => some (.ok (.str s))
    | .un o e => andThen (eval n M ρ e) fun v => ok (Model.unop o v)
    | .bin o a b => andThen (eval n M ρ a) fun v =>
      if o = "&&" then match v with | .bool true => eval n M ρ b | .bool false => some (.ok v) | _ => none
      else if o = "||" then match v with | .bool false => eval n M ρ b | .bool true => some (.ok v) | _ => none
      else andThen (eval n M ρ b) fun u => ok (binop o v u)
    | .cond q a b => andThen (eval n M ρ q) fun v => match v with | .bool true => eval n M ρ a | .bool false => eval n M ρ b | _ => none
    | .idx a i => andThen (eval n M ρ a) fun v => andThen (eval n M ρ i) fun i => ok (index v i)
    | .tup es => andThen (evals n M ρ es) fun vs => some (.ok (.tup vs))
    | .arr es => andThen (evals n M ρ es) fun vs => some (.ok (holding "list" vs))
    | .isNull e => andThen (eval n M ρ e) fun v => some (.ok (.bool (Dyn.isNil v)))
    | .isA e [t] none => andThen (eval n M ρ e) fun v => some (.ok (.bool (Model.typeIs v t)))
    | .call (.id f) es => match f, es with
      | "map", [.id g, e] => andThen (eval n M ρ e) fun v => match iter v with
        | some vs => andThen (maps n M ρ g vs) fun us => some (.ok (holding "map" us))
        | none => none
      | f, es => andThen (evals n M ρ es) fun vs => apply n M ρ f vs
    | .call (.mem e m) es => andThen (eval n M ρ e) fun v => andThen (evals n M ρ es) fun vs => method v m vs
    | _ => none
def evals : Nat → Mod → Env → List X → Option (Out (List Val))
  | 0, _, _, _ => none
  | n + 1, M, ρ, es => match es with
    | [] => some (.ok [])
    | .un "*" e :: es => andThen (eval n M ρ e) fun v => match iter v with
      | some us => andThen (evals n M ρ es) fun vs => some (.ok (us ++ vs)) | none => none
    | e :: es => andThen (eval n M ρ e) fun v => andThen (evals n M ρ es) fun vs => some (.ok (v :: vs))
/-- The function `g` of each. -/
def maps : Nat → Mod → Env → String → List Val → Option (Out (List Val))
  | 0, _, _, _, _ => none
  | n + 1, M, ρ, g, vs => match vs with
    | [] => some (.ok [])
    | v :: vs => andThen (apply n M ρ g [v]) fun u => andThen (maps n M ρ g vs) fun us => some (.ok (u :: us))
/-- A call by a name: of what a variable holds, or a function of the file, or one of Python's. -/
def apply : Nat → Mod → Env → String → List Val → Option (Out Val)
  | 0, _, _, _, _ => none
  | n + 1, M, ρ, f, vs => match ρ.lookup f with
    | some (.fn k) => ok (M.host k vs)
    | some _ => none
    | none => if (M.fns.find? (·.name == f)).isSome then call n M f vs else builtin f vs
def run : Nat → Mod → Env → List St → Option (Out Ctl)
  | 0, _, _, _ => none
  | n + 1, M, ρ, ss => match ss with
    | [] => some (.ok (.next ρ))
    | s :: ss => andThen (step n M ρ s) fun c => match c with | .next ρ => run n M ρ ss | .ret v => some (.ok (.ret v))
def step : Nat → Mod → Env → St → Option (Out Ctl)
  | 0, _, _, _ => none
  | n + 1, M, ρ, s => match s with
    | .set x e => andThen (eval n M ρ e) fun v => some (.ok (.next ((x, v) :: ρ)))
    | .unpack xs e => andThen (eval n M ρ e) fun v => match v with
      | .tup vs => if xs.length = vs.length then some (.ok (.next (xs.zip vs ++ ρ))) else none | _ => none
    | .push x e => andThen (eval n M ρ e) fun v => ((ρ.lookup x).bind (pushIn · v)).map fun l => .ok (.next ((x, l) :: ρ))
    | .run e => andThen (eval n M ρ e) fun _ => some (.ok (.next ρ))
    | .setAt x i e => andThen (eval n M ρ e) fun v => andThen (eval n M ρ i) fun i => ((ρ.lookup x).bind (setIn · i v)).map fun l => .ok (.next ((x, l) :: ρ))
    | .ret e => andThen (eval n M ρ e) fun v => some (.ok (.ret v))
    | .ifS q a b => andThen (eval n M ρ q) fun v => match v with | .bool true => run n M ρ a | .bool false => run n M ρ b | _ => none
    | .whileS q b => loop n M ρ q b
    | .forS x e b => andThen (eval n M ρ e) fun v => match iter v with | some vs => each n M ρ x vs b | none => none
    -- (one statement, so that no variable has a new value when it raises)
    | .tryS [s] c h => match step n M ρ s with | some (.raised d) => if c = d then run n M ρ h else some (.raised d) | r => r
    -- what is raised by rt.py itself is made with functions that aren't read
    | .tryS .. | .raise _ => none
def loop : Nat → Mod → Env → X → List St → Option (Out Ctl)
  | 0, _, _, _, _ => none
  | n + 1, M, ρ, q, b => andThen (eval n M ρ q) fun v => match v with
    | .bool true => andThen (run n M ρ b) fun c => match c with | .next ρ => loop n M ρ q b | .ret v => some (.ok (.ret v))
    | .bool false => some (.ok (.next ρ))
    | _ => none
def each : Nat → Mod → Env → String → List Val → List St → Option (Out Ctl)
  | 0, _, _, _, _, _ => none
  | n + 1, M, ρ, x, vs, b => match vs with
    | [] => some (.ok (.next ρ))
    | v :: vs => andThen (run n M ((x, v) :: ρ) b) fun c => match c with | .next ρ => each n M ρ x vs b | .ret v => some (.ok (.ret v))
def call : Nat → Mod → String → List Val → Option (Out Val)
  | 0, _, _, _ => none
  | n + 1, M, f, vs => match M.fns.find? (·.name == f) with
    | none => none
    | some g => match bind g vs with
      | none => none
      | some ρ => andThen (run n M ρ g.body) fun c => match c with | .ret v => some (.ok v) | .next _ => some (.ok .nil)
end

/-- rt.py, given what the functions that are passed to it answer. -/
def rtMod (h : Nat → List Val → Option Val) : Mod := ⟨rt, h⟩
/-- A call of rt.py's function `f` returns `v`: with all fuel from some on. -/
def Returns (h : Nat → List Val → Option Val) (f : String) (vs : List Val) (v : Val) : Prop := ∃ N, ∀ n, N ≤ n → call n (rtMod h) f vs = some (.ok v)

end Leanto.Backend.Python.Rt
