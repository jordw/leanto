import LeantoFiles.Python
import Leanto.Backend.Dyn.Rt
import Leanto.Backend.Python.PyModel
import Leanto.Backend.Python.PyRead
/-!
# rt.py, read, and what it does

`rtText` is the runtime that gen writes beside generated code, and `rt` its functions, as `functions` reads them from that text
when this file is built. The theorems (PyRtProof.lean) are about `rt`, so a change to a function in rt.py is a change to what they say.

What those do is Dyn/Rt.lean's to say, with what is Python's own (`pyLib`). Trusted: that Python does this.
-/
namespace Leanto.Backend.Python.Rt
open Lean Check.Read
open Leanto.Backend.Dyn (Val Env)
open Leanto.Backend.Dyn.Rt

/-- The runtime, as gen writes it. -/
def rtText : String := LeantoFiles.Python.rt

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
/-- The functions of a file that can be read, and why the others can't. -/
def functions (text : String) : List Func × List String :=
  (startsOf "def " (plainText text)).foldr (fun t (fs, no) => match Check.Read.run lang func t with
    | .ok f => (f :: fs, no) | .error e => (fs, s!"{(t.splitOn "\n").headD ""}: {e}" :: no)) ([], [])

/-- The classes of a file, by their names in generated code, and why others can't be read. (`@record` is trusted to make them classes whose objects have those fields.) -/
def classesIn (text : String) : List Dyn.Cls × List String :=
  -- (`Checked` gives a class a place that only `bad_map` reads)
  ((((plainText text).replace "](Checked):" "]:").splitOn "@record\n").drop 1).foldr (fun t (cs, no) => match Check.Read.run Read.lang Read.cls ((startsOf "class " t).headD "") with
    | .ok c => ({ c with name := "rt." ++ c.name } :: cs, no) | .error e => (cs, s!"{(t.splitOn "\n").headD ""}: {e}" :: no)) ([], [])

/-! ## As a term -/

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
/-- `x[i] = v`, in a list. -/
def setIn (l i v : Val) : Option Val := match l, i with
  | .data "list" [("", .tup vs)], .int i => if 0 ≤ i ∧ i.toNat < vs.length then some (holding "list" (vs.set i.toNat v)) else none
  | _, _ => none
def pushIn (l v : Val) : Option Val := match l with | .data "list" [("", .tup vs)] => some (holding "list" (vs ++ [v])) | _ => none
/-- Python. -/
@[reducible] def pyLib : Lib where
  global := global
  int k s := if s = "" then some (.int k) else none
  unop := Model.unop
  binop := binop
  index := Model.index
  isA := Model.typeIs
  builtin := builtin
  method := method
  arr := holding "list"
  mapped := holding "map"
  iter := iter
  setIn := setIn
  pushIn := pushIn

/-- rt.py, given what the functions that are passed to it answer. -/
def rtMod (h : Nat → List Val → Option Val) : Mod := ⟨rt, pyLib, h⟩
/-- A call of rt.py's function `f` returns `v`. -/
abbrev Returns (h : Nat → List Val → Option Val) (f : String) (vs : List Val) (v : Val) : Prop := Dyn.Rt.Returns (rtMod h) f vs v

end Leanto.Backend.Python.Rt
