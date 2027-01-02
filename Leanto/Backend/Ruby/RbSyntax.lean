import Leanto.Backend.Check.Kids
/-!
# A Ruby file as a tree, and how it is written

What `leanto gen` writes is the text of an `RbFile`. The bodies of its methods are the trees of Check/Read.lean. `X.text` and `S.lines` add
only layout and parentheses: an operand that isn't closed by itself is in parentheses, whatever the operators.
-/
namespace Leanto.Backend.Ruby
open Check.Read

/-! ## Words -/

def keywords : List String :=
  ["alias", "and", "begin", "break", "case", "class", "def", "defined", "do", "else", "elsif", "end", "ensure", "false", "for",
   "if", "in", "module", "next", "nil", "not", "or", "redo", "rescue", "retry", "return", "self", "super", "then", "true",
   "undef", "unless", "until", "when", "while", "yield", "it"]
/-- Methods that every object has, and needs. -/
def reserved : List String := keywords ++
  ["allocate", "binding", "clone", "deconstruct_keys", "display", "dup", "extend", "freeze", "hash", "initialize", "inspect",
   "instance_eval", "instance_exec", "itself", "lambda", "loop", "method", "method_missing", "methods", "name", "new", "object_id", "private",
   "proc", "public", "public_send", "raise", "require", "require_relative", "respond_to_missing", "send", "singleton_class", "tap", "to_a",
   "to_h", "to_s", "with"]
/-- (To Ruby every character that isn't of ASCII is a letter.) -/
def inWord (c : Char) : Bool := c.isAlphanum || c == '_' || c.toNat ≥ 0x80
def isWord (x : String) : Bool := !x.isEmpty && x.all inWord && !x.front.isDigit
/-- A variable, a method or a field. -/
def isName (x : String) : Bool := isWord x && !x.front.isUpper && !keywords.contains x
/-- A class or a module. -/
def isConst (x : String) : Bool := isWord x && x.front.isUpper

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
def quote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '#' then "\\#" else if c == '\n' then "\\n" else if c == '\t' then "\\t"
    else if 32 ≤ c.toNat && c.toNat < 127 then c.toString else "\\u{" ++ hex c.toNat ++ "}") ++ "\""

/-! ## Expressions

A call of `.tap` is the method of its first argument. A function that is made where it is given is an `.obj "lambda"` with the one field `v`: it is
written as a block. -/

def X.closed : X → Bool
  | .un .. | .bin .. | .cond .. | .dots _ | .kw .. => false
  | _ => true
mutual
/-- An expression's text, by itself. -/
partial def X.text (e : X) : String :=
  let args (es : List X) : String := ", ".intercalate (es.map X.text)
  -- a function among the arguments is the block
  let given (es : List X) : String :=
    let es' := es.filter (!· matches .obj "lambda" _)
    (if es'.isEmpty && es'.length != es.length then "" else s!"({args es'})") ++ String.join (es.map fun | .obj "lambda" [(v, q)] => s!" \{ |{v}| {X.text q} }" | _ => "")
  match e with
  | .id x | .cls x => x
  | .int n _ => toString n
  | .str s => quote s
  | .sym s => ":" ++ s
  | .un o e =>
    let t := X.inner e
    if o == "-" && t.front.isDigit && !(e matches .int ..) then s!"-({t})" else s!"{o}{t}"
  -- (the bits of a number, as they are)
  | .bin "&" a (.int n _) => s!"{X.inner a} & 0x{hex n}"
  | .bin o a b => s!"{X.inner a} {o} {X.inner b}"
  | .cond q a b => s!"{X.inner q} ? {X.inner a} : {X.inner b}"
  | .mem e f => s!"{X.inner e}.{f}"
  | .idx e i => s!"{X.inner e}[{X.text i}]"
  | .arr es => s!"[{args es}]"
  | .dots e => s!"*{X.inner e}"
  | .kw f e => s!"{f}: {X.text e}"
  | .isNull e => s!"{X.inner e}.nil?"
  | .isA e cs _ => s!"{X.inner e}.is_a?({", ".intercalate cs})"
  | .new c es => s!"{c}.new({args es})"
  | .call (.id ".tap") (e :: es) => s!"{X.inner e}.tap{given es}"
  -- (in the runtime: what a method does with the block that it is given; a start and a length; a hash)
  | .call (.id "&") es => s!"yield({args es})"
  | .slice e i n => s!"{X.inner e}[{X.text i}, {X.text n}]"
  | .obj "" fs => s!"\{ {", ".intercalate (fs.map fun (f, e) => s!"{f}: {X.text e}")} }"
  | .call f es => X.inner f ++ given es
  -- (a form that Ruby hasn't is no text that can be read)
  | _ => "?"
/-- Beside an operator, or before `.f`, `[i]` or `(a)`. -/
partial def X.inner (e : X) : String := if X.closed e then X.text e else s!"({X.text e})"
end

/-! ## Statements -/

/-- The lines `b`, further in. -/
def inner (b : List String) : List String := b.map fun l => if l.isEmpty then l else "  " ++ l
mutual
partial def S.lines : S → List String
  | .set x e => [s!"{x} = {X.text e}"]
  | .ret e => [s!"return {X.text e}"]
  | .run e => [X.text e]
  | .cont => ["next"]
  | .loop b => "while true" :: inner (b.flatMap S.lines) ++ ["end"]
  | .ifS q a b => s!"if {X.text q}" :: inner (a.flatMap S.lines) ++ S.orElse b
  | .switch e cs d => s!"case {X.text e}" :: (cs.flatMap fun (ls, _, b) => s!"when {", ".intercalate (ls.map X.text)}" :: inner (b.flatMap S.lines)) ++
      -- (a `case` has no `elsif`: a default that is an `if` stands in the `else`)
      (match d.getD [] with | [] => ["end"] | b => "else" :: inner (b.flatMap S.lines) ++ ["end"])
  | _ => ["?"]
/-- What an `if` has after it, and its end. -/
partial def S.orElse : List S → List String
  | [] => ["end"]
  | [.ifS q a b] => s!"elsif {X.text q}" :: inner (a.flatMap S.lines) ++ S.orElse b
  | b => "else" :: inner (b.flatMap S.lines) ++ ["end"]
end

/-! ## Files -/

/-- A class with a reader for each field. -/
structure RbClass where
  doc : List String := []
  name : String
  /-- the module that it is in, and that it includes: of a type with several constructors -/
  of : Option String := none
  fields : List String := []
  /-- what each is set to -/
  inits : List X := []
  /-- it has the method `with` -/
  copies : Bool := false
  deriving Inhabited
inductive RbItem where
  /-- a module with the symbols that are the values of the type -/
  | enum (doc : List String) (name : String) (vals : List String)
  | cls (c : RbClass)
  /-- a module whose classes are a type's constructors -/
  | union (doc : List String) (name : String) (cs : List RbClass)
  deriving Inhabited
structure RbFile where
  /-- `A`, `B`: it defines `::A::B` -/
  modules : List String
  /-- how it names rt.rb, and the files that it uses with the module of each -/
  rt : String := "rt"
  requires : List (String × String) := []
  items : List RbItem := []
  /-- the methods, each with what it does, and those that only this file calls -/
  fns : List (List String × Fun) := []
  hidden : List Fun := []
  deriving Inhabited

def comment (ls : List String) : List String := ls.map fun l => if l.isEmpty then "#" else s!"# {l}"
def sep (ls : List (List String)) : List String := [""].intercalate (ls.filter (!·.isEmpty))
def RbClass.lines (c : RbClass) : List String :=
  comment c.doc ++ [s!"class {c.name} < Rt::Record"] ++ inner (sep ([c.of.toList.map (s!"include {·}")] ++ if c.fields.isEmpty then [] else
    [[s!"attr_reader {", ".intercalate (c.fields.map (":" ++ ·))}"],
      s!"def initialize({", ".intercalate c.fields})" :: inner ((c.fields.zip c.inits).map fun (f, e) => s!"@{f} = {X.text e}") ++ ["end"],
      if c.copies then "# A copy with other values for some fields." :: s!"def with({", ".intercalate (c.fields.map fun f => s!"{f}: @{f}")})" ::
        inner [s!"{c.name}.new({", ".intercalate c.fields})"] ++ ["end"] else []])) ++ ["end"]
def RbItem.lines : RbItem → List String
  | .enum d n vs => comment (d ++ [s!"One of {", ".intercalate (vs.map (":" ++ ·))}."]) ++ [s!"module {n}"] ++ inner [s!"VALUES = [{", ".intercalate (vs.map (":" ++ ·))}].freeze"] ++ ["end"]
  | .cls c => c.lines
  | .union d n cs => comment (d ++ [s!"{n} is one of {", ".intercalate (cs.map (·.name))}."]) ++ [s!"module {n}"] ++ inner (sep (cs.map RbClass.lines)) ++ ["end"]
def methodLines (doc : List String) (f : Fun) : List String :=
  comment doc ++ [s!"def {f.name}({", ".intercalate f.args})"] ++ inner (f.body.flatMap S.lines) ++ ["end"]
def RbFile.text (f : RbFile) : String :=
  let fns := f.fns.map fun (d, g) => methodLines d g
  let hidden := if f.hidden.isEmpty then [] else ["private"] :: f.hidden.map (methodLines [])
  let body := sep ([["Rt = Leanto::Rt"]] ++ f.items.map RbItem.lines ++ if fns.isEmpty && hidden.isEmpty then [] else ["class << self" :: inner (sep (fns ++ hidden)) ++ ["end"]])
  "\n".intercalate (["# frozen_string_literal: true", "", "# Generated by leanto. Do not edit.", ""] ++ (f.rt :: f.requires.map (·.2)).map (s!"require_relative {quote ·}") ++ [""] ++
    f.modules.foldr (fun m b => s!"module {m}" :: inner b ++ ["end"]) body ++ [""])

/-! ## What the file means -/

/-- A class: its name in the file's module, the module that it is of, its fields, what each is set to, and whether it has `with`. -/
structure Class where
  name : String
  of : Option String := none
  fields : List String := []
  inits : List X := []
  copies : Bool := false
  deriving BEq
/-- What it has when it is loaded: what its text says besides is comments. -/
structure Parts where
  /-- `::A::B` -/
  module_ : String
  requires : List String
  classes : List Class := []
  /-- the modules whose classes are the constructors of a type -/
  unions : List String := []
  enums : List (String × List String) := []
  fns : List Fun := []
  /-- the methods that only this file can call -/
  hidden : List String := []
def Parts.types (p : Parts) : List String := p.classes.map (·.name) ++ p.unions ++ p.enums.map (·.1)
def RbClass.part (c : RbClass) : Class :=
  { name := (match c.of with | some m => m ++ "::" | none => "") ++ c.name, of := c.of, fields := c.fields, inits := c.inits, copies := c.copies }
def RbFile.parts (f : RbFile) : Parts where
  module_ := String.join (f.modules.map ("::" ++ ·))
  requires := f.rt :: f.requires.map (·.2)
  classes := f.items.flatMap fun | .cls c => [c.part] | .union _ _ cs => cs.map (·.part) | .enum .. => []
  unions := f.items.filterMap fun | .union _ n _ => some n | _ => none
  enums := f.items.filterMap fun | .enum _ n vs => some (n, vs) | _ => none
  fns := f.fns.map (·.2) ++ f.hidden
  hidden := f.hidden.map (·.name)

/-- Whether something in it is in the module `m`, `::A::B`. -/
def RbFile.names? (f : RbFile) (m : String) : Bool :=
  let at_ (x : String) : Bool := x.startsWith (m ++ "::")
  let x : X → List Unit := fun | .id x | .cls x | .new x _ => if at_ x then [()] else [] | .isA _ cs _ => if cs.any at_ then [()] else [] | _ => []
  let p := f.parts
  p.classes.any (fun c => !(c.inits.flatMap (X.all x)).isEmpty) || p.fns.any fun g => !(g.body.flatMap (S.all (fun _ => []) x)).isEmpty

/-! ## What can be written

The printer writes names and operators as they are in the tree: here is which of them it can write, so that what Ruby reads is the tree. -/

/-- `A::B`, `::A::B` -/
def isClass (x : String) : Bool := (((if x.startsWith "::" then (x.drop 2).toString else x)).splitOn "::").all isConst
/-- A method of this file, of rt.rb (`Rt.f`), or of another file (`::A::f`). -/
def isMethod (x : String) : Bool :=
  isName x || (x.startsWith "Rt." && isName (x.drop 3).toString) ||
    (x.startsWith "::" && match ((x.drop 2).toString.splitOn "::").reverse with | f :: m => !m.isEmpty && m.all isConst && isName f | [] => false)
/-- Its arguments: those with a name are last. -/
def argsOk (es : List X) : Bool := (es.dropWhile fun | .kw .. => false | _ => true).all fun | .kw .. => true | _ => false
partial def oddX (e : X) : List String :=
  let need (ok : Bool) (x : String) : List String := if ok then [] else [x]
  -- (what only an argument can be)
  let arg : X → List String | .kw f e => need (isName f) f ++ oddX e | .dots e => oddX e | e => oddX e
  let block : X → List String | .obj "lambda" [(v, q)] => need (isName v) v ++ oddX q | _ => ["a block"]
  match e with
  | .id x => need (["true", "false", "nil"].contains x || isName x) x
  | .int .. | .str _ => []
  | .sym s => need (isWord s) s
  | .cls c => need (isClass c) c
  | .un o e => need (["!", "-"].contains o) o ++ oddX e
  | .bin o a b => need (["||", "&&", "==", "!=", "<", "<=", ">", ">=", "^", "&", ">>", "+", "-", "*", "/", "%"].contains o) o ++ oddX a ++ oddX b
  | .cond q a b => oddX q ++ oddX a ++ oddX b
  | .mem e f => need (isName f && !["new", "tap"].contains f) f ++ oddX e
  | .idx e i => oddX e ++ oddX i
  | .arr es => es.flatMap fun | .dots e => oddX e | e => oddX e
  | .isNull e => oddX e
  | .isA e [c] _ => need (isClass c) c ++ oddX e
  | .new c es => need (isClass c) c ++ es.flatMap oddX
  | .call (.id ".tap") [e, f] => oddX e ++ block f
  | .call f es =>
    (match f with | .id x => need (isMethod x) x | .mem .. => oddX f | _ => ["a call of what has no name"]) ++
      match es with | e :: f@(.obj ..) :: es => oddX e ++ block f ++ es.flatMap oddX | es => need (argsOk es) "the order of the arguments" ++ es.flatMap arg
  | _ => ["a form that Ruby hasn't"]
partial def oddS (s : S) : List String :=
  let all (b : List S) : List String := b.flatMap oddS
  match s with
  | .set x e => (if isName x then [] else [x]) ++ oddX e
  | .ret e | .run e => oddX e
  | .cont => []
  | .loop b => all b
  | .ifS q a b => oddX q ++ all a ++ all b
  -- (of another value Ruby asks whether the two are equal, and the model doesn't)
  | .switch e cs d => oddX e ++ (if cs.isEmpty then ["no case"] else []) ++ all (d.getD []) ++
      cs.flatMap fun (ls, y, b) => (if ls.isEmpty || y.isSome then ["a case"] else []) ++ (ls.flatMap fun l => if l matches .cls _ | .sym _ | .str _ then oddX l else ["a case"]) ++ all b
  | _ => ["a form that Ruby hasn't"]
/-- Whether `next` is in no loop. -/
partial def stray : S → Bool
  | .cont => true | .ifS _ a b => a.any stray || b.any stray
  | .switch _ cs d => cs.any (fun (_, _, b) => b.any stray) || (d.getD []).any stray
  | _ => false
/-- Those that are there again. -/
def again (l : List String) : List String := (l.zipIdx.filter fun (x, i) => (l.take i).contains x).map fun (x, _) => s!"{x}, again"
/-- Those that aren't `ok`. -/
def need (ok : String → Bool) (xs : List String) : List String := xs.filter fun x => !ok x
def oddDoc (ls : List String) : List String := if ls.any (·.any fun c => c.toNat < 32 || c.toNat == 127) then ["a comment's line"] else []
def RbClass.odd (c : RbClass) : List String :=
  oddDoc c.doc ++ need isConst [c.name] ++ need (fun x => isName x && !reserved.contains x) c.fields ++ again c.fields ++
    (if c.fields.length == c.inits.length then [] else [s!"the fields of {c.name}"]) ++ c.inits.flatMap oddX
def oddFn (g : Fun) : List String := need isName (g.name :: g.args) ++ again g.args ++ g.body.flatMap oddS ++ if g.body.any stray then ["next in no loop"] else []
def RbItem.odd : RbItem → List String
  | .enum d n vs => oddDoc d ++ need isConst [n] ++ need isWord vs
  | .cls c => c.odd ++ if c.of.isSome then [c.name] else []
  | .union d n cs => oddDoc d ++ need isConst [n] ++ cs.flatMap fun c => c.odd ++ if c.of == some n then [] else [c.name]
/-- What keeps the file from being written, or from being loaded as what it says. -/
def RbFile.odd (f : RbFile) : List String :=
  let p := f.parts
  (if f.modules.isEmpty then ["no module"] else []) ++ need isConst f.modules ++
    need (fun r => !r.isEmpty && r.toList.all fun c => c.isAlphanum || c == '_' || c == '.' || c == '/') p.requires ++ again p.requires ++ again p.types ++ again (p.fns.map (·.name)) ++
    -- (each of these would be another `Rt`, or another `Leanto`, to what is in it)
    (p.types.filter fun n => (n.splitOn "::").getLast? == some "Rt") ++ ((f.modules.drop 1).filter (· == "Leanto")) ++ f.modules.filter (· == "Rt") ++
    f.items.flatMap RbItem.odd ++ (f.fns.flatMap fun (d, g) => oddDoc d ++ oddFn g) ++ f.hidden.flatMap oddFn

end Leanto.Backend.Ruby
