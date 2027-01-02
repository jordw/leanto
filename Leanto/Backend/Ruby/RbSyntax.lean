import Leanto.Backend.Check.Kids
/-!
# A Ruby file as a tree, and how it is written

What `leanto gen` writes is the text of an `RbFile`. The bodies of its methods are the trees of Check/Code.lean. `X.text` and `S.lines` add
only layout and parentheses: an operand that isn't closed by itself is in parentheses, whatever the operators.
-/
namespace Leanto.Backend.Ruby
open Check.Code

/-! ## Words -/

def keywords : List String :=
  ["alias", "and", "begin", "break", "case", "class", "def", "defined", "do", "else", "elsif", "end", "ensure", "false", "for",
   "if", "in", "module", "next", "nil", "not", "or", "redo", "rescue", "retry", "return", "self", "super", "then", "true",
   "undef", "unless", "until", "when", "while", "yield", "it", "__ENCODING__", "__FILE__", "__LINE__",
   -- (in a block, these are its parameters)
   "_1", "_2", "_3", "_4", "_5", "_6", "_7", "_8", "_9"]
/-- Methods that every object has, and needs. -/
def reserved : List String := keywords ++
  ["allocate", "binding", "clone", "deconstruct_keys", "display", "dup", "extend", "freeze", "hash", "initialize", "inspect",
   "instance_eval", "instance_exec", "itself", "lambda", "loop", "method", "method_missing", "methods", "name", "new", "object_id", "private",
   "proc", "public", "public_send", "raise", "require", "require_relative", "respond_to_missing", "send", "singleton_class", "tap", "to_a",
   "to_h", "to_s", "with"]
/-- (To Ruby every character that isn't of ASCII is a letter.) -/
def inWord (c : Char) : Bool := c.isAlphanum || c == '_' || c.toNat ≥ 0x80
def isWord (x : String) : Bool := !x.isEmpty && x.all inWord && !x.front.isDigit
/-- The capitals and title case letters beyond ASCII, as Ruby has them: first, last and the step between. -/
def capitals : List (Nat × Nat × Nat) := [
  (0xc0, 0xd6, 1), (0xd8, 0xde, 1), (0x100, 0x136, 2), (0x139, 0x147, 2), (0x14a, 0x178, 2),
  (0x179, 0x17d, 2), (0x181, 0x182, 1), (0x184, 0x186, 2), (0x187, 0x189, 2), (0x18a, 0x18b, 1),
  (0x18e, 0x191, 1), (0x193, 0x194, 1), (0x196, 0x198, 1), (0x19c, 0x19d, 1), (0x19f, 0x1a0, 1),
  (0x1a2, 0x1a6, 2), (0x1a7, 0x1a9, 2), (0x1ac, 0x1ae, 2), (0x1af, 0x1b1, 2), (0x1b2, 0x1b3, 1),
  (0x1b5, 0x1b7, 2), (0x1b8, 0x1b8, 1), (0x1bc, 0x1bc, 1), (0x1c4, 0x1c5, 1), (0x1c7, 0x1c8, 1),
  (0x1ca, 0x1cb, 1), (0x1cd, 0x1db, 2), (0x1de, 0x1ee, 2), (0x1f1, 0x1f2, 1), (0x1f4, 0x1f6, 2),
  (0x1f7, 0x1f8, 1), (0x1fa, 0x232, 2), (0x23a, 0x23b, 1), (0x23d, 0x23e, 1), (0x241, 0x243, 2),
  (0x244, 0x246, 1), (0x248, 0x24e, 2), (0x370, 0x372, 2), (0x376, 0x376, 1), (0x37f, 0x37f, 1),
  (0x386, 0x388, 2), (0x389, 0x38a, 1), (0x38c, 0x38e, 2), (0x38f, 0x391, 2), (0x392, 0x3a1, 1),
  (0x3a3, 0x3ab, 1), (0x3cf, 0x3cf, 1), (0x3d2, 0x3d4, 1), (0x3d8, 0x3ee, 2), (0x3f4, 0x3f4, 1),
  (0x3f7, 0x3f9, 2), (0x3fa, 0x3fa, 1), (0x3fd, 0x42f, 1), (0x460, 0x480, 2), (0x48a, 0x4c0, 2),
  (0x4c1, 0x4cd, 2), (0x4d0, 0x52e, 2), (0x531, 0x556, 1), (0x10a0, 0x10c5, 1), (0x10c7, 0x10c7, 1),
  (0x10cd, 0x10cd, 1), (0x13a0, 0x13f5, 1), (0x1c90, 0x1cba, 1), (0x1cbd, 0x1cbf, 1), (0x1e00, 0x1e94, 2),
  (0x1e9e, 0x1efe, 2), (0x1f08, 0x1f0f, 1), (0x1f18, 0x1f1d, 1), (0x1f28, 0x1f2f, 1), (0x1f38, 0x1f3f, 1),
  (0x1f48, 0x1f4d, 1), (0x1f59, 0x1f5f, 2), (0x1f68, 0x1f6f, 1), (0x1f88, 0x1f8f, 1), (0x1f98, 0x1f9f, 1),
  (0x1fa8, 0x1faf, 1), (0x1fb8, 0x1fbc, 1), (0x1fc8, 0x1fcc, 1), (0x1fd8, 0x1fdb, 1), (0x1fe8, 0x1fec, 1),
  (0x1ff8, 0x1ffc, 1), (0x2102, 0x2102, 1), (0x2107, 0x2107, 1), (0x210b, 0x210d, 1), (0x2110, 0x2112, 1),
  (0x2115, 0x2115, 1), (0x2119, 0x211d, 1), (0x2124, 0x212a, 2), (0x212b, 0x212d, 1), (0x2130, 0x2133, 1),
  (0x213e, 0x213f, 1), (0x2145, 0x2145, 1), (0x2160, 0x216f, 1), (0x2183, 0x2183, 1), (0x24b6, 0x24cf, 1),
  (0x2c00, 0x2c2f, 1), (0x2c60, 0x2c62, 2), (0x2c63, 0x2c64, 1), (0x2c67, 0x2c6d, 2), (0x2c6e, 0x2c70, 1),
  (0x2c72, 0x2c72, 1), (0x2c75, 0x2c75, 1), (0x2c7e, 0x2c80, 1), (0x2c82, 0x2ce2, 2), (0x2ceb, 0x2ced, 2),
  (0x2cf2, 0x2cf2, 1), (0xa640, 0xa66c, 2), (0xa680, 0xa69a, 2), (0xa722, 0xa72e, 2), (0xa732, 0xa76e, 2),
  (0xa779, 0xa77d, 2), (0xa77e, 0xa786, 2), (0xa78b, 0xa78d, 2), (0xa790, 0xa792, 2), (0xa796, 0xa7aa, 2),
  (0xa7ab, 0xa7ae, 1), (0xa7b0, 0xa7b4, 1), (0xa7b6, 0xa7c4, 2), (0xa7c5, 0xa7c7, 1), (0xa7c9, 0xa7c9, 1),
  (0xa7d0, 0xa7d0, 1), (0xa7d6, 0xa7d8, 2), (0xa7f5, 0xa7f5, 1), (0xff21, 0xff3a, 1), (0x10400, 0x10427, 1),
  (0x104b0, 0x104d3, 1), (0x10570, 0x1057a, 1), (0x1057c, 0x1058a, 1), (0x1058c, 0x10592, 1), (0x10594, 0x10595, 1),
  (0x10c80, 0x10cb2, 1), (0x118a0, 0x118bf, 1), (0x16e40, 0x16e5f, 1), (0x1d400, 0x1d419, 1), (0x1d434, 0x1d44d, 1),
  (0x1d468, 0x1d481, 1), (0x1d49c, 0x1d49e, 2), (0x1d49f, 0x1d49f, 1), (0x1d4a2, 0x1d4a2, 1), (0x1d4a5, 0x1d4a6, 1),
  (0x1d4a9, 0x1d4ac, 1), (0x1d4ae, 0x1d4b5, 1), (0x1d4d0, 0x1d4e9, 1), (0x1d504, 0x1d505, 1), (0x1d507, 0x1d50a, 1),
  (0x1d50d, 0x1d514, 1), (0x1d516, 0x1d51c, 1), (0x1d538, 0x1d539, 1), (0x1d53b, 0x1d53e, 1), (0x1d540, 0x1d544, 1),
  (0x1d546, 0x1d546, 1), (0x1d54a, 0x1d550, 1), (0x1d56c, 0x1d585, 1), (0x1d5a0, 0x1d5b9, 1), (0x1d5d4, 0x1d5ed, 1),
  (0x1d608, 0x1d621, 1), (0x1d63c, 0x1d655, 1), (0x1d670, 0x1d689, 1), (0x1d6a8, 0x1d6c0, 1), (0x1d6e2, 0x1d6fa, 1),
  (0x1d71c, 0x1d734, 1), (0x1d756, 0x1d76e, 1), (0x1d790, 0x1d7a8, 1), (0x1d7ca, 0x1d7ca, 1), (0x1e900, 0x1e921, 1),
  (0x1f130, 0x1f149, 1), (0x1f150, 0x1f169, 1), (0x1f170, 0x1f189, 1)]
def isCapital (c : Char) : Bool := capitals.any fun (a, b, step) => a ≤ c.toNat && c.toNat ≤ b && (c.toNat - a) % step == 0
/-- A method or a field: `a.f`, `f()`. -/
def isMethodName (x : String) : Bool := isWord x && !x.front.isUpper && !keywords.contains x
/-- A variable: a name that starts with a capital is a constant's. -/
def isName (x : String) : Bool := isMethodName x && !isCapital x.front
/-- A class or a module. (In ASCII: rbs has no others.) -/
def isConst (x : String) : Bool := isWord x && x.toList.all (·.toNat < 0x80) && x.front.isUpper && !["BEGIN", "END"].contains x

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
  -- (`-5.abs` is `(-5).abs`: a number that starts what is negated is in parentheses, unless it is all of it)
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
  isMethodName x || (x.startsWith "Rt." && isMethodName (x.drop 3).toString) ||
    (x.startsWith "::" && match ((x.drop 2).toString.splitOn "::").reverse with | f :: m => !m.isEmpty && m.all isConst && isMethodName f | [] => false)
/-- Its arguments: those with a name are last. -/
def argsOk (es : List X) : Bool :=
  let named := es.filterMap fun | .kw f _ => some f | _ => none
  (es.dropWhile fun | .kw .. => false | _ => true).all (fun | .kw .. => true | _ => false) && named.eraseDups.length == named.length
partial def oddX (e : X) : List String :=
  let need (ok : Bool) (x : String) : List String := if ok then [] else [x]
  -- (what only an argument can be)
  let arg : X → List String | .kw f e => need (isName f) f ++ oddX e | .dots e => oddX e | e => oddX e
  let block : X → List String | .obj "lambda" [(v, q)] => need (isName v) v ++ oddX q | _ => ["a block"]
  match e with
  | .id x => need (["true", "false", "nil"].contains x || isName x) x
  | .int _ s => need s.isEmpty "a number with a suffix"
  | .str _ => []
  | .sym s => need (isWord s) s
  | .cls c => need (isClass c) c
  | .un o e => need (["!", "-"].contains o) o ++ oddX e
  | .bin o a b => need (["||", "&&", "==", "!=", "<", "<=", ">", ">=", "^", "&", ">>", "+", "-", "*", "/", "%"].contains o) o ++ oddX a ++ oddX b
  | .cond q a b => oddX q ++ oddX a ++ oddX b
  | .mem e f => need (isMethodName f && !["new", "tap"].contains f) f ++ oddX e
  | .idx e i => oddX e ++ oddX i
  | .arr es => es.flatMap fun | .dots e => oddX e | e => oddX e
  | .isNull e => oddX e
  | .isA e [c] none => need (isClass c) c ++ oddX e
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
/-- Whether Ruby knows which way a condition goes while it compiles. -/
def constantly : X → Bool
  | .int .. | .str _ | .sym _ | .un "-" (.int ..) => true
  | .id x => ["true", "false", "nil"].contains x
  | .bin o a _ => (o == "||" || o == "&&") && constantly a
  | _ => false
/-- Whether a loop has an `if` or `? :` whose condition is constant. Ruby 3.4's compiler may never be done with one: of
`while true` with `if 1` and `end` in it, after an `if`. -/
partial def spins (loop : Bool) (s : S) : Bool :=
  let ternary : X → Bool := X.has fun | .cond q _ _ => constantly q | _ => false
  (loop && ((s matches .ifS ..) && s.kids.1.any constantly || s.kids.1.any ternary)) || s.kids.2.any (spins (loop || s matches .loop _))
/-- Those that are there again. -/
def again (l : List String) : List String := (l.zipIdx.filter fun (x, i) => (l.take i).contains x).map fun (x, _) => s!"{x}, again"
/-- Those that aren't `ok`. -/
def need (ok : String → Bool) (xs : List String) : List String := xs.filter fun x => !ok x
def oddDoc (ls : List String) : List String := if ls.any (·.any fun c => c.toNat < 32 || c.toNat == 127) then ["a comment's line"] else []
def RbClass.odd (c : RbClass) : List String :=
  oddDoc c.doc ++ need isConst [c.name] ++ need (fun x => isName x && !reserved.contains x) c.fields ++ again c.fields ++
    (if c.fields.length == c.inits.length then [] else [s!"the fields of {c.name}"]) ++ (if c.copies && c.fields.isEmpty then ["copies of no fields"] else []) ++
    c.inits.flatMap oddX
def oddFn (g : Fun) : List String := need isMethodName [g.name] ++ need isName g.args ++ again g.args ++ g.body.flatMap oddS ++ (if g.body.any stray then ["next in no loop"] else []) ++
    if g.body.any (spins false) then ["a constant condition in a loop, which Ruby's compiler may never be done with"] else []
def RbItem.odd : RbItem → List String
  | .enum d n vs => oddDoc d ++ need isConst [n] ++ need isWord vs
  | .cls c => c.odd ++ if c.of.isSome then [c.name] else []
  | .union d n cs => oddDoc d ++ need isConst [n] ++ cs.flatMap fun c => c.odd ++ if c.of == some n then [] else [c.name]
/-- How deep a tree is, in halves: Ruby's compiler follows it, on the stack that the loading thread has. Blocks in blocks, which take the most
of it, overflow from some 650 halves of 325 blocks. A link of a chain of `elsif` counts one half: it takes little, and from some 1500 they
overflow too. -/
partial def X.depth (e : X) : Nat := 2 + e.kids.foldl (fun n e => max n (X.depth e)) 0
partial def S.depth (s : S) : Nat :=
  let deepest (l : List S) := l.foldl (fun n s => max n (S.depth s)) 0
  match s with
  | .ifS q a [e@(.ifS ..)] => max (2 + max (X.depth q) (deepest a)) (1 + S.depth e)
  | _ => 2 + max (s.kids.1.foldl (fun n e => max n (X.depth e)) 0) (deepest s.kids.2)
def RbFile.depth (f : RbFile) : Nat :=
  let p := f.parts
  2 * f.modules.length + (p.classes.flatMap (·.inits.map X.depth) ++ p.fns.flatMap (·.body.map S.depth)).foldl max 0
/-- What keeps the file from being written, or from being loaded as what it says. -/
def RbFile.odd (f : RbFile) : List String :=
  let p := f.parts
  (if f.modules.isEmpty then ["no module"] else []) ++ (if f.depth > 600 then ["a tree too deep"] else []) ++ need isConst f.modules ++
    need (fun r => !r.isEmpty && r.toList.all fun c => c.isAlphanum || c == '_' || c == '.' || c == '/') p.requires ++ again p.requires ++ again p.types ++ again (p.fns.map (·.name)) ++
    -- (each of these would be another `Rt`, or another `Leanto`, to what is in it)
    (p.types.filter fun n => (n.splitOn "::").getLast? == some "Rt") ++ ((f.modules.drop 1).filter (· == "Leanto")) ++ f.modules.filter (· == "Rt") ++
    f.items.flatMap RbItem.odd ++ (f.fns.flatMap fun (d, g) => oddDoc d ++ oddFn g) ++ f.hidden.flatMap oddFn

end Leanto.Backend.Ruby
