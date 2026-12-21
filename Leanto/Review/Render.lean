import Leanto.Review.IR

/-!
# `leanto review`: the IR as English

Deterministic and offline. Interpretation is already done (`Extract`); this
file only chooses words and layout, with one rule above the others: the
grouping of the English must be unambiguous. So

* an operand that is itself a compound statement is always parenthesised
  (`it is not the case that (both A and B)` versus
  `both (it is not the case that A) and (it is not the case that B)`);
* a quantifier says what a witness may depend on;
* a statement too long for a line is laid out in indented, numbered clauses.

Marks: `«…»` is terminology a `@[leanto_vocab]` annotation supplied;
`⟦Lean: …⟧` is Lean kept as Lean because it was not read. Everything else
is the renderer's own wording of what the elaborated proposition says.

Trust boundary: the IR is derived mechanically from the elaborated Lean
proposition and the English is a deterministic function of the IR. The
English is not formally verified against the Lean: only the Lean statement
is what was proved.
-/

namespace Leanto.Review.Render

/-- Words that would read as logic if a name used them bare. -/
def logicWords : List String :=
  ["if", "then", "and", "or", "not", "every", "all", "exists", "there", "both", "either", "iff",
   "such", "that", "holds", "equals", "least", "most", "true", "false", "call", "this", "is", "of"]

/-- A name (variable or function) as shown: set in backquotes when it is
also a word the renderer uses for logic, so it cannot be misread. -/
def nameText (s : String) : String :=
  if logicWords.contains s.toLower then s!"`{s}`" else s

def vocabMark (s : String) : String := s!"«{s}»"

def leanMark (s : String) : String := s!"⟦Lean: {s}⟧"

def article (s : String) : String :=
  match s.toList.head? with
  | some c => if "aeiouAEIOU".contains c then "an " ++ s else "a " ++ s
  | none => s

def tyText : Ty → String
  | .nat => "non-negative integer"
  | .int => "integer"
  | .bool => "boolean"
  | .string => "string"
  | .char => "character"
  | .prop => "proposition"
  | .sort => "type"
  | .list t => "list of " ++ tyText t
  | .option t => "optional " ++ tyText t
  | .prod a b => "pair of " ++ tyText a ++ " and " ++ tyText b
  | .fin n => "number below " ++ n
  | .named s => s
  | .lean s => s!"⟦Lean type: {s}⟧"

/-- A term as text, and whether it needs no parentheses as an operand. -/
partial def termDoc : Term → String × Bool
  | .var n => (nameText n, true)
  | .natLit n => (toString n, true)
  | .strLit s => (s.quote, true)
  | .boolLit b => (toString b, true)
  | .charLit c => (c.quote, true)
  | .pair a b => (s!"({(termDoc a).1}, {(termDoc b).1})", true)
  | .lean s => (leanMark s, true)
  | .listLit xs =>
    if xs.isEmpty then ("the empty list", true)
    else ("[" ++ ", ".intercalate (xs.toList.map (fun x => (termDoc x).1)) ++ "]", true)
  | .field t n => (wrapT t ++ "." ++ n, true)
  | .neg t => ("-" ++ wrapT t, false)
  | .natToInt t => (wrapT t ++ " (taken as an integer)", true)
  | .intToNat t => (s!"({(termDoc t).1}, or 0 if that is negative)", true)
  | .arith op a b =>
    let x := wrapT a; let y := wrapT b
    match op with
    | .add => (s!"{x} + {y}", false)
    | .mul => (s!"{x} × {y}", false)
    | .intSub => (s!"{x} - {y}", false)
    | .pow => (s!"{x} ^ {y}", false)
    | .append => (s!"({x} followed by {y})", true)
    | .cons => (s!"({x} added to the front of {y})", true)
    | .natSub => (s!"({x} minus {y}, or 0 if {y} is greater than {x})", true)
    | .natDiv => (s!"({x} divided by {y}, rounded down; 0 if {y} is 0)", true)
    | .natMod => (s!"(the remainder of {x} divided by {y}; {x} if {y} is 0)", true)
  | .app f args =>
    let argText := args.toList.map fun a => (termDoc a)
    match f.vocab with
    | some v =>
      let parts := (args.toList.zip f.paramNames.toList).map fun (a, pn) =>
        let (t, _) := termDoc a
        match v.params.find? (·.1 == pn) with
        | some (_, label, unit) =>
          s!"{vocabMark label}: {t}" ++ (match unit with | some u => " " ++ vocabMark u | none => "")
        | none => t
      (vocabMark v.name ++ (if parts.isEmpty then "" else "(" ++ "; ".intercalate parts ++ ")"), true)
    | none =>
      if args.isEmpty then (nameText f.shown, true)
      else (nameText f.shown ++ "(" ++ ", ".intercalate (argText.map (·.1)) ++ ")", true)
where
  wrapT (t : Term) : String :=
    let (s, atomic) := termDoc t
    if atomic then s else s!"({s})"

def wrapTerm (t : Term) : String :=
  let (s, atomic) := termDoc t
  if atomic then s else s!"({s})"

def cmpText : Cmp → String
  | .eq => "equals" | .ne => "does not equal" | .le => "is at most"
  | .lt => "is less than" | .ge => "is at least" | .gt => "is greater than"

/-! ## Documents -/

/-- A rendered statement: a one-line form (always unambiguous), whether it
needs no parentheses as an operand, and a multi-line layout. -/
structure Doc where
  flat : String
  atomic : Bool
  lines : Array (Nat × String)
  /-- Whether `flat` begins with the renderer's own English (which may be
  capitalised at the start of a sentence) rather than with a term, whose
  identifiers must keep their case: `price` and `Price` are different. -/
  ownLead : Bool := true
  deriving Inhabited

/-- A term, or a statement that begins with one: never capitalised. -/
def Doc.atom (s : String) : Doc := { flat := s, atomic := true, lines := #[(0, s)], ownLead := false }

def Doc.wrap (d : Doc) : String := if d.atomic then d.flat else s!"({d.flat})"

def lineWidth : Nat := 100

/-- One line when it fits, else the layout. -/
def Doc.best (d : Doc) : Array (Nat × String) :=
  if d.flat.length ≤ lineWidth then #[(0, d.flat)] else d.lines

def capitalize (s : String) : String :=
  match s.toList with
  | c :: cs => String.ofList (c.toUpper :: cs)
  | [] => s

def indentBy (n : Nat) (ls : Array (Nat × String)) : Array (Nat × String) :=
  ls.map fun (i, t) => (i + n, t)

/-- Numbered clauses `(1) …`, nested ones indented under their number. -/
def items (ds : Array Doc) : Array (Nat × String) := Id.run do
  let mut out := #[]
  for h : i in [0:ds.size] do
    let ls := ds[i].best
    for h2 : j in [0:ls.size] do
      let (ind, t) := ls[j]
      out := out.push (if j == 0 then (1, s!"({i + 1}) {t}") else (ind + 2, t))
  return out

def numbered (ds : Array Doc) : List String :=
  (List.range ds.size).map fun i => s!"({i + 1}) {ds[i]!.wrap}"

def joinAnd : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => a ++ " and " ++ b
  | a :: rest => a ++ ", " ++ joinAnd rest

partial def hasBinder : Form → Bool
  | .all .. | .ex .. => true
  | .imp _ a b | .iff a b | .and a b | .or a b => hasBinder a || hasBinder b
  | .not a => hasBinder a
  | _ => false

partial def andList : Form → Array Form
  | .and a b => andList a ++ andList b
  | f => #[f]

partial def orList : Form → Array Form
  | .or a b => orList a ++ orList b
  | f => #[f]

def binderText (b : Binder) : String :=
  nameText b.name ++ " (" ++ article (tyText b.ty) ++ ")"

partial def allChain : Form → Array Binder × Form
  | .all b body => let (bs, f) := allChain body; (#[b] ++ bs, f)
  | f => (#[], f)

partial def conv : Form → Doc
  | .tru => .atom "True (a statement that always holds)"
  | .fls => .atom "False (a statement that never holds)"
  | .lean s => .atom (leanMark s)
  | .cmp op a b => .atom s!"{wrapTerm a} {cmpText op} {wrapTerm b}"
  | .boolIs t v => .atom s!"{wrapTerm t} is {v}"
  | .mem x l => .atom s!"{wrapTerm x} is a member of {wrapTerm l}"
  | .pred f args =>
    .atom ((termDoc (.app f args)).1 ++ " holds")
  | f@(.all ..) =>
    let (bs, body) := allChain f
    let head := "for every " ++ joinAnd (bs.toList.map binderText)
    let bd := conv body
    { flat := head ++ ", " ++ bd.flat, atomic := false,
      lines := #[(0, capitalize head ++ ":")] ++ indentBy 1 bd.best }
  | .ex b scope body =>
    let later := hasBinder body
    let deps := ", ".intercalate scope.toList
    let dep :=
      if scope.isEmpty then
        (if later then ", chosen first: it cannot depend on any variable introduced after it" else "")
      else
        s!", whose value may depend on {deps}" ++
          (if later then " but not on any variable introduced after it" else "")
    let head := s!"there exists {nameText b.name} ({article (tyText b.ty)}{dep}) such that"
    let bd := conv body
    { flat := head ++ " " ++ bd.flat, atomic := false,
      lines := #[(0, capitalize head)] ++ indentBy 1 bd.best }
  | .imp hyp a b =>
    let da := conv a; let db := conv b
    let name := match hyp with | some h => s!" (call this {nameText h})" | none => ""
    { flat := s!"if {da.wrap}{name}, then {db.flat}", atomic := false,
      lines := #[(0, "If" ++ (match hyp with | some h => s!" (call this {nameText h})" | none => ""))] ++ indentBy 1 da.best ++
        #[(0, "then")] ++ indentBy 1 db.best }
  | .iff a b =>
    let da := conv a; let db := conv b
    { flat := s!"{da.wrap} if and only if {db.wrap}", atomic := false, ownLead := !da.atomic || da.ownLead,
      lines := #[(0, "Each of these holds exactly when the other does (if and only if):")] ++ items #[da, db] }
  | f@(.and ..) =>
    let ds := (andList f).map conv
    if ds.size == 2 then
      { flat := s!"both {ds[0]!.wrap} and {ds[1]!.wrap}", atomic := false,
        lines := #[(0, "Both of the following hold:")] ++ items ds }
    else
      { flat := "all of the following hold: " ++ "; ".intercalate (numbered ds),
        atomic := false, lines := #[(0, "All of the following hold:")] ++ items ds }
  | f@(.or ..) =>
    let ds := (orList f).map conv
    if ds.size == 2 then
      { flat := s!"{ds[0]!.wrap} or {ds[1]!.wrap}, or both", atomic := false,
        ownLead := !ds[0]!.atomic || ds[0]!.ownLead,
        lines := #[(0, "At least one of the following holds (possibly both):")] ++ items ds }
    else
      { flat := "at least one of the following holds: " ++ "; ".intercalate (numbered ds),
        atomic := false, lines := #[(0, "At least one of the following holds (possibly several):")] ++ items ds }
  | .not a =>
    let d := conv a
    { flat := s!"it is not the case that {d.wrap}", atomic := false,
      lines := #[(0, "It is not the case that:")] ++ indentBy 1 d.best }

/-- The English for a statement, one string per line (indentation is two
spaces per level). -/
def english (f : Form) : Array String :=
  let d := conv f
  let ls := d.best
  -- only the renderer's own first word is capitalised: an identifier keeps its case
  let ls := if d.flat.length ≤ lineWidth then #[(0, (if d.ownLead then capitalize d.flat else d.flat) ++ ".")]
    else ls.mapIdx fun i (n, t) => (n, if i == 0 then t else t)
  ls.map fun (n, t) => "".pushn ' ' (2 * n) ++ t

/-! ## Vocabulary used -/

partial def termVocab : Term → Array String
  | .app f args => (match f.vocab with | some v => #[v.name] | none => #[]) ++ args.foldl (· ++ termVocab ·) #[]
  | .field t _ | .neg t | .natToInt t | .intToNat t => termVocab t
  | .arith _ a b | .pair a b => termVocab a ++ termVocab b
  | .listLit xs => xs.foldl (· ++ termVocab ·) #[]
  | _ => #[]

partial def formVocab : Form → Array String
  | .all _ b | .ex _ _ b | .not b => formVocab b
  | .imp _ a b | .iff a b | .and a b | .or a b => formVocab a ++ formVocab b
  | .cmp _ a b | .mem a b => termVocab a ++ termVocab b
  | .boolIs t _ => termVocab t
  | .pred f as => (match f.vocab with | some v => #[v.name] | none => #[]) ++ as.foldl (· ++ termVocab ·) #[]
  | _ => #[]

end Leanto.Review.Render
