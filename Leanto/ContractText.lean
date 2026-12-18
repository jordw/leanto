import Lean
import Leanto.ContractData

/-!
# The contract block (proposals/rpc-interface.md, "Contracted exports")

One renderer, for every language: a printer supplies only its comment syntax.
Nothing here is language specific: the text names the languages whose entry
points run a check. `contractBlocks` reads the blocks back (`gen --check`).
-/

namespace Leanto.Contract

/-- The block's first line. `contractBlocks` finds blocks by it. -/
def contractHeader : String := "Contract:"

/-- The line that ends a block. -/
def contractEnd : String := "translation: "

/-- Every language `leanto gen` writes. -/
def allLangs : List String := ["ts", "rb", "py", "java", "go", "rs"]

/-- At most this many spec lines, then "and N more: <kinds>". -/
def contractCap : Nat := 5

/-- One spec or exploration line of the block. -/
def specLine (c : FnContract) (s : SpecRef) : String :=
  let axs := if s.axioms.isEmpty then "" else s!"; axioms: {", ".intercalate s.axioms.toList}"
  let kits := String.join (s.kits.toList.map fun k =>
    s!"; kit {k.kit}, which excludes {if k.excludes.isEmpty then "nothing declared" else ", ".intercalate k.excludes.toList}" ++
      (if k.undetermined.isEmpty then "" else s!" (not determined: {", ".intercalate k.undetermined.toList})"))
  let unres := if s.unresolved.isEmpty then "" else s!" (unresolved: {"; ".intercalate s.unresolved.toList})"
  match s.position with
  | .assumes => s!"assumes `{c.fn}`: only in the hypotheses of {s.name} ({s.file}{match s.via with | some v => s!"; through {v}" | none => ""})"
  | .result =>
    let via := match s.via with | some v => s!"; through {v}" | none => ""
    s!"{s.status.label}{unres}: {s.name} ({s.file}{via}{kits}{axs})"

def exploredLine (e : ExploredRef) : String :=
  let bs := ", ".intercalate (e.bounds.toList.map fun (k, v) => s!"{k} {v}")
  let bs := if bs.isEmpty then "default bounds" else bs
  s!"{Status.exploredWithinBounds.label}: {e.model} {e.property} ({bs}; {e.states} states, {if e.complete then "every reachable state" else "search cut short"})"

/-- The block for a function, one string per line, each starting with two
spaces except the header; `[]` when there is no contract. -/
def contractLinesOf (c : FnContract) (cap : Bool := true)
    (translation : String := translation ++ "; the proofs are about the Lean definition") : List String := Id.run do
  let mut out := [contractHeader]
  if c.checked.isEmpty then
    out := out ++ ["  checked at the call: argument types only"]
  else
    for a in c.checked do
      let ls := a.langs.toList
      let no := allLangs.filter (!ls.contains ·)
      let tail := if no.isEmpty then "" else s!"; not in {", ".intercalate no}"
      out := out ++ [s!"  checked at the call: `{a.param}` is {a.what} (in {", ".intercalate ls}{tail})"]
  unless c.notChecked.isEmpty do
    out := out ++ [s!"  not checked at the call (Lean's signature requires it): {"; ".intercalate (c.notChecked.toList.map (s!"`{·}`"))}"]
  unless c.refinedTypes.isEmpty do
    out := out ++ [s!"  refined argument types (checked by the JSON decoders; a value the host builds itself may not be): {"; ".intercalate c.refinedTypes.toList}"]
  -- the constraining specs and explorations, strongest first, then the
  -- specs that only assume the function
  let constrain := (c.specs.filter (·.position == .result)).map fun s => (s.status.rank, s.name, specLine c s)
  let explored := c.explored.map fun e => (Status.exploredWithinBounds.rank, s!"{e.model}.{e.property}", exploredLine e)
  let sorted := (constrain ++ explored).qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
  let assumes := (c.specs.filter (·.position == .assumes)).map fun s => specLine c s
  let lines := sorted.map (·.2.2) ++ assumes
  if lines.isEmpty then
    out := out ++ ["  specs: none"]
  else
    out := out ++ (lines.toList.take (if cap then contractCap else lines.size)).map ("  " ++ ·)
    if cap && lines.size > contractCap then
      -- strongest first, so the hidden lines are the weakest: say what they are
      let rank (r : Nat) : String :=
        match [Status.proved, .provedUnderAssumptions, .exploredWithinBounds, .testedOnly].find? (·.rank == r) with
        | some s => s.label | none => "other"
      let hidden := (sorted.map (rank ·.1)).toList ++ assumes.toList.map (fun _ => "assumes")
      let hidden := hidden.drop contractCap
      let kinds := hidden.eraseDups.map fun k => s!"{(hidden.filter (· == k)).length} {k}"
      out := out ++ [s!"  and {lines.size - contractCap} more: {", ".intercalate kinds}"]
  out := out ++ [s!"  {contractEnd}{translation}"]
  -- each line becomes one comment line: a line break inside one (a long type,
  -- wrapped by Lean's printer) would end the comment in `///`, `//` and `#`
  return out.map fun l => (l.replace "\r" " ").replace "\n" " "

/-- The contract blocks of a generated file's text: each a list of lines
with the comment syntax (`///`, `//`, `#`, `*`, `/**`, quotes) and
indentation stripped, from `Contract:` to the translation line. What
`gen --check` compares. -/
def contractBlocks (text : String) : List (List String) := Id.run do
  let strip (l : String) : String :=
    let l := l.trimAscii.toString
    let l := (l.dropWhile fun c => c == '/' || c == '*' || c == '#' || c == ' ' || c == '\t' || c == '"').toString
    l.trimAsciiEnd.toString
  let mut blocks : Array (List String) := #[]
  let mut cur : Option (Array String) := none
  for raw in text.splitOn "\n" do
    let l := strip raw
    match cur with
    | none => if l == contractHeader then cur := some #[l]
    | some acc =>
      let acc := acc.push l
      if (l.dropWhile (· == ' ')).toString.startsWith contractEnd then
        blocks := blocks.push acc.toList; cur := none
      else cur := some acc
  return blocks.toList

end Leanto.Contract
