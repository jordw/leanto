import Leanto

/-! Lean's slicing and pattern functions on strings (`take`, `dropWhile`,
`dropPrefix?`, `trimAscii`, `contains`, `replace`, …), which work on
`String.Slice` and are translated through `Leanto.Impl` ("Slicing and
patterns"); and prefix tests on lists. `runStrs op "s|p|r|n"` applies `op`
to `s` with the pattern `p` as a `String`, as a `Char` (its first code
point) and, for comparison, the predicate `Char.isDigit`, or with the
count `n`. Results are bracketed, so that empty strings show. -/

namespace Fixtures.Strs

def br (s : String) : String := "[" ++ s ++ "]"

def brOpt (o : Option String) : String := match o with | some s => br s | none => "none"

/-- The three pattern kinds of one operation. -/
def kinds (str chr prd : String) : String := s!"{str} char={chr} pred={prd}"

@[leanto] def runStrs (op arg : String) : String :=
  match arg.splitOn "|" with
  | [s, p, r, k] =>
    let c := p.toList.headD ' '
    let n := k.toNat?.getD 0
    match op with
    | "take" => br (s.take n).copy
    | "drop" => br (s.drop n).copy
    | "takeEnd" => br (s.takeEnd n).copy
    | "dropEnd" => br (s.dropEnd n).copy
    | "takeWhile" => kinds (br (s.takeWhile p).copy) (br (s.takeWhile c).copy) (br (s.takeWhile Char.isDigit).copy)
    | "dropWhile" => kinds (br (s.dropWhile p).copy) (br (s.dropWhile c).copy) (br (s.dropWhile Char.isDigit).copy)
    | "takeEndWhile" =>
      kinds (br (s.takeEndWhile p).copy) (br (s.takeEndWhile c).copy) (br (s.takeEndWhile Char.isDigit).copy)
    | "dropEndWhile" =>
      kinds (br (s.dropEndWhile p).copy) (br (s.dropEndWhile c).copy) (br (s.dropEndWhile Char.isDigit).copy)
    | "dropPrefix?" =>
      kinds (brOpt ((s.dropPrefix? p).map (·.copy))) (brOpt ((s.dropPrefix? c).map (·.copy)))
        (brOpt ((s.dropPrefix? Char.isDigit).map (·.copy)))
    | "dropSuffix?" =>
      kinds (brOpt ((s.dropSuffix? p).map (·.copy))) (brOpt ((s.dropSuffix? c).map (·.copy)))
        (brOpt ((s.dropSuffix? Char.isDigit).map (·.copy)))
    | "dropPrefix" => kinds (br (s.dropPrefix p).copy) (br (s.dropPrefix c).copy) (br (s.dropPrefix Char.isDigit).copy)
    | "dropSuffix" => kinds (br (s.dropSuffix p).copy) (br (s.dropSuffix c).copy) (br (s.dropSuffix Char.isDigit).copy)
    | "startsWith" => kinds (toString (s.startsWith p)) (toString (s.startsWith c)) (toString (s.startsWith Char.isDigit))
    | "endsWith" => kinds (toString (s.endsWith p)) (toString (s.endsWith c)) (toString (s.endsWith Char.isDigit))
    | "isPrefixOf" => toString (p.isPrefixOf s)
    | "contains" => kinds (toString (s.contains p)) (toString (s.contains c)) (toString (s.contains Char.isDigit))
    | "any" => kinds (toString (s.any p)) (toString (s.any c)) (toString (s.any Char.isDigit))
    | "all" => kinds (toString (s.all p)) (toString (s.all c)) (toString (s.all Char.isDigit))
    | "replace" => kinds (s.replace p r) (s.replace c r) (s.replace Char.isDigit r)
    | "trim" => s!"{br s.trimAscii.copy} start={br s.trimAsciiStart.copy} end={br s.trimAsciiEnd.copy}"
    -- several operations on one slice, and slices compared
    | "slices" =>
      let sl := (s.drop 1).dropEnd 1
      s!"{br (sl.take n).copy} {br (sl.dropWhile c).toString} {br sl.trimAscii.copy} {sl.contains p} {sl.startsWith c} {sl.isEmpty} {sl == p.toSlice}"
    -- prefixes and suffixes of the lists of code points
    | "lists" =>
      let a := s.toList
      let b := p.toList
      let shw (o : Option (List Char)) : String := brOpt (o.map String.ofList)
      s!"{b.isPrefixOf a} {b.isSuffixOf a} {shw (b.isPrefixOf? a)} {shw (b.isSuffixOf? a)}"
    -- small library functions, inlined or runtime primitives in the
    -- generated code: character tests, `String.intercalate`, `Int.repr`,
    -- `List.getD`, `Ordering` tests, `!=` and `Nat` to `Int`
    | "helpers" =>
      let cs := s.toList
      let flags := cs.map fun c =>
        String.ofList ([c.isWhitespace, c.isUpper, c.isLower, c.isAlpha, c.isAlphanum, c.isDigit].map
          fun b => if b then '1' else '0') ++ String.ofList [c.toUpper, c.toLower]
      let o := compare s p
      let i : Int := (n : Int) - 3
      s!"{r.intercalate flags} {i} {i.repr} {(cs.getD n '?')} {o.isLT} {o.isLE} {o.isEq} {o.isGT} {o.isGE} {o.isNe} {s != p} {n != 3}"
    | _ => "bad op"
  | _ => "bad arg"

end Fixtures.Strs
