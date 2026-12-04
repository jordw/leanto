import Leanto

/-! Lean's functions on string positions (`String.Pos.Raw`, `String.Pos s`,
`String.Slice.Pos s`: UTF-8 byte offsets), translated with each position
as its byte offset (`Leanto.Impl`, "Positions"; docs/design.md §3.4).
`runPos op "s|p|n"` applies `op` to the string `s` with the pattern `p`
(as a `String`, as a `Char`: its first code point, and the predicate
`Char.isDigit`) and the number `n`. The `raw` operations visit every byte
offset of `s` and two past its end, so that mid-character and out-of-range
positions are covered; tests/vectors/Cases.lean runs them on text with 1-,
2-, 3- and 4-byte characters. -/

namespace Fixtures.StrPos

def br (s : String) : String := "[" ++ s ++ "]"

def showOpt (o : Option Nat) : String := match o with | some n => toString n | none => "none"

def showChar? (o : Option Char) : String := match o with | some c => c.toString | none => "none"

def showStr? (o : Option String) : String := match o with | some s => br s | none => "none"

/-- The three pattern kinds of one operation. -/
def kinds (str chr prd : String) : String := s!"{str} char={chr} pred={prd}"

def pieces (xs : List String) : String := ",".intercalate (xs.map br)

/-- The valid positions of `s` from `p` on, with their characters (`fuel`
bounds the walk). -/
def walk (s : String) (p : s.Pos) : Nat → List String
  | 0 => []
  | fuel + 1 =>
    if h : p = s.endPos then [s!"{p.offset.byteIdx}$"]
    else s!"{p.offset.byteIdx}{p.get h}" :: walk s (p.next h) fuel

/-- The valid positions of `s` before `p`, backwards, with `prev?`. -/
def walkBack (s : String) (p : s.Pos) : Nat → List Nat
  | 0 => []
  | fuel + 1 => match p.prev? with
    | some q => q.offset.byteIdx :: walkBack s q fuel
    | none => []

/-- The same walk on a slice, through its own positions. -/
def walkSlice (sl : String.Slice) (p : sl.Pos) : Nat → List String
  | 0 => []
  | fuel + 1 =>
    if h : p = sl.endPos then [s!"{p.offset.byteIdx}$"]
    else s!"{p.offset.byteIdx}{p.get h}" :: walkSlice sl (p.next h) fuel

/-- A legacy `String.Iterator` walked to the end. -/
def walkIter (it : String.Legacy.Iterator) : Nat → List String
  | 0 => []
  | fuel + 1 =>
    if it.hasNext then s!"{it.pos.byteIdx}{it.curr}" :: walkIter it.next fuel
    else [s!"{it.pos.byteIdx}$"]

/-- Raw positions walked with `next` until `atEnd`. -/
def walkRaw (s : String) (p : String.Pos.Raw) : Nat → List Nat
  | 0 => []
  | fuel + 1 => if p.atEnd s then [p.byteIdx] else p.byteIdx :: walkRaw s (p.next s) fuel

/-- The comma-separated fields of `s`, found with `Pos.find` from each
field's start: the loop real parsers write. -/
def fields (s : String) (p : s.Pos) : Nat → List String
  | 0 => []
  | fuel + 1 =>
    let q := p.find ','
    let f := s.extract p q
    if h : q = s.endPos then [f] else f :: fields s (q.next h) fuel

@[leanto] def runPos (op arg : String) : String :=
  match arg.splitOn "|" with
  | [s, p, k] =>
    let c := p.toList.headD ' '
    let n := k.toNat?.getD 0
    let size := s.utf8ByteSize
    let offsets := List.range (size + 3)
    match op with
    -- every byte offset, valid or not
    | "raw" =>
      " ".intercalate (offsets.map fun i =>
        let q : String.Pos.Raw := ⟨i⟩
        s!"{i}:{(q.get s)}/{showChar? (q.get? s)}/{q.isValid s}/{(q.next s).byteIdx}/{(q.prev s).byteIdx}/{q.atEnd s}")
    | "extract" =>
      " ".intercalate (offsets.flatMap fun b => offsets.map fun e =>
        br (String.Pos.Raw.extract s ⟨b⟩ ⟨e⟩))
    | "getBang" => s!"{String.Pos.Raw.get! s ⟨n⟩}"
    | "arith" =>
      let q : String.Pos.Raw := ⟨n⟩
      s!"{(q + c).byteIdx} {(q + p).byteIdx} {(q - c).byteIdx} {(q.offsetBy ⟨size⟩).byteIdx} {(q.increaseBy 2).byteIdx} {(q.decreaseBy 2).byteIdx} {q.inc.byteIdx} {q.dec.byteIdx} {q.byteDistance s.rawEndPos} {q.offsetOfPos s} {decide (q < s.rawEndPos)} {decide (q ≤ s.rawEndPos)} {q == s.rawEndPos} {String.Pos.Raw.substrEq s q p 0 p.utf8ByteSize}"
    -- valid positions
    | "walk" =>
      s!"{" ".intercalate (walk s s.startPos (size + 1))} back={walkBack s s.endPos (size + 1)} raw={walkRaw s 0 (size + 2)} iter={" ".intercalate (walkIter s.iter (size + 2))}"
    | "pos" =>
      let ps := offsets.map fun i => showOpt ((s.pos? ⟨i⟩).map (·.offset.byteIdx))
      s!"{" ".intercalate ps} bang={(s.pos! ⟨n⟩).offset.byteIdx}"
    | "posOps" =>
      match s.pos? ⟨n⟩ with
      | some q =>
        let nx := q.next?.map (·.offset.byteIdx)
        let pv := q.prev?.map (·.offset.byteIdx)
        s!"get?={showChar? q.get?} next?={showOpt nx} prev?={showOpt pv} end={decide (q = s.endPos)} start={q == s.startPos} lt={decide (q < s.endPos)} le={decide (s.startPos ≤ q)} from={br (s.sliceFrom q).copy} to={br (s.sliceTo q).copy} ext={br (s.extract s.startPos q)} slice?={showStr? ((s.slice? q s.endPos).map (·.copy))} back?={showStr? ((s.slice? s.endPos q).map (·.copy))}"
      | none => "invalid"
    | "bangs" =>
      s!"{s.endPos.get!} {(s.endPos.next!).offset.byteIdx} {(s.startPos.prev!).offset.byteIdx} {br (s.slice! s.endPos s.startPos).copy}"
    -- searching
    | "find?" =>
      kinds (showOpt ((s.find? p).map (·.offset.byteIdx))) (showOpt ((s.find? c).map (·.offset.byteIdx)))
        (showOpt ((s.find? Char.isDigit).map (·.offset.byteIdx)))
    | "find" =>
      kinds (toString (s.find p).offset.byteIdx) (toString (s.find c).offset.byteIdx)
        (toString (s.find Char.isDigit).offset.byteIdx)
    | "revFind?" =>
      kinds "-" (showOpt ((s.revFind? c).map (·.offset.byteIdx)))
        (showOpt ((s.revFind? Char.isDigit).map (·.offset.byteIdx)))
    | "posFind" =>
      match s.pos? ⟨n⟩ with
      | some q =>
        kinds (toString (q.find p).offset.byteIdx) (toString (q.find c).offset.byteIdx)
          (toString (q.find Char.isDigit).offset.byteIdx) ++
        s!" rev={showOpt ((q.revFind? c).map (·.offset.byteIdx))} revPred={showOpt ((q.revFind? Char.isDigit).map (·.offset.byteIdx))}"
      | none => "invalid"
    | "fields" => pieces (fields s s.startPos (size + 1))
    -- splitting
    | "split" =>
      kinds (pieces ((s.split p).toList.map (·.copy))) (pieces ((s.split c).toList.map (·.copy)))
        (pieces ((s.split Char.isDigit).toList.map (·.copy)))
    | "splitInclusive" =>
      kinds (pieces ((s.splitInclusive p).toList.map (·.copy))) (pieces ((s.splitInclusive c).toList.map (·.copy)))
        (pieces ((s.splitInclusive Char.isDigit).toList.map (·.copy)))
    | "splitArray" =>
      let a := (s.split c).toArray.map (·.copy)
      s!"{a.size} {pieces a.toList} legacy={pieces (s.splitToList (· == c))}"
    -- a slice's own positions (it is its contents, here `s` without its
    -- first and last code points)
    | "slice" =>
      let sl := (s.drop 1).dropEnd 1
      let found := (sl.find? c).map (·.offset.byteIdx)
      let rev := (sl.revFind? c).map (·.offset.byteIdx)
      let parts := (sl.split c).toList.map (·.copy)
      let at? := (sl.pos? ⟨n⟩).map fun q => s!"{showChar? q.get?}/{br (sl.sliceFrom q).copy}/{br (sl.sliceTo q).copy}"
      s!"{" ".intercalate (walkSlice sl sl.startPos (size + 1))} size={sl.utf8ByteSize} end={sl.endPos.offset.byteIdx} find?={showOpt found} rev={showOpt rev} split={pieces parts} at={showStr? at?} ins={pieces ((sl.splitInclusive c).toList.map (·.copy))}"
    -- `Substring.Raw`, a string and two raw positions
    | "substring" =>
      let sub := s.toRawSubstring.drop 1
      s!"{br (sub.takeWhile Char.isAlpha).toString} {br (sub.dropWhile Char.isAlpha).toString} {sub.bsize} {(sub.posOf c).byteIdx} {br (sub.extract ⟨0⟩ ⟨n⟩).toString}"
    | _ => "bad op"
  | _ => "bad arg"

/-! `Leanto.Impl`'s definitions agree with Lean's own functions on every
byte offset of text with 1- to 4-byte characters (checked when this file
is built; the generated code is checked against Lean through
tests/vectors/Cases.lean). -/

def samples : List String := ["", "a", "é", "€", "😀", "aé€😀b", "x,1é,€2,😀,", "a,,b,", "héllo, wörld"]

def offsetsOf (s : String) : List Nat := List.range (s.utf8ByteSize + 3)

#guard samples.all fun s => (offsetsOf s).all fun i =>
  Leanto.Impl.rawGet? s i == String.Pos.Raw.get? s ⟨i⟩ &&
  Leanto.Impl.rawNext s i == (String.Pos.Raw.next s ⟨i⟩).byteIdx &&
  Leanto.Impl.pos? s i == (s.pos? ⟨i⟩).map (·.offset.byteIdx) &&
  (offsetsOf s).all fun j => Leanto.Impl.extract s i j == String.Pos.Raw.extract s ⟨i⟩ ⟨j⟩

#guard samples.all fun s => (offsetsOf s).all fun i =>
  match s.pos? ⟨i⟩ with
  | some p =>
    Leanto.Impl.posGet? s i == p.get? &&
    Leanto.Impl.posNext? s i == p.next?.map (·.offset.byteIdx) &&
    Leanto.Impl.posPrev? s i == p.prev?.map (·.offset.byteIdx) &&
    Leanto.Impl.sliceFrom s i == (s.sliceFrom p).copy &&
    Leanto.Impl.sliceTo s i == (s.sliceTo p).copy &&
    Leanto.Impl.slice? s i s.utf8ByteSize == (s.slice? p s.endPos).map (·.copy) &&
    Leanto.Impl.slice? s s.utf8ByteSize i == (s.slice? s.endPos p).map (·.copy)
  | none => true

#guard samples.all fun s => [",", "", "é", "😀", "ab", "l", ",,"].all fun pat =>
  let c := pat.toList.headD ' '
  Leanto.Impl.stringSplitS s pat == (s.split pat).toList.map (·.copy) &&
  Leanto.Impl.stringSplitC s c == (s.split c).toList.map (·.copy) &&
  Leanto.Impl.stringSplitP s Char.isDigit == (s.split Char.isDigit).toList.map (·.copy) &&
  Leanto.Impl.stringSplitInclusiveS s pat == (s.splitInclusive pat).toList.map (·.copy) &&
  Leanto.Impl.stringSplitInclusiveC s c == (s.splitInclusive c).toList.map (·.copy) &&
  Leanto.Impl.stringSplitInclusiveP s Char.isDigit == (s.splitInclusive Char.isDigit).toList.map (·.copy)

end Fixtures.StrPos
