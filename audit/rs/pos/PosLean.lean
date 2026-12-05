/-! Lean's own `String.Pos.Raw` functions at every byte offset (and past the
end) of a few strings; compared with runtime/rs/rt.rs
`str_get`/`str_prev`/`str_extract`/`str_is_valid` and the searches
`str_find`/`str_rev_find`/`str_find_str` by pos/run.sh. A search from a raw
offset is Lean's search over the slice from (or, backwards, up to) it:
`Substring.Raw.toSlice?`, `none` unless the offset is a valid position. -/
def samples : List String := ["", "a", "é", "aé😀b", "日本", "x😀"]

/-- The predicates searched for (`pos/src/main.rs` has the same). -/
def preds : List (Char → Bool) := [(· == 'é'), (· == 'b'), fun _ => true, fun c => c.toNat > 127]

/-- The string patterns searched for. -/
def pats : List String := ["", "é", "😀b", "本", "a", "aé😀b", "aé😀bx"]

def showOpt : Option Nat → String
  | some n => toString n
  | none => "-"

def findRaw (s : String) (i : Nat) (p : Char → Bool) : Option Nat :=
  (Substring.Raw.mk s ⟨i⟩ ⟨s.utf8ByteSize⟩).toSlice?.bind fun sl => (sl.find? p).map (i + ·.offset.byteIdx)

def revFindRaw (s : String) (i : Nat) (p : Char → Bool) : Option Nat :=
  (Substring.Raw.mk s ⟨0⟩ ⟨i⟩).toSlice?.bind fun sl => (sl.revFind? p).map (·.offset.byteIdx)

def findStrRaw (s : String) (i : Nat) (pat : String) : Option Nat :=
  (Substring.Raw.mk s ⟨i⟩ ⟨s.utf8ByteSize⟩).toSlice?.bind fun sl => (sl.find? pat).map (i + ·.offset.byteIdx)

def main : IO Unit := do
  for s in samples do
    let n := s.utf8ByteSize + 2
    for i in List.range n do
      let p : String.Pos.Raw := ⟨i⟩
      IO.println s!"get {s.length} {i} {(String.Pos.Raw.get s p).toNat}"
      IO.println s!"valid {s.length} {i} {String.Pos.Raw.isValid s p}"
      IO.println s!"prev {s.length} {i} {(String.Pos.Raw.prev s p).byteIdx}"
      IO.println s!"next {s.length} {i} {(String.Pos.Raw.next s p).byteIdx}"
      for (pr, k) in preds.zipIdx do
        IO.println s!"find {s.length} {i} {k} {showOpt (findRaw s i pr)}"
        IO.println s!"rev {s.length} {i} {k} {showOpt (revFindRaw s i pr)}"
      for (pat, k) in pats.zipIdx do
        IO.println s!"fstr {s.length} {i} {k} {showOpt (findStrRaw s i pat)}"
      for j in List.range n do
        IO.println s!"extract {s.length} {i} {j} {(String.Pos.Raw.extract s p ⟨j⟩).toList.map Char.toNat}"
    -- searches from far past the end (past 2^64 too)
    for i in [s.utf8ByteSize + 10, 2 ^ 64 + 3] do
      for (pr, k) in preds.zipIdx do
        IO.println s!"find {s.length} {i} {k} {showOpt (findRaw s i pr)}"
        IO.println s!"rev {s.length} {i} {k} {showOpt (revFindRaw s i pr)}"
      for (pat, k) in pats.zipIdx do
        IO.println s!"fstr {s.length} {i} {k} {showOpt (findStrRaw s i pat)}"
