/-! Lean's own `String.Pos.Raw` functions at every byte offset (and past the
end) of a few strings; compared with rw/rustic-crow's runtime/rs/rt.rs
`str_get`/`str_prev`/`str_extract`/`str_is_valid` by pos/run.sh. -/
def samples : List String := ["", "a", "é", "aé😀b", "日本", "x😀"]

def main : IO Unit := do
  for s in samples do
    let n := s.utf8ByteSize + 2
    for i in List.range n do
      let p : String.Pos.Raw := ⟨i⟩
      IO.println s!"get {s.length} {i} {(String.Pos.Raw.get s p).toNat}"
      IO.println s!"valid {s.length} {i} {String.Pos.Raw.isValid s p}"
      IO.println s!"prev {s.length} {i} {(String.Pos.Raw.prev s p).byteIdx}"
      IO.println s!"next {s.length} {i} {(String.Pos.Raw.next s p).byteIdx}"
      for j in List.range n do
        IO.println s!"extract {s.length} {i} {j} {(String.Pos.Raw.extract s p ⟨j⟩).toList.map Char.toNat}"
