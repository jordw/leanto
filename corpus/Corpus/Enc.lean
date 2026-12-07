import Lean.Data.Json
import Std.Data.HashMap
import Leanto.Json

/-! JSON encoding of corpus arguments and results, following docs/design.md §3.5:
integers as decimal strings, tuples as arrays, `Option` as `null`/value
(a nested option boxes its inner value as `{"some": …}`), `Char` as a
one-character string. Used only by the corpus vectors (corpus/vectors), never
exported. -/

namespace Corpus
open Lean

class Enc (α : Type) where
  enc : α → Json
  /-- does `none : Option α` need boxing (α is itself an `Option`)? -/
  isOpt : Bool := false

export Enc (enc)

instance : Enc Nat := ⟨fun n => .str (toString n), false⟩
instance : Enc Int := ⟨fun n => .str (toString n), false⟩
instance : Enc UInt8 := ⟨fun n => .str (toString n.toNat), false⟩
instance : Enc UInt16 := ⟨fun n => .str (toString n.toNat), false⟩
instance : Enc UInt32 := ⟨fun n => .str (toString n.toNat), false⟩
instance : Enc UInt64 := ⟨fun n => .str (toString n.toNat), false⟩
instance : Enc Bool := ⟨fun b => .bool b, false⟩
instance : Enc String := ⟨fun s => .str s, false⟩
instance : Enc Char := ⟨fun c => .str c.toString, false⟩
-- a Float encodes as its IEEE-754 bits, "0x" + 16 hex digits, so equal
-- doubles give equal text in every language (the codecs' Float encoding,
-- docs/design.md §3.5)
instance : Enc Float := ⟨fun f => .str s!"0x{Leanto.EncodeJson.floatBitsHex f}", false⟩
instance : Enc Unit := ⟨fun _ => .null, false⟩
instance [Enc α] : Enc (List α) := ⟨fun xs => .arr (xs.map enc).toArray, false⟩
instance [Enc α] : Enc (Array α) := ⟨fun xs => .arr (xs.map enc), false⟩
instance [Enc α] [Enc β] : Enc (α × β) := ⟨fun (a, b) => .arr #[enc a, enc b], false⟩
instance [i : Enc α] : Enc (Option α) where
  enc
    | none => .null
    | some a => if i.isOpt then Json.mkObj [("some", enc a)] else enc a
  isOpt := true
instance [Enc ε] [Enc α] : Enc (Except ε α) where
  enc
    | .ok a => Json.mkObj [("ok", enc a)]
    | .error e => Json.mkObj [("error", enc e)]

def case (args : List Json) (result : Json) : Json :=
  Json.mkObj [("args", .arr args.toArray), ("result", result)]

end Corpus
