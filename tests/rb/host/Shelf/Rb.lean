/-! Rendering Lean values as Ruby literals, so that expected values in the
generated check scripts are computed by Lean (never hand-written). Not
`@[leanto]`: not translated. -/
namespace Shelf.Rb

def esc (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    let n := c.toNat
    if c == '"' then out := out ++ "\\\""
    else if c == '\\' then out := out ++ "\\\\"
    else if c == '#' then out := out ++ "\\#"
    else if n >= 32 && n < 127 then out := out.push c
    else out := out ++ "\\u{" ++ String.ofList (Nat.toDigits 16 n) ++ "}"
  return out ++ "\""

class ToRb (α : Type) where
  rb : α → String

export ToRb (rb)

instance : ToRb Nat := ⟨toString⟩
instance : ToRb Int := ⟨toString⟩
instance : ToRb Bool := ⟨toString⟩
instance : ToRb String := ⟨esc⟩
instance : ToRb Char := ⟨fun c => esc (String.singleton c)⟩
instance : ToRb UInt8 := ⟨fun x => toString x.toNat⟩
instance : ToRb UInt16 := ⟨fun x => toString x.toNat⟩
instance : ToRb UInt32 := ⟨fun x => toString x.toNat⟩
instance : ToRb UInt64 := ⟨fun x => toString x.toNat⟩
instance : ToRb USize := ⟨fun x => toString x.toNat⟩
instance : ToRb Unit := ⟨fun _ => "nil"⟩
instance {n} : ToRb (Fin n) := ⟨fun x => toString x.val⟩
instance [ToRb α] : ToRb (List α) := ⟨fun xs => "[" ++ ", ".intercalate (xs.map rb) ++ "]"⟩
instance [ToRb α] : ToRb (Array α) := ⟨fun xs => rb xs.toList⟩
instance [ToRb α] [ToRb β] : ToRb (α × β) := ⟨fun (a, b) => s!"[{rb a}, {rb b}]"⟩
/-- `Option` of a non-nullable type: nil or the value. -/
instance (priority := low) [ToRb α] : ToRb (Option α) := ⟨fun | none => "nil" | some a => rb a⟩
/-- `Option (Option α)`: boxed. -/
instance [ToRb α] : ToRb (Option (Option α)) :=
  ⟨fun | none => "nil" | some x => s!"Leanto::Rt::Some.new(value: {rb x})"⟩
/-- `Option Unit`: boxed. -/
instance : ToRb (Option Unit) :=
  ⟨fun | none => "nil" | some _ => "Leanto::Rt::Some.new(value: nil)"⟩
instance [ToRb ε] [ToRb α] : ToRb (Except ε α) :=
  ⟨fun | .ok a => s!"Leanto::Rt::Ok.new(value: {rb a})" | .error e => s!"Leanto::Rt::Err.new(error: {rb e})"⟩

/-- One check line: the Ruby call (arguments rendered by `rb`) and Lean's value. -/
def chk [ToRb α] (label call : String) (v : α) : String :=
  s!"chk({esc label}, -> \{ {call} }, {rb v})"

/-- `call` (Ruby) must raise the exception class `cls`: a host error, which
Lean has no counterpart for. -/
def raises (label cls call : String) : String :=
  s!"raises({esc label}, {cls}, -> \{ {call} })"

/-- A line of Ruby, copied into the check script as it is. -/
def raw (code : String) : String := "rb: " ++ code

/-- Load every file of the generated tree `gen/<dir>`. -/
def loadTree (dir : String) : String :=
  raw s!"Dir[File.join(__dir__, \"../../../gen/{dir}/**/*.rb\")].sort.each \{ |f| require f }"

def emit (lines : List String) : IO Unit := do
  for l in lines do IO.println l

end Shelf.Rb
