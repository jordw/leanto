import Leanto.Vocab

/-!
# Malformed `@[leanto_vocab]` annotations: every one is refused, with a location

`tests/review/run.sh` runs this file through Lean and compares the errors
(`file:line:column: message`) with `tests/review/golden-reject.txt`. Each
declaration below is wrong in one way, named in its docstring; the golden
file shows that each is an error at the offending piece of the annotation.
No declaration here is accepted.
-/

namespace ReviewReject

/-- A parameter the function does not have. -/
@[leanto_vocab "price" (nope "original price")]
def unknownParam (cents : Nat) : Nat := cents

/-- The same parameter annotated twice (it would be shown with two labels). -/
@[leanto_vocab "price" (cents "original price") (cents "list price")]
def twice (cents : Nat) : Nat := cents

/-- An implicit parameter is not an argument a reader sees. -/
@[leanto_vocab "price" (cents "original price")]
def implicitParam {cents : Nat} (n : Nat) : Nat := n + cents

/-- A proof parameter is not an argument a reader sees. -/
@[leanto_vocab "price" (h "evidence")]
def proofParam (n : Nat) (h : n > 0) : Nat := n

/-- A display name that is a logical word would read as an operator. -/
@[leanto_vocab "not discounted" (cents "price")]
def logicName (cents : Nat) : Nat := cents

/-- A label that says `at most` would hide or fake a comparison. -/
@[leanto_vocab "price" (cents "price at most")]
def logicLabel (cents : Nat) : Nat := cents

/-- A unit that says `or`. -/
@[leanto_vocab "price" (cents "price" "dollars or cents")]
def logicUnit (cents : Nat) : Nat := cents

/-- An empty display name. -/
@[leanto_vocab "" (cents "price")]
def emptyName (cents : Nat) : Nat := cents

/-- A template in braces: free-form phrases are not accepted. -/
@[leanto_vocab "the discounted price of {cents}" (cents "price")]
def template (cents : Nat) : Nat := cents

/-- Punctuation that could add structure. -/
@[leanto_vocab "price" (cents "(a) price; always")]
def punctuation (cents : Nat) : Nat := cents

/-- A function with no parameter cannot label one. -/
@[leanto_vocab "constant" (x "value")]
def noParams : Nat := 3

/-- An unnamed parameter cannot be labelled by name. -/
@[leanto_vocab "double" (a "amount")]
def unnamed : Nat → Nat := fun n => n + n

end ReviewReject
