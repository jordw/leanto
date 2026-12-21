/-!
# The files of a new model

The text `leanto model new` (and `leanto init`, for its one model) writes:
an `Api.lean` with one exported function, its `Spec.lean` and its
`Proof.lean`, in the model's namespace (<prefix>.<Model>, or just <Model>),
so the model passes `--require-spec=all`. Shared by both commands.
-/

namespace Leanto.ModelFiles

/-- `Api.lean`: one example function, exported. -/
def apiText (ns : String) : String :=
  "import Leanto\n\n" ++
  "/-!\n# The model API: what `@[leanto]` exports\n-/\n\n" ++
  "namespace " ++ ns ++ "\n\n" ++
  "/-- Twice the input. -/\n" ++
  "@[leanto] def doubled (n : Nat) : Nat :=\n  n + n\n\n" ++
  "end " ++ ns ++ "\n"

/-- `Spec.lean`: the example's spec. -/
def specText (model ns : String) : String :=
  "import " ++ model ++ ".Api\n\n" ++
  "/-!\n# What the model promises\n\n" ++
  "Each `def` of type `Prop` here is proved in `Proof.lean`; under the\n" ++
  "convention every exported function needs a proved spec.\n-/\n\n" ++
  "namespace " ++ ns ++ ".Spec\n\n" ++
  "/-- `doubled` never shrinks its input. -/\n" ++
  "def doubled_ge : Prop := ∀ n, n ≤ doubled n\n\n" ++
  "end " ++ ns ++ ".Spec\n"

/-- `Proof.lean`: the example's proof. -/
def proofText (model ns : String) : String :=
  "import " ++ model ++ ".Spec\n\n" ++
  "/-!\n# Proofs of the specs in `Spec.lean`\n-/\n\n" ++
  "namespace " ++ ns ++ "\n\n" ++
  "theorem doubled_ge : Spec.doubled_ge := by\n" ++
  "  intro n\n  simp only [doubled]\n  omega\n\n" ++
  "end " ++ ns ++ "\n"

/-- `Machine.lean`: a small `@[leanto_machine]` beside the model, the
machines convention's home for this model (`leanto machines check`
discovers it). -/
def machineText (ns : String) : String :=
  "import Leanto\n\n" ++
  "/-!\n# Machines against this model: `leanto machines check`\n\n" ++
  "A `@[leanto_machine]` here is discovered by `leanto machines check`\n" ++
  "(routine tier by default; `(tier := extended)` for the slower tier). A\n" ++
  "broken variant is a `@[leanto_mutant (of := …) (fails := \"…\")]`: it\n" ++
  "passes only by failing with exactly that property. -/\n\n" ++
  "namespace " ++ ns ++ "\n\n" ++
  "open Leanto\n\n" ++
  "/-- The inputs: add one, add two. -/\n" ++
  "inductive In where\n" ++
  "  | add1\n" ++
  "  | add2\n" ++
  "  deriving Repr, DecidableEq, EncodeJson, DecodeJson\n\n" ++
  "/-- A counter to 4 (bounded model: `add1`/`add2` only). -/\n" ++
  "@[leanto_machine] def counter : Machine Nat In where\n" ++
  "  init := 0\n" ++
  "  step s i := match i with\n" ++
  "    | .add1 => if s < 4 then some (s + 1) else none\n" ++
  "    | .add2 => if s + 2 ≤ 4 then some (s + 2) else none\n" ++
  "  inputs := [.add1, .add2]\n" ++
  "  invariants := [⟨\"atMostFour\", fun s => s ≤ 4⟩]\n" ++
  "  settled s := s == 4\n\n" ++
  "end " ++ ns ++ "\n"

/-- The `[[lean_lib]]` stanza covering a model's modules. A glob, not a
`roots` list: a module added later beside the model (`Machine.lean`,
`Internal.lean`, a subfolder) is then built and importable without
editing the lakefile, where a roots list naming only Api/Spec/Proof
leaves `lake build <Model>.Machine` an unknown target. -/
def lakeStanza (model : String) (_modules : List String) : String :=
  "[[lean_lib]]\nname = \"" ++ model ++ "\"\nglobs = [\"" ++ model ++ ".+\"]\n"

end Leanto.ModelFiles
