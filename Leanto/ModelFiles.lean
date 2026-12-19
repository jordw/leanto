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

/-- The `[[lean_lib]]` stanza covering a model's modules (in lakefile order:
Api, then the rest sorted). -/
def lakeStanza (model : String) (modules : List String) : String :=
  "[[lean_lib]]\nname = \"" ++ model ++ "\"\nroots = [" ++
    ", ".intercalate (modules.map (fun m => "\"" ++ m ++ "\"")) ++ "]\n"

end Leanto.ModelFiles
