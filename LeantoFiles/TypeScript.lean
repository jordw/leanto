/-! The runtime of TypeScript, as text (Leanto/Backend/TypeScript/): what `leanto gen` writes and what its proofs read. See lakefile.toml. -/
namespace LeantoFiles.TypeScript
def rt : String := include_str "../Leanto/Backend/TypeScript/rt.ts"
end LeantoFiles.TypeScript
