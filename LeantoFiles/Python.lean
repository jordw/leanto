/-! The runtime of Python, as text (Leanto/Backend/Python/): what `leanto gen` writes and what its proofs read. See lakefile.toml. -/
namespace LeantoFiles.Python
def rt : String := include_str "../Leanto/Backend/Python/rt.py"
end LeantoFiles.Python
