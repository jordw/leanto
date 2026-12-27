/-! The runtime of Java, as text (Leanto/Backend/Java/): what `leanto gen` writes and what its proofs read. See lakefile.toml. -/
namespace LeantoFiles.Java
def rt : String := include_str "../Leanto/Backend/Java/Rt.java"
end LeantoFiles.Java
