/-! The runtime of Rust, as text (Leanto/Backend/Rust/): what `leanto gen` writes and what its proofs read. See lakefile.toml. -/
namespace LeantoFiles.Rust
def num : String := include_str "../Leanto/Backend/Rust/num.rs"
def rt : String := include_str "../Leanto/Backend/Rust/rt.rs"
end LeantoFiles.Rust
