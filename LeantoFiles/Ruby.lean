/-! The runtime of Ruby, as text (Leanto/Backend/Ruby/): what `leanto gen` writes and what its proofs read. See lakefile.toml. -/
namespace LeantoFiles.Ruby
def rt : String := include_str "../Leanto/Backend/Ruby/rt.rb"
def sig : String := include_str "../Leanto/Backend/Ruby/rt.rbs"
end LeantoFiles.Ruby
