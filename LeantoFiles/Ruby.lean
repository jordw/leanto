/-! The signatures of Ruby's runtime (Leanto/Backend/Ruby/rt.rbs), which `leanto gen` writes. See lakefile.toml. -/
namespace LeantoFiles.Ruby
def sig : String := include_str "../Leanto/Backend/Ruby/rt.rbs"
end LeantoFiles.Ruby
