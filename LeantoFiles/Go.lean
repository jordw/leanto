/-! The runtime of Go, as text (Leanto/Backend/Go/): what `leanto gen` writes and what its proofs read. See lakefile.toml. -/
namespace LeantoFiles.Go
def num : String := include_str "../Leanto/Backend/Go/rt/num.go"
def rt : String := include_str "../Leanto/Backend/Go/rt/rt.go"
def chars : String := include_str "../Leanto/Backend/Go/rt/chars.go"
end LeantoFiles.Go
