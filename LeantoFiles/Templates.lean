/-!
# What `leanto init` writes, as text

Lake knows that the modules of LeantoFiles are made of the files they include (`needs`, lakefile.toml), so a change to a file alone builds
again what uses it. Nothing else in leanto may include a file.
-/
namespace LeantoFiles

def tLibs : String := include_str "../templates/lakefile-libs.toml"
def tGitignore : String := include_str "../templates/gitignore"
def tRoot : String := include_str "../templates/Root.lean"
def tSpecs : String := include_str "../templates/Specs.lean"
def tProofs : String := include_str "../templates/Proofs.lean"
def tWorkflow : String := include_str "../templates/logic.yml"
def tBinLogic : String := include_str "../templates/bin-logic"
def tBootstrap : String := include_str "../templates/bootstrap.sh"
def tAgents : String := include_str "../templates/agents.md"
def tAgentsModels : String := include_str "../templates/agents-models.md"
def tModelApi : String := include_str "../templates/ModelApi.lean"
def tModelSpec : String := include_str "../templates/ModelSpec.lean"
def tModelProof : String := include_str "../templates/ModelProof.lean"
def tLeantoToml : String := include_str "../templates/leanto.toml"
def tBinLogicModels : String := include_str "../templates/bin-logic-models"
def tTsconfig : String := include_str "../templates/tsconfig.json"
def tProposalsReadme : String := include_str "../templates/proposals-readme.md"
/-- The skill for a project with models, from its one canonical source in this repository
(`skills/leanto/`): embedded, so packaged binaries and Lake
dependencies install the version that ships with the compiler. -/
def tSkill : String := include_str "../skills/leanto/SKILL.md"
/-- Beside it: the Lean that translates and that can be proved. -/
def tSkillLean : String := include_str "../skills/leanto/lean.md"
/-- The skill for a project from before models (`Specs/`, `Proofs/`, `proposals/`). -/
def tSkillSpecs : String := include_str "../templates/skill-specs.md"

end LeantoFiles
