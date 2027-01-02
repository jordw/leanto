import Leanto.Cli.Gen.Files
/-! What a generated file calls that is in those of other models. -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Backend

/-- How a file names what is in those of other models, in the language `code`. `alias`: the import of a model, by the last part of its name; `refer`:
its path, by the module's parts. `whole`: a name there is written with the path, and this after it. -/
def linksOf (code : String) (alias : String → String) (refer : List String → String) (o : Opts) (st : St) (whole : Option String := none) : MetaM Links := do
  let files := (o.deps.map fun d => (d.model, d.module)) ++ (closure o.cross).map (fun b => (b.model, b.module))
  let files := (files.eraseDups.foldl (init := []) fun (out : List (Name × String × String)) (model, dm) =>
    let base := alias ((model.components.map toString).getLastD "B")
    -- (two models can have the same last name)
    let used := out.map (·.2.1)
    let name := ((base :: (List.range (used.length + 1)).map fun i => s!"{base}{i + 2}").find? (!used.contains ·)).getD base
    let at_ := refer (dm.components.map toString)
    if out.any (·.1 == dm) then out else out ++ [(dm, if whole.isSome then at_ else name, at_)])
  let mut fns := []
  for d in o.deps do
    let some (_, g, _) := files.find? (·.1 == d.module) | continue
    for op in d.ops do
      let some f := st.plain.find? op | continue
      let some n := ((closure o.cross).find? (·.module == d.module)).bind fun b => (b.namesIn code).fns.lookup op |
        throwError "{op}: {d.module}'s file has no function for it"
      fns := fns ++ [(f, s!"{g}{whole.getD "."}{n}")]
  let types ← st.omitTypes.filterMapM fun c => do
    let some (_, g, _) := (st.homes.lookup c).bind fun m => files.find? (·.1 == m) | return none
    return some (c, g)
  return { fns, types, imports := files.map (·.2) }

end Leanto.Cli.Gen
