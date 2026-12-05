import Leanto.Explore.Core
import Leanto.Explore.Spec
import Leanto.Explore.Attr
import Leanto.Explore.Cli

/-!
# The explorer: bounded exhaustive exploration of your own models

Write a `Leanto.Explore.Spec` (initial states, enabled actions, step,
properties), tag it `@[leanto_explore]`, and run
`lake exe leanto explore <Module> [<model>] [check]`. See
`Leanto.Explore.Spec` for the API, `Leanto.Explore.Core` for the search.
-/
