import Probe
open Probe.Coll
-- Lean's own panic messages, for comparison with what Ruby prints (stderr)
#eval getBang #["a"] 3
#eval getBangL [[1]] 3
#eval headBang []
#eval optGet none
#eval panicky 9
