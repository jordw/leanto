import Probe
open Probe.Json Leanto
deriving instance Leanto.EncodeJson for Kind, Item, Ev
-- Lean handles depth 100,000 for what Ruby fails at a few thousand (audit/rb/depth_limits.rb)
#eval evCount (evDepth 100000)
#eval (encodeJson (evDepth 100000)).length
