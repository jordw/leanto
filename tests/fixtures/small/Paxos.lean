import Leanto.Frontend.Translate
import Examples.Paxos
/-! The Paxos protocol, from unmodified source: `step` and everything it calls. -/
open Examples.Paxos
enc_instance Ballot
enc_instance Msg
enc_instance Packet
enc_instance Phase
enc_instance Node
enc_instance Event
#small pickValue
#small Node.init
#small step
#small nextSeed
