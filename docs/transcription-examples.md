# Link 1's first half on Examples: `f = f_ir` proved, per function

Branch `proofs-transcription-eq`. `leanto validate --verbose Examples.<M>` for
each module (2 CPUs, 15 GB). A function is counted once (RaftKit's run also
reports the Raft functions it exports, `Node.persistent` and `Node.recover`
among them). "Now" is the branch after merging origin/main 3bd92054.

| module | proved, start (5a26e059) | proved, now | exported |
|---|---|---|---|
| Cart | 2 | 2 | 2 |
| FeatureFlags | 0 | 3 | 3 |
| Money | 10 | 12 | 14 |
| ORSet | 7 | 7 | 10 |
| Semver | 1 | 1 | 6 |
| Validators | 12 | 24 | 24 |
| Paxos | 4 | 4 | 10 |
| Consent | 5 | 19 | 19 |
| Raft | 10 | 10 | 19 |
| RaftKit | 11 | 11 | 14 |
| **total** | **62 of 121 (51.2%)** | **93 of 121 (76.9%)** | 121 |

## Not proved (now), with the first reason link 1 fails

Paxos's six share one root: `pickValue` (not exported), whose `foldl`
lambda the source writes as one `match best, acc` and the transcription as
two nested matches; rewriting does not reach inside the lambda. Raft's
nine come from two roots (`leanto dump-ir --lean Examples.RaftKit`): the
`var`/`loop` form (`Cluster.heartbeat`, and `mergeEntries` under
`onAppendEntries` and `step`: 7) and `Array.isEqv` (erased arguments, under
`logMatching` and `isPrefix`: 2). RaftKit's three: the `declare` form in
`Audit.onStepped` (under `Audit.step`, `audit`), and `Audit.init`'s default
instance.

| function | reason |
|---|---|
| `Examples.Money.parse` | not transcribed: callee refused: Examples.Money.parseUnsigned |
| `Examples.Money.parseUnsigned` | not transcribed: callee refused: List.takeWhileTR |
| `Examples.ORSet.State.elements` | not transcribed: prim map_keys: no Lean function in Lower/Prims.lean |
| `Examples.ORSet.run` | no proof of the transcription by the automation |
| `Examples.ORSet.step` | no proof of the transcription by the automation |
| `Examples.Paxos.Cluster.apply` | no proof of the transcription by the automation |
| `Examples.Paxos.Cluster.init` | no proof of the transcription by the automation |
| `Examples.Paxos.Cluster.run` | no proof of the transcription by the automation |
| `Examples.Paxos.Cluster.tick` | no proof of the transcription by the automation |
| `Examples.Paxos.simulate` | no proof of the transcription by the automation |
| `Examples.Paxos.step` | no proof of the transcription by the automation |
| `Examples.Raft.Cluster.apply` | not transcribed: callee refused: Examples.Raft.step |
| `Examples.Raft.Cluster.heartbeat` | not transcribed: form var: not transcribed here (a statement before the end of a block) |
| `Examples.Raft.Cluster.logMatching` | not transcribed: callee refused: Array.isEqv |
| `Examples.Raft.Cluster.request` | not transcribed: callee refused: Examples.Raft.Cluster.apply |
| `Examples.Raft.Cluster.run` | not transcribed: callee refused: Examples.Raft.Cluster.tick |
| `Examples.Raft.Cluster.stateMachineSafety` | not transcribed: callee refused: Examples.Raft.isPrefix |
| `Examples.Raft.Cluster.tick` | not transcribed: callee refused: Examples.Raft.Cluster.heartbeat |
| `Examples.Raft.simulate` | not transcribed: callee refused: Examples.Raft.Cluster.run |
| `Examples.Raft.step` | not transcribed: callee refused: Examples.Raft.onAppendEntries |
| `Examples.RaftKit.Audit.init` | no proof of the transcription by the automation |
| `Examples.RaftKit.Audit.step` | not transcribed: callee refused: Examples.RaftKit.Audit.onStepped |
| `Examples.RaftKit.audit` | not transcribed: callee refused: Examples.RaftKit.Audit.step |
| `Examples.Semver.Range.parse` | not transcribed: callee refused: List.mapM._boxed.OptioninstMonadOption |
| `Examples.Semver.Range.test` | no proof of the transcription by the automation |
| `Examples.Semver.Version.compare` | no proof of the transcription by the automation |
| `Examples.Semver.Version.parse` | not transcribed: form return: not transcribed here (in a branch that assigns x) |
| `Examples.Semver.satisfies` | not transcribed: callee refused: Examples.Semver.Range.parse |
