# Link 1's first half on Examples: `f = f_ir` proved, per function

Branch `proofs-transcription-eq`. `leanto validate --verbose Examples.<M>` for
each module (2 CPUs, 15 GB). A function is counted once (RaftKit's run also
reports the Raft functions it exports, `Node.persistent` and `Node.recover`
among them). "Root cause" follows a refused callee to its own refusal.

| module | proved, start (5a26e059) | proved, now | exported |
|---|---|---|---|
| Cart | 2 | 2 | 2 |
| FeatureFlags | 0 | 3 | 3 |
| Money | 10 | 12 | 14 |
| ORSet | 7 | 7 | 10 |
| Semver | 1 | 1 | 6 |
| Validators | 12 | 24 | 24 |
| Paxos | 4 | 4 | 10 |
| Consent | 5 | 11 | 19 |
| Raft | 10 | 10 | 19 |
| RaftKit | 11 | 11 | 14 |
| **total** | **62 of 121 (51.2%)** | **85 of 121 (70.2%)** | 121 |

## Not proved (now), with the reason

| function | first reason link 1 fails (root cause after →) |
|---|---|
| `Examples.Consent.applyEvidence` | no proof of the transcription by the automation |
| `Examples.Consent.decideConsent` | no proof of the transcription by the automation |
| `Examples.Consent.evidenceSuffices` | no proof of the transcription by the automation |
| `Examples.Consent.isConsentText` | no proof of the transcription by the automation |
| `Examples.Consent.isNegationText` | no proof of the transcription by the automation |
| `Examples.Consent.resume` | no proof of the transcription by the automation |
| `Examples.Consent.stepPhase` | no proof of the transcription by the automation |
| `Examples.Consent.workflow` | no proof of the transcription by the automation |
| `Examples.Money.parse` | not transcribed: callee refused: Examples.Money.parseUnsigned → name _private.Init.Data.List.Impl.0.List.takeWhileTR.go: a private declaration (not printed) |
| `Examples.Money.parseUnsigned` | not transcribed: callee refused: List.takeWhileTR → name _private.Init.Data.List.Impl.0.List.takeWhileTR.go: a private declaration (not printed) |
| `Examples.ORSet.State.elements` | not transcribed: prim map_keys: no Lean function in Lower/Prims.lean |
| `Examples.ORSet.run` | no proof of the transcription by the automation |
| `Examples.ORSet.step` | no proof of the transcription by the automation |
| `Examples.Paxos.Cluster.apply` | no proof of the transcription by the automation |
| `Examples.Paxos.Cluster.init` | no proof of the transcription by the automation |
| `Examples.Paxos.Cluster.run` | no proof of the transcription by the automation |
| `Examples.Paxos.Cluster.tick` | no proof of the transcription by the automation |
| `Examples.Paxos.simulate` | no proof of the transcription by the automation |
| `Examples.Paxos.step` | no proof of the transcription by the automation |
| `Examples.Raft.Cluster.apply` | not transcribed: callee refused: Examples.Raft.step → form var: not transcribed here (a statement before the end of a block) |
| `Examples.Raft.Cluster.heartbeat` | not transcribed: form var: not transcribed here (a statement before the end of a block) |
| `Examples.Raft.Cluster.logMatching` | not transcribed: callee refused: Array.isEqv → signature: 6 explicit and 0 instance Lean arguments, 4 in the IR (erased arguments are not transcribed) |
| `Examples.Raft.Cluster.request` | not transcribed: callee refused: Examples.Raft.Cluster.apply → form var: not transcribed here (a statement before the end of a block) |
| `Examples.Raft.Cluster.run` | not transcribed: callee refused: Examples.Raft.Cluster.tick → form var: not transcribed here (a statement before the end of a block) |
| `Examples.Raft.Cluster.stateMachineSafety` | not transcribed: callee refused: Examples.Raft.isPrefix → signature: 6 explicit and 0 instance Lean arguments, 4 in the IR (erased arguments are not transcribed) |
| `Examples.Raft.Cluster.tick` | not transcribed: callee refused: Examples.Raft.Cluster.heartbeat → form var: not transcribed here (a statement before the end of a block) |
| `Examples.Raft.simulate` | not transcribed: callee refused: Examples.Raft.Cluster.run → form var: not transcribed here (a statement before the end of a block) |
| `Examples.Raft.step` | not transcribed: callee refused: Examples.Raft.onAppendEntries → form var: not transcribed here (a statement before the end of a block) |
| `Examples.RaftKit.Audit.init` | no proof of the transcription by the automation |
| `Examples.RaftKit.Audit.step` | not transcribed: callee refused: Examples.RaftKit.Audit.onStepped → form declare: not transcribed here (in a branch that assigns t) |
| `Examples.RaftKit.audit` | not transcribed: callee refused: Examples.RaftKit.Audit.step → form declare: not transcribed here (in a branch that assigns t) |
| `Examples.Semver.Range.parse` | not transcribed: callee refused: List.mapM._boxed.OptioninstMonadOption → signature: List.mapM._boxed.OptioninstMonadOption is not in the environment |
| `Examples.Semver.Range.test` | no proof of the transcription by the automation |
| `Examples.Semver.Version.compare` | no proof of the transcription by the automation |
| `Examples.Semver.Version.parse` | not transcribed: form return: not transcribed here (in a branch that assigns x) |
| `Examples.Semver.satisfies` | not transcribed: callee refused: Examples.Semver.Range.parse → signature: List.mapM._boxed.OptioninstMonadOption is not in the environment |
