import Leanto import Leanto.Backend.Paths

/-! Two Lean modules whose names differ only in case or underscores get one
generated file (Leanto/Backend/Paths.lean, audit/rs R6): `leanto gen`
rejects them before writing anything. bin/test runs `leanto gen` on
`Fixtures.ModuleClash.Root` (which imports `Fixtures.ModuleClash.HttpServer`
and `Fixtures.ModuleClash.Http_Server`) for every target and snapshots the
errors in tests/errors/ModuleClash.txt. Names that differ only in case cannot
both be files in this repository (macOS checkouts would merge them), so the
checks below cover them on module names alone. -/

namespace Fixtures.ModuleClash

open Leanto.Backend.Paths in
/-- What `leanto gen` says for two modules, in every target. -/
def clashes (a b : Lean.Name) : List String :=
  ["ts", "rb", "py", "go", "java", "rs"].map fun l =>
    s!"{l}: {(moduleClash l #[a, b]).getD "ok"}"

/--
info: ts: modules `Probe.Mods.HTTPServer` and `Probe.Mods.HttpServer` in generated TypeScript map to `Probe/Mods/HTTPServer.ts` and `Probe/Mods/HttpServer.ts`, one file on case-insensitive file systems (macOS, Windows); rename one of them
rb: modules `Probe.Mods.HTTPServer` and `Probe.Mods.HttpServer` in generated Ruby both map to `probe/mods/http_server.rb`: their names differ only in case or underscores, which generated file names do not keep apart; rename one of them
py: modules `Probe.Mods.HTTPServer` and `Probe.Mods.HttpServer` in generated Python both map to `probe/mods/http_server.py`: their names differ only in case or underscores, which generated file names do not keep apart; rename one of them
go: modules `Probe.Mods.HTTPServer` and `Probe.Mods.HttpServer` in generated Go both map to `probe/mods/httpserver/httpserver.go`: their names differ only in case or underscores, which generated file names do not keep apart; rename one of them
java: modules `Probe.Mods.HTTPServer` and `Probe.Mods.HttpServer` in generated Java map to `probe/mods/HTTPServer.java` and `probe/mods/HttpServer.java`, one file on case-insensitive file systems (macOS, Windows); rename one of them
rs: modules `Probe.Mods.HTTPServer` and `Probe.Mods.HttpServer` in generated Rust both map to `src/probe/mods/http_server.rs`: their names differ only in case or underscores, which generated file names do not keep apart; rename one of them
-/
#guard_msgs in
#eval (clashes `Probe.Mods.HTTPServer `Probe.Mods.HttpServer).forM IO.println

/--
info: ts: ok
rb: modules `Probe.Mods.HttpServer` and `Probe.Mods.Http_Server` in generated Ruby both map to `probe/mods/http_server.rb`: their names differ only in case or underscores, which generated file names do not keep apart; rename one of them
py: modules `Probe.Mods.HttpServer` and `Probe.Mods.Http_Server` in generated Python both map to `probe/mods/http_server.py`: their names differ only in case or underscores, which generated file names do not keep apart; rename one of them
go: ok
java: ok
rs: modules `Probe.Mods.HttpServer` and `Probe.Mods.Http_Server` in generated Rust both map to `src/probe/mods/http_server.rs`: their names differ only in case or underscores, which generated file names do not keep apart; rename one of them
-/
#guard_msgs in
#eval (clashes `Probe.Mods.HttpServer `Probe.Mods.Http_Server).forM IO.println

-- Java puts a one-component module in a package of its own name
/--
info: ts: ok
rb: ok
py: ok
go: ok
java: modules `Probe` and `Probe.Probe` in generated Java both map to `probe/Probe.java`; rename one of them
rs: ok
-/
#guard_msgs in
#eval (clashes `Probe `Probe.Probe).forM IO.println

open Leanto.Backend.Paths in
/--
info: in generated Ruby, `runtime.rb` is written twice: by module `Runtime` and by leanto itself; rename the module
-/
#guard_msgs in
#eval IO.println <| (fileClash "rb" #[`Runtime] #["runtime.rb", "runtime.rb"]).getD "ok"

end Fixtures.ModuleClash
