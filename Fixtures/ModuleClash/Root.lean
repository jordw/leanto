import Fixtures.ModuleClash.HttpServer
import Fixtures.ModuleClash.Http_Server

/-! `leanto gen Fixtures.ModuleClash.Root` must fail in Ruby, Python and Rust
(both modules are `http_server`) and succeed in TypeScript, Go and Java
(Fixtures/ModuleClash.lean, tests/errors/ModuleClash.txt). -/

namespace Fixtures.ModuleClash.Root
@[leanto] def ports : List Nat :=
  [Fixtures.ModuleClash.HttpServer.port, Fixtures.ModuleClash.Http_Server.port]
end Fixtures.ModuleClash.Root
