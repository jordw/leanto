---
section: Breaking
---
- `import Leanto` (the library a host's Lean imports) no longer imports the
  backends (`Leanto.Backend.TS`, `.Ruby`, `.Python`, `.Go`, `.Java`,
  `.Rust`, `.Paths`), so building a host's rules no longer elaborates all
  six. Lean code that calls a backend directly imports it: `import
  Leanto.Backend.Rust`. The `leanto` command line moved from `Main.lean`
  to `Leanto/Cli.lean` (`Main.lean` is now the `leanto` executable's root).
