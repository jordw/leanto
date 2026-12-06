---
section: Added
---
- Ruby: docs/ruby.md, the Ruby counterpart of docs/typescript.md and
  docs/go.md: layout, types at the boundary, `PMap`, errors, driving a
  state machine, the JSON format (enums are `:over_capacity` in Ruby and
  Lean's `"overCapacity"` in JSON), RuboCop and Steep setup, and lint
  status (samples/Ruby #2, #9).
- Ruby: `leanto gen --to rb` writes `.rubocop.yml` at the root of the
  generated tree (`DisabledByDefault: true`, `TargetRubyVersion: 3.2`), so
  RuboCop run from the host project reports nothing in generated code
  (was about 800 offenses on samples/Ruby). Steep: ignore the tree and use
  its signatures (`signature "sig", "lib/logic/sig"`, `ignore "lib/logic"`;
  docs/ruby.md). A private helper whose snake-case name another function
  has is numbered (`…_loop2`) instead of keeping Lean's camelCase spelling
  (samples/Ruby #6, #12).
