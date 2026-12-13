---
section: Added
---
- `leanto gen --validate` (and `leanto validate <Module>`, which prints each
  function's verdict): the doc comment of each exported function says
  `leanto: translation proved (pre-pass IR = source, mechanically checked)`
  when Lean proves its translation equal to a transcription of its plain IR,
  and `leanto: translation tested only (<reason>)` otherwise. The generated
  code is unchanged without the flag (Leanto/Validate.lean, docs/guide.md).
