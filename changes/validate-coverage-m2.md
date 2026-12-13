---
section: Added
---
- Translation validation (`leanto validate`, `gen --validate`) proves more functions: field access, structure and inductive construction, `match` on user types, lambdas and function values, calls of helper functions (proved first), arrays, `Except`, char, signed and Float literals, and the List and Array primitives. Over Fixtures, 545 of 957 exported functions are proved (was 277); the new forms are tested in Fixtures/ValidateForms.lean and Fixtures/ValidateMore.lean, with a wrong transcription of each refuted (tests/validate/run.sh).
- Java: an exported function with no public entry (no argument check) now carries its translation label in its doc comment, as the other functions do.
