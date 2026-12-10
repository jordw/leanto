---
section: Fixed
---
- The TypeScript, Ruby and Python refund conformance checks now compare a
  recorder's trace with Lean's raw trace line byte for byte, as the Go, Java
  and Rust checks already did, instead of comparing with a re-encoding of
  the parsed JSON (which hid key-order, escape-style and number-form
  differences). A new `Fixtures.Recorder` workflow (escaped strings,
  `Int`/`Float` values, `Option` and `Unit` responses) is replayed through
  every language's generated recorder against Lean's traces
  (`tests/vectors/recorder.json`).
