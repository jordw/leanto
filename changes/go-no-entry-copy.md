---
section: Breaking
---
- Go: an exported function no longer copies the slices it is passed when
  its result may keep them (it still checks them). The copy cost O(size of
  the argument) on every call, and a state machine driven one event at a
  time from Go was quadratic: the samples/Go room-booking workload (10,000
  events through `Step`) went from 3.4 s and 3.8 GB allocated to about
  1 s and 0.18 GB (docs/findings.md). The result may now share your
  slices (`Wrap(xs)` holds `xs` itself). Migration: don't write to a slice
  after passing it to generated code; where you must, pass a copy
  (`logic.Wrap(slices.Clone(xs))`). Generated code itself never writes a
  slice it did not make, nor past a slice's length (except a consuming
  entry point, `…Consume`).
