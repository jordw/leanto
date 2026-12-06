---
section: Added
---
- Ruby, Python and Java: consuming entry points, as TypeScript and Go have
  (`step_consume` in Ruby and Python, `stepConsume` in Java), for each
  `@[leanto]` function that would update an argument's arrays in place if
  it owned them: a host loop `s = step_consume(s, e)` is O(1) per event
  where `step` copies (samples/Java FRICTION #5, samples/Ruby #1,
  samples/Python). Ruby checks the promise in a development build
  (`LEANTO_DEV=1` or `Leanto::Rt.dev_checks = true`: `Leanto::Rt::ConsumedError`);
  a frozen Ruby array, a Python tuple or a Java list that is not
  `Rt.Owned` (`List.of`) passed to one is copied once, at its first
  update, never changed. Python's consuming functions return their arrays
  as `rt.Held` lists, which compare, hash, order and concatenate as the
  tuples they stand for. docs/guide.md, "Driving a state machine from host
  code", now covers every language, and says why Rust needs none.
