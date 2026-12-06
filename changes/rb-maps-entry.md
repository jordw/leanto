---
section: Changed
---
- Ruby: map reads take no lock (`getD` 1.25x a Hash read, was 3.7x), and a
  frozen map can be shared with a Ractor (`Ractor.make_shareable`; updating
  it copies) (audit/rb #14; tests/rb/host/expect/MapShare.lean).
- Ruby: `leanto gen Billing --to rb` also writes `billing.rb`, which
  requires every generated file (audit/rb #20).
