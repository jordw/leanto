# frozen_string_literal: true

# Shared by the generated check scripts (tests/rb/host/run.sh): `chk`
# compares a generated function's result with the value Lean computed (the
# `expected` argument, rendered by Shelf/Rb.lean). Any mismatch fails the run.
$fails = 0
$count = 0
def chk(label, call, expected)
  $count += 1
  got = begin
    call.()
  rescue StandardError => e
    "#{e.class}: #{e.message[0, 200]}"
  end
  return if got == expected && got.class == expected.class

  $fails += 1
  warn "MISMATCH #{label}: ruby=#{got.inspect[0, 300]} lean=#{expected.inspect[0, 300]}"
end

# `call` must raise `cls` (a value Lean has no counterpart for: a host error).
def raises(label, cls, call)
  $count += 1
  call.()
  $fails += 1
  warn "MISMATCH #{label}: no #{cls} raised"
rescue cls
  nil
rescue StandardError => e
  $fails += 1
  warn "MISMATCH #{label}: #{e.class} raised, not #{cls}: #{e.message[0, 200]}"
end

at_exit do
  puts "#{$count} checks, #{$fails} mismatches"
  exit!(1) unless $fails.zero?
end
