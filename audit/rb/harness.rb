# frozen_string_literal: true

# Shared by the generated check scripts (audit/rb/expect/*.rb): `chk` compares
# a generated function's result with the value Lean computed.
$fails = 0
$count = 0
def chk(label, call, expected)
  $count += 1
  got = begin
    call.()
  rescue StandardError, SystemStackError => e
    "#{e.class}: #{e.message[0, 200]}"
  end
  return if got == expected && got.class == expected.class

  $fails += 1
  puts "MISMATCH #{label}: ruby=#{got.inspect[0, 300]} lean=#{expected.inspect[0, 300]}"
end
at_exit { puts "#{$count} checks, #{$fails} mismatches" }
