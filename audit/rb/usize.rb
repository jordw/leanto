# frozen_string_literal: true

# Repro: `USize` arithmetic does not wrap. Lower.lean:104 maps `USize.add` to
# `nat_add` (USize is assumed to occur only as an array loop index), but user
# code may declare `USize` values. Lean (64-bit): (2^64 - 1) + 1 = 0.
require_relative "gen/probe/num"
r = Probe::Num.usize_add(2**64 - 1, 1)
puts "usize_add(2**64 - 1, 1) = #{r}  (Lean: 0)"
