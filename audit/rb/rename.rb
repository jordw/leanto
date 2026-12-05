# frozen_string_literal: true

# Repro: `?`, `!` and `'` all become `_`, and clashes are numbered in
# declaration order. Version 1 of a library (Probe.RenameA) exports Lean
# `get_` as Ruby `get_`; version 2 (Probe.RenameB) adds `get?` above it, which
# takes the Ruby name `get_`, and Lean `get_` becomes `get_2`. Host code
# written against version 1 still runs, now calling a different function.
require_relative "gen/probe/rename_a"
require_relative "gen/probe/rename_b"
puts "v1: get_([5], 3) = #{Probe::RenameA.get_([5], 3).inspect}  (Lean get_ [5] 3 = 2)"
puts "v2: get_([5], 3) = #{Probe::RenameB.get_([5], 3).inspect}  (the same host call now runs Lean get?: none)"
