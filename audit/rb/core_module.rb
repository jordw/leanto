# frozen_string_literal: true

# Repro: a Lean library whose root module is named like a Ruby core module
# (`Comparable`) reopens that module: `module_function` adds a private
# instance method `cmp` to every Comparable (Integer, String, ...).
require_relative "gen-comparable/comparable"
puts "Comparable.cmp(1, 2) = #{Comparable.cmp(1, 2)}"
puts "1.respond_to?(:cmp, true) = #{1.respond_to?(:cmp, true)}  (false before the require)"
puts "\"a\".send(:cmp, 1, 2) = #{'a'.send(:cmp, 1, 2)}"
