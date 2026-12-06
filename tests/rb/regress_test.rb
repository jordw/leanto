# frozen_string_literal: true

# Regressions found by the VERINA corpus and by code reviews
# (Fixtures/Regress.lean): what a host sees beyond the results, which
# Fixtures/Replay/Regress.lean checks in every language (replay_test.rb).
require "minitest/autorun"
require "open3"
require "rbconfig"
require_relative "gen/fixtures/regress"

class RegressTest < Minitest::Test
  R = Fixtures::Regress

  # lean_lib.rb (`module Fixtures::LeanLib`) loads even when a module
  # `Fixtures::LeanLib::Data` exists first: it writes `::Data.define`
  def test_data_define_with_a_data_module_loaded_first
    lean = File.expand_path("gen/fixtures/lean_lib.rb", __dir__)
    script = "module Fixtures; module LeanLib; module Data; end; end; end; require #{lean.dump}; " \
             "print Fixtures::LeanLib::BEq.new(beq: ->(a, b) { a == b }).beq.(1, 1)"
    out, err, status = Open3.capture3(RbConfig.ruby, "-w", "-e", script)
    assert status.success?, err
    assert_equal "true", out
  end

  def test_bang_accessors_print_leans_panic_message
    assert_output(nil, "PANIC at List.get!Internal Init.GetElem:333:18: invalid index\nError: index out of bounds\nPANIC at Array.eraseIdx! Init.Data.Array.Basic:1874:47: invalid index\nError: index out of bounds\n") do
      R.bang_list([1, 2], 5)
      R.bang_arr([1, 2], 5)
      R.erase_bang([1, 2], 5)
      R.set_bang([1, 2], 5)
    end
    assert_output(nil, "") do
      R.bang_list([1, 2], 1)
      R.bang_arr([1, 2], 0)
      R.erase_bang([1, 2], 0)
      R.set_bang([1, 2], 1)
    end
  end
end
