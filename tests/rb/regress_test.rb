# frozen_string_literal: true

# Regressions found by the VERINA corpus (Fixtures/Regress.lean,
# corpus/REPORT.md; port of tests/ts/regress.test.ts). Expected values are
# Lean's own (`#eval`).
require "minitest/autorun"
require "open3"
require "rbconfig"
require_relative "gen/fixtures/regress"
require_relative "gen/fixtures/regress/child"

class RegressTest < Minitest::Test
  R = Fixtures::Regress

  def pt(x, y) = R::Pt.new(x: x, y: y)

  def test_decidable_is_a_bool
    assert_equal [true, true, false, false], [3, -3, 4, 0].map { R.is_odd(_1) }
    assert_equal [false, true, true], [R.not_below(1, 2), R.not_below(2, 2), R.not_below(3, 2)]
    assert_equal [true, false], [R.differ("a", "b"), R.differ("a", "a")]
    assert_equal [true, true, false, true, false, false], [16, 8, 6, 1, 0, -4].map { R.is_pow2(_1) }
    assert_equal [2, nil, nil], [R.first_odd([2, 4, -3, 5]), R.first_odd([2, 4]), R.first_odd([])]
  end

  def test_eq_on_lists
    assert_equal [true, false, true, false, false],
                 [R.same_list([1, 2], [1, 2]), R.same_list([1, 2], [1, 3]), R.same_list([], []),
                  R.same_list([1], []), R.same_list([1, 2], [1])]
    assert_equal [true, false, false],
                 [R.same_pts([pt(1, -1), pt(2, 2)], [pt(1, -1), pt(2, 2)]),
                  R.same_pts([pt(1, -1)], [pt(1, 1)]), R.same_pts([], [pt(0, 0)])]
    assert_equal [true, false, true],
                 [R.same_nested([[1], [2, 3]], [[1], [2, 3]]), R.same_nested([[1], [2, 3]], [[1], [2]]),
                  R.same_nested([[]], [[]])]
    main = [3, 1, 2, 4]
    assert_equal [true, false, true, true, false, true, false],
                 [R.is_sublist([1, 2], main), R.is_sublist([2, 3], main), R.is_sublist([3, 1], main),
                  R.is_sublist([4], main), R.is_sublist([5], main), R.is_sublist([], []),
                  R.is_sublist([1, 2, 3], [1, 2])]
  end

  # `CountBelow`/`countBelow`, `N`/`n` and `aB`/`a_b` are each one name in
  # snake_case: the exported function and the parameter keep theirs, and
  # `CountBelow` its Lean name
  def test_names_that_collide_in_snake_case
    assert_equal [2, 0, 1], [R.count_below([1, 2, 3, 4, 5], 3), R.count_below([], 10), R.count_below([-1, 0, 1], 0)]
    assert_equal 2, R.CountBelow([1, 2, 3, 4, 5], 3)
    assert_equal [4, 5, 0, 1, 3, 9], [16, 26, 0, 1, 15, 99].map { R.square_root(_1) }
    assert_equal 12, R.case_params(1, 2)
  end

  def test_get_bang_on_arrays_of_arrays
    assert_equal [[1, 2], [9, 4]], R.set_cell([[1, 2], [3, 4]], 1, 0, 9)
    assert_equal [[1, 2], [3, 4]], R.set_cell([[1, 2], [3, 4]], 5, 0, 9)
    assert_equal [4, 0, 0], [R.cell([[1, 2], [3, 4]], 1, 1), R.cell([[1, 2], [3, 4]], 2, 0), R.cell([[1, 2], [3, 4]], 0, 7)]
    assert_equal [[1, -2], [3], []], [0, 1, 2].map { R.row([[1, -2], [3]], _1) }
  end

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

  # Found by a code review; the values are checked by `#guard` in Fixtures/Regress.lean.
  def test_review_findings
    assert_equal [5, -2, 6], [R.neg_neg(5), R.neg_neg(-2), R.neg_neg_lit(2)]
    assert_equal [1, 5, 0, 8], [0, 4, -1, -5].map { R.payload(_1) }
    assert_equal R::Narrow.new(a: 1, b: 2), R.narrow(R::Wide.new(a: 1, b: 2, c: 3))
    assert_equal R::Wide.new(a: 2, b: 2, c: 3), R.bump_a(R::Wide.new(a: 1, b: 2, c: 3))
    assert_equal %w[x1 ?], [R.label_of(R.mk_item("x")), R.label_of(R::Labeled::Blank.new)]
    assert_equal [4, 6, 406, 12], [R.foo?(3), R.foo_(3), R.foo_both(3), R.doubles(1, 2)]
  end

  def test_utf8_bytes_and_uint_width_conversions
    assert_equal [1676, 10, 0], [R.utf8_sum("aé€𝄞"), R.utf8_size("aé€𝄞"), R.utf8_size("")]
    assert_equal [1, 0x2_FFFF_FD03], R.widths(0xFFFF_FF01)
    assert_equal 15_427, R.fold_u16([200, 255, 1])
  end

  def test_review_2026_11_29
    # keys with a derived `BEq`; host-order lists as a haystack
    assert_equal [6, 0, 6], [R.swatches([0, 1, 2, 3, 4, 5, 6, 7]), R.swatches([]), R.dec_keys([0, 1, 2, 3, 4, 5, 6])]
    assert_equal [true, false, true, false],
                 [R.doubled_has([1, 2, 3], 4), R.doubled_has([1, 2, 3], 3), R.big_elem([1, 5], 5), R.big_elem([1, 5], 1)]
  end

  def test_module_under_a_module_with_its_own_file
    assert_equal "p406", Fixtures::Regress::Child.via_parent(3)
  end

  def test_huge_nat_exponents_shifts_indices_and_code_points
    big = 2**64
    assert_equal [1, 0, 1024, 1], [R.pow_e(1, big), R.pow_e(0, big), R.pow_e(2, 10), R.pow_e(0, 0)]
    assert_equal [0, 48, 0, 0, 64], [R.shl_e(0, big), R.shl_e(3, 4), R.shr_e(5, big), R.shr_e(5, 2**31), R.shr_e(2**70, 64)]
    assert_equal [1, 0, 0, 0], [R.lit_pow(1), R.lit_pow(0), R.lit_shl(0), R.lit_shr(2**40)]
    assert_equal [0, 65, 0, 0x10FFFF, 0],
                 [R.char_e(2**32 + 65), R.char_e(65), R.char_e(0xD800), R.char_e(0x10FFFF), R.char_e(big + 0x41)]
    [big, 2**32 + 1].each do |i|
      assert_equal [7, [1, 2, 3], [1, 2, 3], [1, 2, 3], []],
                   [R.list_get_d([1, 2, 3], i), R.list_set([1, 2, 3], i), R.list_erase([1, 2, 3], i),
                    R.list_take([1, 2, 3], i), R.list_drop([1, 2, 3], i)]
      assert_equal [7, [1, 2, 3], [1, 2, 3], [1, 2, 3]],
                   [R.arr_get_d([1, 2, 3], i), R.arr_set([1, 2, 3], i), R.arr_take([1, 2, 3], i), R.arr_modify([1, 2, 3], i)]
    end
    assert_equal [2, [1, 9, 3], [1, 3], [1], [2, 3], [1, 3, 3]],
                 [R.list_get_d([1, 2, 3], 1), R.list_set([1, 2, 3], 1), R.list_erase([1, 2, 3], 1),
                  R.list_take([1, 2, 3], 1), R.list_drop([1, 2, 3], 1), R.arr_modify([1, 2, 3], 1)]
    u = 18446744078004584707
    assert_equal [3, 259, 65_795, 4_295_033_091], [R.u8_e(u), R.u16_e(u), R.u32_e(u), R.u64_e(u)]
  end

  def test_function_of_seven_arguments
    assert_equal 49, R.sum7(2)
  end

  def test_builtin_constructors_as_functions
    assert_equal [[[0], [0, 1]], [[1, 2], [1, 3]], [1, 5]], [R.cons_all([[], [1]]), R.pair_all([2, 3]), R.succ_all([0, 4])]
  end

  def test_bang_accessors_print_leans_panic_message
    assert_output(nil, "PANIC at List.get!Internal Init.GetElem:333:18: invalid index\nError: index out of bounds\nPANIC at Array.eraseIdx! Init.Data.Array.Basic:1874:47: invalid index\nError: index out of bounds\n") do
      assert_equal [0, 0, [], [1, 2]],
                   [R.bang_list([1, 2], 5), R.bang_arr([1, 2], 5), R.erase_bang([1, 2], 5), R.set_bang([1, 2], 5)]
    end
    assert_output(nil, "") do
      assert_equal [2, 1, [2], [1, 9]],
                   [R.bang_list([1, 2], 1), R.bang_arr([1, 2], 0), R.erase_bang([1, 2], 0), R.set_bang([1, 2], 1)]
    end
  end

  def test_types_and_constructors_whose_names_collide
    assert_equal 36, R.collide_all(2)
  end

  def test_and_inside_a_lambda_argument_append_in_a_do_block
    assert_equal [false, true], [R.live_tag([["a", 1], ["b", 2]], [["a", 1]], "a"), R.live_tag([["a", 1], ["a", 2]], [["a", 1]], "a")]
    assert_equal [1, 2, 3], R.append_loop([[1], [], [2, 3]])
  end
end
