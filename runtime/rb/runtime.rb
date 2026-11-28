# frozen_string_literal: true

# leanto runtime for Ruby. Copied next to generated code by `leanto gen`.
#
# Only the operations whose Ruby behaviour differs from Lean's live here
# (plan.md §3.4); everything else prints as a native operator or method.
# Ruby's Integer is arbitrary precision, like Lean's Nat and Int.
module Leanto
  module Rt
    # Lean's `Except ε α`.
    Ok = Data.define(:value)
    Err = Data.define(:error)

    module_function

    # `Nat` subtraction truncates at zero: `3 - 5 = 0`.
    def nat_sub(a, b) = a > b ? a - b : 0

    # `Nat` division by zero is zero (Ruby raises).
    def nat_div(a, b) = b.zero? ? 0 : a / b

    # `Nat` modulo zero is the dividend (Ruby raises).
    def nat_mod(a, b) = b.zero? ? a : a % b

    # `Int` division is Euclidean (`Int.ediv`): the remainder is never
    # negative. Ruby's `/` floors instead. Division by zero is zero.
    def int_div(a, b)
      return 0 if b.zero?

      q = a.div(b) # floors
      a - b * q >= 0 ? q : q + 1 # only when b < 0 is the floored remainder negative
    end

    # `Int` modulo (`Int.emod`): in `[0, |b|)`; modulo zero is the dividend.
    def int_mod(a, b)
      return a if b.zero?

      a % b.abs
    end

    def int_to_nat(a) = a.negative? ? 0 : a

    # `List.filterMap`. Not `Array#filter_map`, which also drops `false`.
    def filter_map(f, xs)
      xs.each_with_object([]) do |x, out|
        y = f.(x)
        out << y unless y.nil?
      end
    end

    # `List.zip` and `List.zipWith` stop at the shorter list (`Array#zip`
    # pads with nil).
    def zip(xs, ys) = xs.take(ys.length).each_with_index.map { |x, i| [x, ys[i]] }

    def zip_with(f, xs, ys) = xs.take(ys.length).each_with_index.map { |x, i| f.(x, ys[i]) }

    # `List.eraseIdx`: out of range leaves the list unchanged.
    def erase_idx(xs, i)
      return xs if i >= xs.length

      xs[0...i] + xs[(i + 1)..]
    end

    def head_d(xs, d) = xs.empty? ? d : xs[0]

    # `xs[i]!`: out of range, Lean panics (a message, then continues) and
    # returns `default`; here it returns `default`.
    def get_bang(inst, xs, i) = i < xs.length ? xs[i] : inst.default

    # `Array.set!`: out of range leaves the array unchanged.
    def array_set(xs, i, v)
      return xs if i >= xs.length

      xs.dup.tap { |out| out[i] = v }
    end

    def option_map(f, o) = o.nil? ? nil : f.(o)

    def get_d(o, d) = o.nil? ? d : o

    # Code that Lean proved unreachable.
    def unreachable = raise("leanto: unreachable code was reached")
  end
end
