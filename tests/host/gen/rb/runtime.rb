# frozen_string_literal: true

# leanto runtime for Ruby. Copied next to generated code by `leanto gen`.
#
# Only the operations whose Ruby behaviour differs from Lean's live here
# (docs/design.md §3.4); everything else prints as a native operator or method.
# Ruby's Integer is arbitrary precision, like Lean's Nat and Int.
module Leanto
  module Rt
    # Lean's `Except ε α`.
    Ok = Data.define(:value)
    Err = Data.define(:error)
    # `some v` of an `Option` whose argument can itself be nil
    # (`Option (Option α)`, `Option Unit`): boxed, so that `some none` is
    # `Some.new(nil)` and `none` is nil. Other `Option`s are not boxed.
    Some = Data.define(:value)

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

    # A `Char` is a string of one code point. `Char.ofNat`: `"\0"` unless `n`
    # is a Unicode scalar value (not a surrogate, at most U+10FFFF).
    def char_of_nat(n) = n < 0xD800 || (n > 0xDFFF && n <= 0x10FFFF) ? n.chr(Encoding::UTF_8) : "\0"

    # `String.splitOn`: an empty separator gives `[s]`; trailing empty parts
    # are kept (`split` with a negative limit, which still maps `""` to `[]`),
    # and the separator is matched literally (`split(" ")` would split on runs
    # of whitespace).
    def string_split_on(s, sep) = sep.empty? || s.empty? ? [s] : s.split(Regexp.new(Regexp.escape(sep)), -1)

    # `panic!`, `get!`, `xs[i]!` out of range: like Lean, print the message
    # and go on with the type's `default`.
    def panic(msg, dflt)
      $stderr.puts(msg)
      dflt
    end

    # `List.foldr f init xs`: from the right, without recursion.
    def list_foldr(f, init, xs) = xs.reverse_each.reduce(init) { |acc, x| f.(x, acc) }

    # `List.mapIdx`/`Array.mapIdx`: `f` gets each element's index.
    def list_map_idx(f, xs) = xs.each_with_index.map { |x, i| f.(i, x) }.freeze

    # `List.zipIdx xs n`: each element with its index plus `n`.
    def list_zip_idx(xs, n) = xs.each_with_index.map { |x, i| [x, i + n].freeze }.freeze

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

    # The primitives on boxed `Option`s (`Some`).
    def option_get_d_boxed(o, d) = o.nil? ? d : o.value

    def option_map_boxed_in(f, o) = o.nil? ? nil : f.(o.value)

    def option_map_boxed_out(f, o) = o.nil? ? nil : Some.new(f.(o))

    def option_map_boxed_both(f, o) = o.nil? ? nil : Some.new(f.(o.value))

    def list_find_boxed(p, xs)
      xs.each { |x| return Some.new(x) if p.(x) }
      nil
    end

    def list_head_boxed(xs) = xs.empty? ? nil : Some.new(xs[0])

    def list_last_boxed(xs) = xs.empty? ? nil : Some.new(xs[-1])

    def list_filter_map_boxed(f, xs)
      xs.each_with_object([]) do |x, out|
        y = f.(x)
        out << y.value unless y.nil?
      end
    end

    # `Std.HashMap` with keys of a builtin type (compared by value). Every
    # update returns a new Hash; the argument is never modified. Operations
    # whose result depends on iteration order are not mapped (Lean's order is
    # its hash order).
    def map_empty = {}.freeze

    def map_insert(m, k, v) = m.merge(k => v).freeze

    def map_insert_if_new(m, k, v) = m.key?(k) ? m : map_insert(m, k, v)

    def map_get(m, k) = m[k]

    def map_get_present(m, k) = m.fetch(k)

    # `m.getD k d`; correct for any value, including nil.
    def map_get_d(m, k, d) = m.key?(k) ? m[k] : d

    def map_contains(m, k) = m.key?(k)

    def map_erase(m, k) = m.key?(k) ? m.except(k).freeze : m

    def map_size(m) = m.size

    def map_is_empty(m) = m.empty?

    # `m.alter k f`, for values that are never nil.
    def map_alter(m, k, f)
      v = f.(m[k])
      v.nil? ? map_erase(m, k) : map_insert(m, k, v)
    end

    # `m[k]?` and `m.alter k f` for values that can be nil.
    def map_get_boxed(m, k) = m.key?(k) ? Some.new(m[k]) : nil

    def map_alter_boxed(m, k, f)
      v = f.(map_get_boxed(m, k))
      v.nil? ? map_erase(m, k) : map_insert(m, k, v.value)
    end

    def map_modify(m, k, f) = m.key?(k) ? map_insert(m, k, f.(m[k])) : m

    # `m₁ ∪ m₂`: on a key in both, the value from `m₂`.
    def map_union(a, b) = b.empty? ? a : a.merge(b).freeze

    # `m₁ ∩ m₂` and `m₁ \ m₂`: the entries of `m₁` whose key is (not) in `m₂`.
    def map_inter(a, b) = a.select { |k, _| b.key?(k) }.freeze

    def map_diff(a, b) = a.reject { |k, _| b.key?(k) }.freeze

    def map_filter(f, m) = m.select { |k, v| f.(k, v) }.freeze

    def map_all(m, f) = m.all? { |k, v| f.(k, v) }

    def map_any(m, f) = m.any? { |k, v| f.(k, v) }

    # `HashMap.ofList`/`insertMany`: on a repeated key, the last value.
    def map_of_list(kvs) = map_insert_many({}, kvs)

    def map_insert_many(m, kvs) = kvs.empty? ? m : m.merge(kvs.to_h).freeze

    # `Std.HashSet α` is a Hash from `α` to nil.
    def set_filter(p, m) = m.select { |k, _| p.(k) }.freeze

    def set_all(m, p) = m.each_key.all? { |k| p.(k) }

    def set_any(m, p) = m.each_key.any? { |k| p.(k) }

    def set_of_list(xs) = set_insert_many({}, xs)

    def set_insert_many(m, xs) = xs.empty? ? m : m.merge(xs.to_h { |x| [x, nil] }).freeze

    def set_eq(a, b) = a.size == b.size && a.each_key.all? { |k| b.key?(k) }

    # The entries in Ruby's order: only used where Lean's order cannot matter.
    def map_keys(m) = m.keys.freeze

    def map_to_list(m) = m.to_a.freeze

    def map_values(m) = m.values.freeze

    # `Array` functions with a `start`/`stop` range: `stop` is clamped to the
    # size, and an empty range does nothing.
    def array_range(xs, start, stop) = start < [stop, xs.length].min ? xs[start...[stop, xs.length].min] : []

    def array_foldl(f, init, xs, start, stop) = array_range(xs, start, stop).reduce(init) { |acc, x| f.(acc, x) }

    def array_any(xs, p, start, stop) = array_range(xs, start, stop).any? { |x| p.(x) }

    def array_all(xs, p, start, stop) = array_range(xs, start, stop).all? { |x| p.(x) }

    def array_filter(p, xs, start, stop) = array_range(xs, start, stop).select { |x| p.(x) }

    def array_extract(xs, start, stop) = array_range(xs, start, stop)

    # `Array.eraseIdx!`: out of range, Lean panics and returns `default` (#[]).
    def array_erase_idx_bang(xs, i) = i < xs.length ? erase_idx(xs, i) : []

    # `Array.modify`: out of range leaves the array unchanged.
    def array_modify(xs, i, f)
      return xs if i >= xs.length

      xs.dup.tap { |out| out[i] = f.(xs[i]) }
    end

    def array_get_d(xs, i, d) = i < xs.length ? xs[i] : d

    # `List.mergeSort`, the same algorithm as Lean's (so the result is the
    # same even when `le` is not a total preorder): split after `(n + 1) / 2`,
    # merge taking from the left when `le x y`. Stable.
    def list_merge_sort(xs, le)
      return xs if xs.length < 2

      mid = (xs.length + 1) / 2
      l = list_merge_sort(xs[0...mid], le)
      r = list_merge_sort(xs[mid..], le)
      out = []
      i = j = 0
      while i < l.length && j < r.length
        if le.(l[i], r[j])
          out << l[i]
          i += 1
        else
          out << r[j]
          j += 1
        end
      end
      out.concat(l[i..]).concat(r[j..])
    end

    # Leanto.Nat53 and Leanto.Int53 (Leanto/Bounded.lean): integers of
    # magnitude at most 2^53 - 1, saturating at the bound as in Lean.
    MAX53 = 9_007_199_254_740_991
    def n53(n) = n > MAX53 ? MAX53 : n
    def i53(n) = n.clamp(-MAX53, MAX53)
    def add_n53(a, b) = [a + b, MAX53].min
    def sub_n53(a, b) = a > b ? a - b : 0
    def mul_n53(a, b) = [a * b, MAX53].min
    def div_n53(a, b) = b.zero? ? 0 : a / b
    def mod_n53(a, b) = b.zero? ? a : a % b
    def add_i53(a, b) = i53(a + b)
    def sub_i53(a, b) = i53(a - b)
    def mul_i53(a, b) = i53(a * b)
    def div_i53(a, b) = i53(int_div(a, b))
    def mod_i53(a, b) = int_mod(a, b)

    # The stacks of a recursive function turned into a loop (leanto's
    # Unrecurse pass): locals of one call, pushed and popped in place.
    def stack_new = []
    def stack_push(s, x) = s.push(x)
    def stack_top(s) = s.last
    def stack_pop(s) = s.tap(&:pop)

    # Code that Lean proved unreachable.
    def unreachable = raise("leanto: unreachable code was reached")
  end
end
