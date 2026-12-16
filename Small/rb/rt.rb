# frozen_string_literal: true

# What generated Ruby calls. `rbop` (Small/RbOps.lean) says what each function
# does, and is proved equal to the operation of Small/Core.lean.
module Leanto
  module Rt
    # A value with fields, which never change. Two are equal when their classes and fields are.
    class Record
      def ==(other)
        equal?(other) || (other.instance_of?(self.class) && to_h == other.to_h)
      end
      alias eql? ==

      def hash = [self.class, to_h].hash

      def to_h = instance_variables.to_h { |v| [v.name.delete_prefix("@").to_sym, instance_variable_get(v)] }

      def deconstruct_keys(_names) = to_h

      def inspect = "#<#{self.class.name} #{to_h.map { |k, v| "#{k}=#{v.inspect}" }.join(", ")}>"
      alias to_s inspect
    end

    # A list that is not empty; `nil` is the empty one.
    class Cons
      include Enumerable

      attr_reader :head, :tail

      def initialize(head, tail)
        @head = head
        @tail = tail
      end

      def each
        l = self
        until l.nil?
          yield l.head
          l = l.tail
        end
      end

      def ==(other) = other.is_a?(Cons) && to_a == other.to_a
      alias eql? ==

      def hash = to_a.hash

      def inspect = "#<#{self.class.name} #{to_a.inspect}>"
      alias to_s inspect
    end

    # An optional value that is there, when the value itself can be `nil`.
    class Some < Record
      attr_reader :val

      def initialize(val)
        @val = val
      end
    end

    # A map that is not empty, a balanced tree; `nil` is the empty one.
    class Node < Record
      attr_reader :size, :key, :val, :left, :right

      def initialize(size, key, val, left, right)
        @size = size
        @key = key
        @val = val
        @left = left
        @right = right
      end
    end

    # A set: a map's keys, in order.
    class Set < Record
      attr_reader :tree

      def initialize(tree)
        @tree = tree
      end
    end

    class << self
      def nat_sub(a, b) = a > b ? a - b : 0
      def nat_div(a, b) = b.zero? ? 0 : a / b
      def nat_mod(a, b) = b.zero? ? a : a % b

      # The remainder is never negative. By zero: zero.
      def int_div(a, b)
        return 0 if b.zero?

        q = a.div(b) # floors
        a - b * q >= 0 ? q : q + 1 # only when b < 0 is the floored remainder negative
      end

      # By zero: the dividend.
      def int_mod(a, b)
        return a if b.zero?

        a % b.abs
      end

      def int_to_nat(a) = a.negative? ? 0 : a

      # A string's characters, as numbers.
      def chars(s) = list(s.codepoints)
      def str(l) = array(l).pack("U*")

      # Not a character: the character 0.
      def char_of_nat(n) = n < 0xD800 || (n > 0xDFFF && n <= 0x10FFFF) ? n : 0

      def arr_set(xs, i, x)
        r = xs.dup
        r[i] = x
        r
      end

      # `xs` from `a` up to `b`, as far as it goes.
      def arr_slice(xs, a, b)
        b = xs.length if b > xs.length
        a >= b ? [] : xs[a, b - a]
      end

      # A list as an array.
      def array(l)
        r = []
        until l.nil?
          r << l.head
          l = l.tail
        end
        r
      end

      # An array as a list.
      def list(xs)
        r = nil
        i = xs.length
        r = Cons.new(xs[i], r) while (i -= 1) >= 0
        r
      end

      def reverse(l) = reverse_onto(l, nil)

      # `l` backwards, then `rest`.
      def reverse_onto(l, rest)
        until l.nil?
          rest = Cons.new(l.head, rest)
          l = l.tail
        end
        rest
      end
    end
  end
end
