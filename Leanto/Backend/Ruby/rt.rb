# frozen_string_literal: true

# What generated Ruby calls. `rbop` (Leanto/Backend/Ruby/RbOps.lean) says what each function
# does, and is proved equal to the operation of Leanto/Core/Core.lean.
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
      # Checks: each returns `x`, or raises. `place` is what `x` was given for.

      def nat(x, place) = x.is_a?(::Integer) && x >= 0 ? x : refuse(x, "an Integer, not negative", place)
      def int(x, place) = x.is_a?(::Integer) ? x : refuse(x, "an Integer", place)
      def bool(x, place) = x == true || x == false ? x : refuse(x, "true or false", place)
      def is(x, type, place) = x.is_a?(type) ? x : refuse(x, type, place)
      def optional(x, type, place) = x.nil? || x.is_a?(type) ? x : refuse(x, "#{type} or nil", place)
      def one_of(x, names, place) = names.include?(x) ? x : refuse(x, "one of #{names.map(&:inspect).join(", ")}", place)

      def unsigned(x, bits, place)
        x.is_a?(::Integer) && x >= 0 && x.bit_length <= bits ? x : refuse(x, "an Integer of #{bits} bits, not negative", place)
      end

      def char(x, place)
        x.is_a?(::Integer) && x >= 0 && char_of_nat(x) == x ? x : refuse(x, "a character's number", place)
      end

      def string(x, place)
        return x if x.is_a?(::String) && (x.encoding == ::Encoding::UTF_8 || x.encoding == ::Encoding::US_ASCII) && x.valid_encoding?

        refuse(x, "a String of UTF-8", place)
      end

      def tuple(x, length, place)
        refuse(x, "an Array of #{length}", place) unless x.is_a?(::Array) && x.length == length
        yield(*x)
        x
      end

      def array_of(x, place, &)
        is(x, ::Array, place).each(&)
        x
      end

      def all(x, type, place)
        return x if x.is_a?(::Array) && x.all?(type)

        array_of(x, place) { |v| is(v, type, place) }
      end

      def nats(x, place)
        return x if x.is_a?(::Array) && x.all?(::Integer) && (x.empty? || x.min >= 0)

        array_of(x, place) { |v| nat(v, place) }
      end

      def list_of(x, place)
        l = x
        until l.nil?
          is(l, Cons, place)
          yield l.head
          l = l.tail
        end
        x
      end

      def refuse(x, want, place)
        raise ::ArgumentError, "#{place}: expected #{want}, got #{x.class}: #{x.inspect[0, 80]}"
      end

      # An argument in the host's form (arrays for lists, the host records)
      # converted by the block, or refused where it has another form.
      def from_host(x, place)
        yield
      rescue ::NoMethodError, ::TypeError
        refuse(x, "a value of the argument's type", place)
      end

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

      # a string and whether it ends, or punctuation, or a run of anything else
      JSON_PIECES = /"([^"\\\x00-\x1f]*(?:\\.[^"\\\x00-\x1f]*)*)("?)|([,:{}\[\]]|[^,:{}\[\]" \n\r\t]+)/m
      JSON_ESCAPE = /\\(?:u([dD][89abAB]\h\h)\\u([dD][c-fC-F]\h\h)|u(\h{4})|(.))/m
      JSON_UNESCAPED = { '"' => '"', "\\" => "\\", "/" => "/", "n" => "\n", "t" => "\t", "r" => "\r", "b" => "\b", "f" => "\f" }.freeze
      JSON_ESCAPED = (0..31).to_h { |c| [c.chr, format("\\u%04x", c)] }
        .merge('"' => '\"', "\\" => "\\\\", "\n" => "\\n", "\t" => "\\t", "\r" => "\\r", "\b" => "\\b", "\f" => "\\f").freeze
      private_constant :JSON_PIECES, :JSON_ESCAPE, :JSON_UNESCAPED, :JSON_ESCAPED

      # The pieces of JSON text (Leanto/Core/JsonText.lean); `["!"]` if a string is malformed.
      def json_tokens(text)
        out = []
        text.scan(JSON_PIECES) do |s, close, piece|
          next out << piece if piece
          s = json_unescape(s) if close != "" && s.include?("\\")
          return list(["!"]) if close == "" || s.nil?
          out << '"' << s
        end
        list(out)
      end

      def json_unescape(s)
        s.gsub(JSON_ESCAPE) do
          if $1 then (0x10000 + (($1.hex - 0xD800) << 10) + $2.hex - 0xDC00).chr("UTF-8")
          elsif $3
            return nil if $3.hex.between?(0xD800, 0xDFFF)
            $3.hex.chr("UTF-8")
          else JSON_UNESCAPED[$4] || (return nil)
          end
        end
      end

      def json_quote(s) = %("#{s.gsub(/["\\\x00-\x1f]/, JSON_ESCAPED)}")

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

      # An array as a list, with each element mapped (boundary conversions).
      def list_map(xs, &f)
        r = nil
        i = xs.length
        r = Cons.new(f.call(xs[i]), r) while (i -= 1) >= 0
        r
      end

      # A list as an array, with each element mapped (boundary conversions).
      def array_map(l, &f)
        r = []
        until l.nil?
          r << f.call(l.head)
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
