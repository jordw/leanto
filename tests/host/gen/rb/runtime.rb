# frozen_string_literal: true

# leanto runtime for Ruby. Copied next to generated code by `leanto gen`.
#
# Only the operations whose Ruby behaviour differs from Lean's live here
# (docs/design.md §3.4); everything else prints as a native operator or method.
# Ruby's Integer is arbitrary precision, like Lean's Nat and Int.

require "json"

# Every generated library ships this file, and a process may load several
# (two gems, or a gem and an app, each with generated code). The first one
# loaded defines `Leanto::Rt`; a later copy of the same file is skipped. A
# different file (from another leanto version) would replace `Ok`, `Err` and
# `Some` under the values the first one made, so loading it fails instead.
if defined?(Leanto::Rt::SOURCE_HASH)
  return if Leanto::Rt::SOURCE_HASH == File.binread(__FILE__).hash

  raise LoadError, "leanto: #{__FILE__} is a different leanto runtime from the one already loaded " \
                   "(#{Leanto::Rt::SOURCE_PATH}): generate every library loaded together with the same leanto"
end

module Leanto
  module Rt
    # This file, to recognise a copy of it (see above).
    SOURCE_PATH = __FILE__
    SOURCE_HASH = File.binread(__FILE__).hash

    # Lean's `Except ε α`.
    Ok = Data.define(:value)
    Err = Data.define(:error)
    # `some v` of an `Option` whose argument can itself be nil
    # (`Option (Option α)`, `Option Unit`): boxed, so that `some none` is
    # `Some.new(nil)` and `none` is nil. Other `Option`s are not boxed.
    Some = Data.define(:value)

    # One version of a map (docs/design.md §3.4, "Map updates"). The newest
    # version of a line of updates holds the entries in a Hash; an update
    # changes that Hash in place, hands it to the new version and leaves the
    # old version a note of how to undo the change. So a map updated in a
    # loop, through a structure field or across calls costs what Lean's does
    # (Lean updates in place when nothing else holds the map). Reading an
    # older version first gives it its own copy, which is what every update
    # cost before. Iteration runs over a copy. The versions of one line share
    # a lock, so threads may share them as they would any immutable value.
    # A PMap reads like a frozen Hash (`to_h` gives one).
    class PMap
      include Enumerable

      def initialize(data, lock = Mutex.new)
        @data = data
        @succ = nil
        # what to restore, last first, to get this version from `@succ`: a
        # key, whether it was present, and its value then
        @notes = nil
        @lock = lock
      end

      # `m` with the pairs `sets` set and the keys `dels` deleted: in place
      # when `m` is a PMap (which keeps a note to undo it), otherwise on a copy.
      def self.update(m, sets, dels = [])
        return PMap.new(m.to_h.except(*dels).merge!(sets.to_h)) unless m.is_a?(PMap)

        m.send(:update!, sets, dels)
      end

      def [](k) = @lock.synchronize { own[k] }
      # `Hash#fetch`, without copying the entries (the block runs unlocked)
      def fetch(k, *default)
        found = true
        v = @lock.synchronize do
          d = own
          d.key?(k) ? d[k] : (found = false)
        end
        return v if found
        return yield(k) if block_given?
        return default[0] unless default.empty?

        raise KeyError.new("key not found: #{k.inspect}", receiver: self, key: k)
      end

      def key?(k) = @lock.synchronize { own.key?(k) }
      alias include? key?
      alias member? key?
      alias has_key? key?
      def size = @lock.synchronize { own.size }
      alias length size
      def empty? = size.zero?
      def to_h = @lock.synchronize { own.dup }.freeze
      alias to_hash to_h
      def keys = to_h.keys.freeze
      def values = to_h.values.freeze
      def to_a = to_h.to_a.freeze

      def each(&)
        return enum_for(:each) unless block_given?

        to_h.each(&)
        self
      end

      def each_key(&) = to_h.each_key(&)
      def ==(other) = (other.is_a?(PMap) || other.is_a?(Hash)) && to_h == other.to_h
      alias eql? ==
      def hash = to_h.hash
      def inspect = "#<PMap #{to_h.inspect}>"
      alias to_s inspect

      private

      def update!(sets, dels)
        @lock.synchronize do
          d = own
          undo = []
          dels.each { |k| undo << [k, true, d.delete(k)] if d.key?(k) }
          sets.each do |k, v|
            undo << (d.key?(k) ? [k, true, d[k]] : [k, false, nil])
            d[k] = v
          end
          out = PMap.new(d, @lock)
          @data = nil
          @succ = out
          @notes = undo
          out
        end
      end

      protected

      attr_reader :data, :succ, :notes

      # This version's entries, held by it alone (call with the lock held).
      def own
        return @data unless @data.nil?

        undos = []
        v = self
        while v.data.nil?
          undos << v.notes
          v = v.succ
        end
        d = v.data.dup
        undos.reverse_each do |u|
          u.reverse_each { |k, had, x| had ? d[k] = x : d.delete(k) }
        end
        @data = d
        @succ = nil
        @notes = nil
        d
      end
    end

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

    # `List.take`/`drop`: a count past the end (even a bignum, which `Array#take`
    # rejects) takes or drops everything.
    def take(n, xs) = n >= xs.length ? xs : xs.take(n)

    def drop(n, xs) = n >= xs.length ? [] : xs.drop(n)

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

    # String positions (`String.Pos`): UTF-8 byte offsets, as in Lean, and a
    # Ruby string's own bytes (`getbyte`, `byteslice`: O(1) per character).
    # Lean's meaning on any offset: mid-character and past the end too
    # (docs/design.md §3.4).

    # `String.utf8ByteSize`.
    def string_utf8_size(s) = s.bytesize

    # Whether byte `i` (below the size) starts a character.
    def char_start?(s, i) = s.getbyte(i) & 0xC0 != 0x80

    # `String.Pos.Raw.isValid`: the end, or the start of a character.
    def string_is_valid(s, p) = p == s.bytesize || (p < s.bytesize && char_start?(s, p))

    # `String.Pos.Raw.get`: the character starting at byte `p`, else `'A'`.
    def string_get(s, p)
      return "A" if p >= s.bytesize || !char_start?(s, p)
      b = s.getbyte(p)
      s.byteslice(p, b < 0x80 ? 1 : b < 0xE0 ? 2 : b < 0xF0 ? 3 : 4)
    end

    # `String.Pos.Raw.prev`: the start of the character before `p` (of the
    # one `p` is inside), `p - 1` past the end, `0` at `0`.
    def string_prev(s, p)
      return 0 if p.zero?
      return p - 1 if p > s.bytesize
      i = p - 1
      i -= 1 while i.positive? && !char_start?(s, i)
      i
    end

    # `String.Pos.Raw.extract`: the bytes from `b` to `e`; nothing unless `b`
    # starts a character before `e`, and up to the end if `e` is not a
    # position.
    def string_extract(s, b, e)
      n = s.bytesize
      return "" if b >= e || b >= n || !char_start?(s, b)
      e = n unless e < n && char_start?(s, e)
      s.byteslice(b, e - b)
    end

    # The character at byte `i` (a character start below the size).
    def char_at(s, i)
      b = s.getbyte(i)
      s.byteslice(i, b < 0x80 ? 1 : b < 0xE0 ? 2 : b < 0xF0 ? 3 : 4)
    end

    # `find?` and `Pos.find` with a `Char` or a predicate: the first position
    # at or after `q` (a valid one) whose character satisfies `p`.
    def string_find(s, p, q)
      i = q
      while i < s.bytesize
        c = char_at(s, i)
        return i if p.(c)
        i += c.bytesize
      end
      nil
    end

    # `revFind?` and `Pos.revFind?`: the last position before `q` (a valid
    # one) whose character satisfies `p`.
    def string_rev_find(s, p, q)
      i = q
      while i.positive?
        i -= 1
        i -= 1 while i.positive? && !char_start?(s, i)
        return i if p.(char_at(s, i))
      end
      nil
    end

    # `find?` and `Pos.find` with a string: where `pat` first occurs at or
    # after `q` (a valid position; the empty string occurs at `q`).
    def string_find_str(s, pat, q) = s.byteindex(pat, q)

    # `String.contains` with a string pattern (the empty one occurs everywhere).
    def string_contains(s, p) = s.include?(p)

    # `String.replace` with a string pattern: the leftmost non-overlapping
    # occurrences, left to right; an empty pattern matches before every code
    # point and at the end. A block, so that `\\1` in `r` is not a group.
    def string_replace(s, p, r)
      return r + s.each_char.map { |c| c + r }.join if p.empty?

      s.gsub(p) { r }
    end

    # `panic!`, `get!`, `xs[i]!` out of range: like Lean, print the message
    # and go on with the type's `default`.
    def panic(msg, dflt)
      $stderr.puts(msg)
      dflt
    end

    # A `!` accessor (`xs[i]!`, `Array.set!`, …): when `ok` is false (out of
    # range), print Lean's panic message; the value is the accessor's own.
    def panic_unless(ok, msg, val)
      $stderr.puts(msg) unless ok
      val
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

    # Updates of an array that nothing else holds (Leanto/InPlace.lean
    # decides which): in place, returning the array.
    def push_owned(xs, x) = xs << x

    def append_owned(xs, ys) = xs.concat(ys)

    def array_set_owned(xs, i, v)
      xs[i] = v if i < xs.length
      xs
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

    # `Std.HashMap` with keys of a builtin type (compared by value). An
    # update returns a new map and the argument keeps its entries, as in Lean
    # (see `PMap`). Operations whose result depends on iteration order are not
    # mapped (Lean's order is its hash order).
    def map_empty = {}.freeze

    def map_insert(m, k, v) = PMap.update(m, [[k, v]])

    def map_insert_if_new(m, k, v) = m.key?(k) ? m : map_insert(m, k, v)

    def map_get(m, k) = m[k]

    def map_get_present(m, k) = m.fetch(k)

    # `m.getD k d`; correct for any value, including nil.
    def map_get_d(m, k, d) = m.key?(k) ? m[k] : d

    def map_contains(m, k) = m.key?(k)

    def map_erase(m, k) = m.key?(k) ? PMap.update(m, [], [k]) : m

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
    def map_union(a, b) = b.empty? ? a : PMap.update(a, b.to_a)

    # `m₁ ∩ m₂` and `m₁ \ m₂`: the entries of `m₁` whose key is (not) in `m₂`.
    def map_inter(a, b) = PMap.new(a.to_h.select { |k, _| b.key?(k) })

    def map_diff(a, b) = PMap.new(a.to_h.reject { |k, _| b.key?(k) })

    def map_filter(f, m) = PMap.new(m.to_h.select { |k, v| f.(k, v) })

    def map_all(m, f) = m.to_a.all? { |k, v| f.(k, v) }

    def map_any(m, f) = m.to_a.any? { |k, v| f.(k, v) }

    # `HashMap.ofList`/`insertMany`: on a repeated key, the last value.
    def map_of_list(kvs) = map_insert_many({}, kvs)

    def map_insert_many(m, kvs) = kvs.empty? ? m : PMap.update(m, kvs)

    # `Std.HashSet α` is a map from `α` to nil.
    def set_filter(p, m) = PMap.new(m.to_h.select { |k, _| p.(k) })

    def set_all(m, p) = m.keys.all? { |k| p.(k) }

    def set_any(m, p) = m.keys.any? { |k| p.(k) }

    def set_of_list(xs) = set_insert_many({}, xs)

    def set_insert_many(m, xs) = xs.empty? ? m : PMap.update(m, xs.map { |x| [x, nil] })

    def set_eq(a, b) = a.size == b.size && a.keys.all? { |k| b.key?(k) }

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

    # JSON codecs (docs/design.md §3.5): the codecs of the builtin types and
    # the helpers of the generated ones. `Codec#encode` writes what Lean's
    # `Leanto.encodeJson` (and `JSON.stringify`) writes, character for
    # character; decoders validate, and their errors are the TypeScript
    # decoders', word for word.

    # Malformed JSON given to a decoder. `message` is `"<path>: <reason>"`.
    class DecodeError < StandardError
      # JSON path of the malformed value, `$` being the whole document.
      attr_reader :path, :reason

      def initialize(path, reason)
        super("#{path}: #{reason}")
        @path = path
        @reason = reason
      end
    end

    # Encodes values as JSON and decodes them back, validating.
    class Codec
      # Whether the encoding can be `null` (`Unit`, `Option`).
      attr_reader :nullable

      def initialize(enc, dec, nullable: false)
        @enc = enc
        @dec = dec
        @nullable = nullable
        freeze
      end

      # `v` as JSON text.
      # no nesting limit (`JSON`'s default is 100): a deep tree is valid data
      def encode(v) = JSON.generate(@enc.(v), max_nesting: false)

      # `v` as JSON data (Hash, Array, String, …; for `JSON.generate` along
      # with other data).
      def encode_value(v) = @enc.(v)

      # A value from JSON text. Raises `DecodeError` naming the JSON path
      # (`$.items[2].qty`) of the first malformed value.
      def decode(text) = @dec.(Rt.parse_json(text), "$")

      # A value from parsed JSON (`JSON.parse`), `path` being where `j` is.
      def decode_value(j, path = "$") = @dec.(j, path)
    end

    # JSON text, parsed (deeply frozen).
    def parse_json(text)
      JSON.parse(text, freeze: true, max_nesting: false)
    rescue JSON::ParserError => e
      raise DecodeError.new("$", "not JSON: #{e.message}")
    end

    JSON_ESCAPES = { '"' => '\\"', "\\" => "\\\\", "\n" => "\\n", "\r" => "\\r", "\t" => "\\t",
                     "\b" => "\\b", "\f" => "\\f" }.freeze

    # `s` as `JSON.stringify` writes it, cut after `max` UTF-16 units with an
    # ellipsis (a pair cut in half leaves its first surrogate, escaped).
    def js_string(s, max = nil)
      out = +'"'
      units = 0
      s.scrub.each_char do |ch|
        cp = ch.ord
        w = cp > 0xffff ? 2 : 1
        if max && units + w > max
          out << format("\\u%04x", 0xd800 + ((cp - 0x10000) >> 10)) if units < max
          out << "…"
          break
        end
        units += w
        out << (JSON_ESCAPES[ch] || (cp < 0x20 ? format("\\u%04x", cp) : ch))
      end
      out << '"'
    end

    def utf16_length(s) = s.scrub.each_char.sum { |c| c.ord > 0xffff ? 2 : 1 }

    # `x` as JavaScript's `String(x)` writes it.
    def js_number(x)
      return "NaN" if x.is_a?(Float) && x.nan?
      return (x.positive? ? "Infinity" : "-Infinity") if x.abs > Float::MAX
      return "0" if x.zero?

      sign = x.negative? ? "-" : ""
      # the shortest digits that round-trip (as in JS), and the decimal
      # point after `n` of them
      mant, exp = x.to_f.abs.to_s.split("e")
      whole, frac = mant.split(".")
      all = whole + frac.to_s
      digits = all.sub(/\A0+/, "")
      n = whole.length - (all.length - digits.length) + exp.to_i
      digits = digits.sub(/0+\z/, "")
      k = digits.length
      if k <= n && n <= 21
        sign + digits + ("0" * (n - k))
      elsif n.positive? && n <= 21
        "#{sign}#{digits[0, n]}.#{digits[n..]}"
      elsif n > -6 && n <= 0
        "#{sign}0.#{'0' * -n}#{digits}"
      else
        e = n - 1
        "#{sign}#{digits[0]}#{k > 1 ? ".#{digits[1..]}" : ''}e#{e.positive? ? '+' : '-'}#{e.abs}"
      end
    end

    MISSING = Object.new.freeze

    def describe(j)
      case j
      when MISSING then "nothing"
      when Array then "an array"
      when nil then "null"
      when String then "the string #{js_string(j, utf16_length(j) > 40 ? 40 : nil)}"
      when Hash then "an object"
      when true, false then "the boolean #{j}"
      when Integer, Float then "the number #{js_number(j)}"
      else "a Ruby #{j.class}"
      end
    end

    def fail_decode(path, expected, j) = raise(DecodeError.new(path, "expected #{expected}, got #{describe(j)}"))

    # `path` extended by an object key.
    def key_path(path, key) = key.match?(/\A[A-Za-z_$][A-Za-z0-9_$]*\z/) ? "#{path}.#{key}" : "#{path}[#{js_string(key)}]"

    def decode_big(j, path, what, signed)
      re = signed ? /\A(0|-?[1-9][0-9]*)\z/ : /\A(0|[1-9][0-9]*)\z/
      fail_decode(path, "#{what} as a string of decimal digits", j) unless j.is_a?(String) && j.match?(re)
      j.to_i
    end

    SAFE = (2**53) - 1

    # A JSON number that is a safe integer (`Number.isSafeInteger`).
    def decode_53(j, path, what, signed)
      ok = (j.is_a?(Integer) || (j.is_a?(Float) && j.finite? && j == j.floor)) &&
           j.abs <= SAFE && (signed || j >= 0)
      fail_decode(path, what, j) unless ok
      j.to_i
    end

    ENC_BIG = ->(v) { v.to_s }
    ID = ->(v) { v }

    # `Nat`: a string of decimal digits, `"0"` or without leading zeros.
    NAT_CODEC = Codec.new(ENC_BIG, ->(j, path) { decode_big(j, path, "a Nat", false) })
    # `Int`: a string of decimal digits with an optional `-` (never `"-0"`).
    INT_CODEC = Codec.new(ENC_BIG, ->(j, path) { decode_big(j, path, "an Int", true) })
    # `Nat53`: a JSON number.
    N53_CODEC = Codec.new(ID, ->(j, path) { decode_53(j, path, "a Nat53 (a whole number from 0 to 2^53 - 1)", false) })
    # `Int53`: a JSON number.
    I53_CODEC = Codec.new(ID, lambda { |j, path|
      decode_53(j, path, "an Int53 (a whole number of magnitude below 2^53)", true)
    })
    BOOL_CODEC = Codec.new(ID, ->(j, path) { [true, false].include?(j) ? j : fail_decode(path, "a boolean", j) })
    # Lean strings are Unicode scalar values: a lone surrogate is rejected
    # (Ruby has none in valid UTF-8; `JSON.parse` rejects an escaped one).
    STRING_CODEC = Codec.new(ID, lambda { |j, path|
      fail_decode(path, "a string", j) unless j.is_a?(String)
      unless j.valid_encoding? && (j.encoding == Encoding::UTF_8 || j.ascii_only?)
        surrogate = j.b.match?(/\xED[\xA0-\xBF]/n)
        raise DecodeError.new(path, surrogate ? "a string with a lone surrogate is not a Lean String" : "a string that is not UTF-8 is not a Lean String")
      end
      j
    })
    # `Char`: a string of exactly one code point (not a surrogate).
    CHAR_CODEC = Codec.new(ID, lambda { |j, path|
      ok = j.is_a?(String) && j.valid_encoding? && (j.encoding == Encoding::UTF_8 || j.ascii_only?) && j.length == 1
      ok ? j : fail_decode(path, "a Char (a string of one code point)", j)
    })
    # `Unit`: `null`.
    UNIT_CODEC = Codec.new(->(_v) {}, ->(j, path) { j.nil? ? nil : fail_decode(path, "null (Unit)", j) }, nullable: true)

    def nat_codec = NAT_CODEC
    def int_codec = INT_CODEC
    def n53_codec = N53_CODEC
    def i53_codec = I53_CODEC
    def bool_codec = BOOL_CODEC
    def string_codec = STRING_CODEC
    def char_codec = CHAR_CODEC
    def unit_codec = UNIT_CODEC

    UINT_CODECS = [8, 16, 32, 64].to_h do |bits|
      [bits, Codec.new(ENC_BIG, lambda { |j, path|
        n = decode_big(j, path, "a UInt#{bits}", false)
        raise DecodeError.new(path, "#{n} is out of range for UInt#{bits}") if n >> bits != 0

        n
      })]
    end.freeze

    # `UInt8`…`UInt64`, `USize`: like `Nat`, below `2^bits`.
    def uint_codec(bits) = UINT_CODECS.fetch(bits)

    # `List α` / `Array α`: a JSON array.
    def list_codec(a)
      Codec.new(
        ->(v) { v.map { |x| a.encode_value(x) } },
        lambda { |j, path|
          fail_decode(path, "an array", j) unless j.is_a?(Array)
          j.each_with_index.map { |x, i| a.decode_value(x, "#{path}[#{i}]") }.freeze
        }
      )
    end

    # `Option α` for an `α` whose encoding is never `null`: `nil` for `none`,
    # the value for `some`. A nullable `α` takes `boxed_option_codec`.
    def option_codec(a)
      raise ArgumentError, "leanto: option_codec of a nullable codec: use boxed_option_codec" if a.nullable

      Codec.new(
        ->(v) { v.nil? ? nil : a.encode_value(v) },
        ->(j, path) { j.nil? ? nil : a.decode_value(j, path) },
        nullable: true
      )
    end

    # `Option α` for an `α` whose encoding can be `null` (`Option (Option α)`,
    # `Option Unit`), whose values are boxed (`Some`): `null` for `none`,
    # `{"some": v}` for `some v`.
    def boxed_option_codec(a)
      Codec.new(
        ->(v) { v.nil? ? nil : { "some" => a.encode_value(v.value) } },
        lambda { |j, path|
          next nil if j.nil?

          Some.new(decode_field(decode_object(j, path, 'null or {"some": ...}'), path, "some", a))
        },
        nullable: true
      )
    end

    EXCEPT_SHAPE = '{"ok": ...} or {"error": ...}'

    # `Except ε α`: `{"ok": v}` or `{"error": e}`.
    def except_codec(e, a)
      Codec.new(
        ->(v) { v.is_a?(Ok) ? { "ok" => a.encode_value(v.value) } : { "error" => e.encode_value(v.error) } },
        lambda { |j, path|
          o = decode_object(j, path, EXCEPT_SHAPE)
          if o.key?("ok") then Ok.new(a.decode_value(o["ok"], key_path(path, "ok")))
          elsif o.key?("error") then Err.new(e.decode_value(o["error"], key_path(path, "error")))
          else fail_decode(path, EXCEPT_SHAPE, j)
          end
        }
      )
    end

    # `α × β`: a 2-element array.
    def prod_codec(a, b)
      Codec.new(
        ->(v) { [a.encode_value(v[0]), b.encode_value(v[1])] },
        lambda { |j, path|
          fail_decode(path, "a pair (an array of 2 elements)", j) unless j.is_a?(Array) && j.size == 2
          [a.decode_value(j[0], "#{path}[0]"), b.decode_value(j[1], "#{path}[1]")].freeze
        }
      )
    end

    # `Std.HashMap κ ν`: an array of `[key, value]` pairs, sorted by the JSON
    # text of the key in code point order (Lean's iteration order is not
    # reproduced, §3.4). Duplicate keys are rejected.
    def map_codec(k, v)
      Codec.new(
        lambda { |m|
          m.map { |x, y| [k.encode_value(x), v.encode_value(y)] }.sort_by { |e| JSON.generate(e[0], max_nesting: false) }
        },
        lambda { |j, path|
          fail_decode(path, "an array of [key, value] pairs", j) unless j.is_a?(Array)
          out = {}
          j.each_with_index do |e, i|
            p = "#{path}[#{i}]"
            fail_decode(p, "a [key, value] pair", e) unless e.is_a?(Array) && e.size == 2
            out[k.decode_value(e[0], "#{p}[0]")] = v.decode_value(e[1], "#{p}[1]")
          end
          raise DecodeError.new(path, "duplicate key in a map") if out.size != j.size

          out.freeze
        }
      )
    end

    # `Std.HashSet α` (a hash to `nil`): an array of the elements, sorted by
    # their JSON text. Duplicates are rejected.
    def set_codec(k)
      Codec.new(
        ->(m) { m.keys.map { |x| k.encode_value(x) }.sort_by { |e| JSON.generate(e, max_nesting: false) } },
        lambda { |j, path|
          fail_decode(path, "an array (a set)", j) unless j.is_a?(Array)
          out = j.each_with_index.to_h { |x, i| [k.decode_value(x, "#{path}[#{i}]"), nil] }
          raise DecodeError.new(path, "duplicate element in a set") if out.size != j.size

          out.freeze
        }
      )
    end

    def constructors(type, tags) = "a constructor of #{type} (#{tags.map { |t| js_string(t) }.join(', ')})"

    # An enum-like inductive `type`: its constructor names, as strings, for
    # the symbols `table` maps them to.
    def enum_codec(type, table)
      syms = table.invert.freeze
      Codec.new(
        ->(v) { syms.fetch(v) },
        lambda { |j, path|
          table.fetch(j) { fail_decode(path, constructors(type, table.keys), j) }
        }
      )
    end

    # Helpers for the generated codecs of structures and unions.

    # `j` as a JSON object.
    def decode_object(j, path, expected = "an object")
      j.is_a?(Hash) ? j : fail_decode(path, expected, j)
    end

    # Field `key` of object `o` (at `path`), decoded; a missing field is an
    # error. Fields the type does not have are ignored.
    def decode_field(o, path, key, c)
      raise DecodeError.new(path, "missing field \"#{key}\"") unless o.key?(key)

      c.decode_value(o[key], key_path(path, key))
    end

    # The `"tag"` of a union value: one of `tags`.
    def decode_tag(o, path, type, tags)
      t = o.fetch("tag", MISSING)
      tags.include?(t) ? t : fail_decode(key_path(path, "tag"), constructors(type, tags), t)
    end
  end
end
