# frozen_string_literal: true

# A host program using two separately generated trees (gen/cart:
# Examples.Cart, gen/semver: Examples.Semver; both `leanto gen --to rb
# --runtime package`) and the one runtime gem they require, leanto-runtime,
# installed by Bundler from the repository's tag. Reads Lean's results
# (Cases.lean) on stdin and prints them recomputed.

require_relative "gen/cart/examples/cart"
require_relative "gen/semver/examples/semver"

C = Examples::Cart
S = Examples::Semver
codec = Leanto::Rt.list_codec(C.line_item_codec)
items = nil
$stdin.read.each_line(chomp: true) do |line|
  f = line.split("\t")
  case f[0]
  when "items"
    items = codec.decode(f[1])
    puts "items\t#{codec.encode(items)}"
  when "subtotal" then puts "subtotal\t#{C.subtotal(items)}"
  when "version" then puts "version\t#{f[1]}\t#{S.version_to_string(S.version_parse(f[1]))}"
  when "satisfies" then puts "satisfies\t#{f[1]}\t#{f[2]}\t#{S.satisfies(f[1], S.version_parse(f[2]))}"
  else raise "unknown line: #{line}"
  end
end
