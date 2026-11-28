# frozen_string_literal: true

# Semantic versioning (Examples/Semver.lean; port of tests/ts/semver.test.ts):
# parsing, precedence and ranges are generated from Lean. Every case must
# match Lean's own result (tests/vectors/semver.json, from
# tests/vectors/Semver.lean).
require "json"
require "minitest/autorun"
require_relative "gen/examples/semver"

class SemverTest < Minitest::Test
  S = Examples::Semver
  V = JSON.parse(File.read(File.join(__dir__, "../vectors/semver.json")))

  def ident(i)
    i.is_a?(S::Ident::Num) ? { "num" => i.n.to_s } : { "alnum" => i.s }
  end

  def json(v)
    { "major" => v.major.to_s, "minor" => v.minor.to_s, "patch" => v.patch.to_s,
      "pre" => v.pre.map { ident(_1) }, "build" => v.build.to_a, "printed" => S.version_to_string(v) }
  end

  def parsed(s)
    v = S.version_parse(s)
    refute_nil v, "#{s} parses"
    v
  end

  def test_parse_and_print
    assert_equal 69, V["parse"].length
    V["parse"].each do |c|
      v = S.version_parse(c["input"])
      expected = c["result"]
      if expected.nil?
        assert_nil v, c["input"].inspect
      else
        assert_equal expected, json(v), c["input"].inspect
      end
    end
  end

  def test_precedence
    assert_equal 1024, V["compare"].length
    V["compare"].each do |c|
      assert_equal c["result"].to_sym, S.version_compare(parsed(c["a"]), parsed(c["b"])), "#{c["a"]} vs #{c["b"]}"
    end
  end

  def test_ranges
    V["ranges"].each do |c|
      assert_equal c["valid"], !S.range_parse(c["range"]).nil?, c["range"].inspect
    end
    assert_equal 999, V["satisfies"].length
    V["satisfies"].each do |c|
      assert_equal c["result"], S.satisfies(c["range"], parsed(c["version"])), "#{c["version"]} in #{c["range"].inspect}"
    end
  end
end
