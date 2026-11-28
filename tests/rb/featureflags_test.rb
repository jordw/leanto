# frozen_string_literal: true

# Feature-flag rollouts (Examples/FeatureFlags.lean; port of
# tests/ts/featureflags.test.ts): every user must land in the same bucket as
# in Lean (tests/vectors/featureflags.json), whatever the ids contain.
require "json"
require "minitest/autorun"
require_relative "gen/examples/feature_flags"

class FeatureFlagsTest < Minitest::Test
  F = Examples::FeatureFlags
  V = JSON.parse(File.read(File.join(__dir__, "../vectors/featureflags.json")))

  def test_generated_rollouts_reproduce_every_lean_bucket
    percents = V["percents"].map { Integer(_1) }
    assert_equal 1326, V["cases"].length
    V["cases"].each do |c|
      actual = {
        "hash" => F.fnv1a("#{c['flag']}:#{c['userId']}".bytes).to_s,
        "bucket" => F.bucket(c["flag"], c["userId"]).to_s,
        "inRollout" => percents.map { F.in_rollout(c["flag"], c["userId"], _1) }
      }
      assert_equal c.slice(*actual.keys), actual, "#{c['flag'].inspect} #{c['userId'].inspect}"
    end
  end
end
