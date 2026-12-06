# frozen_string_literal: true

# Map versions (PMap) that host code keeps while it goes on updating the map
# (v0.4 plan item 13; TS audit #5). An update leaves the old version a note to
# undo it, and the line is cut every 2n + 16 notes, so a kept version costs
# O(n), not O(later updates) (memory: tests/perf/versions). Every kept version
# must still read its own entries: tests/vectors/mapversions.json, computed by
# Lean (tests/vectors/MapVersions.lean).
require "json"
require "minitest/autorun"
require_relative "gen/runtime"

class MapVersionsTest < Minitest::Test
  RT = Leanto::Rt
  V = JSON.parse(File.read(File.join(__dir__, "../vectors/mapversions.json")))

  def entries(m) = m.to_a.sort.map { |k, v| [k.to_s, v.to_s] }

  def apply(m, (k, v)) = v.nil? ? RT.map_erase(m, Integer(k)) : RT.map_insert(m, Integer(k), Integer(v))

  def versions
    m = RT.map_empty
    V["ops"].map { |o| m = apply(m, o) }
  end

  def test_every_kept_version_reads_its_entries
    vs = versions
    want = V["versions"]
    # newest first, then oldest first: both orders rebuild through notes
    half = vs.size / 2
    (vs.size - 1).downto(half) { |i| assert_equal want[i], entries(vs[i]), "version #{i}" }
    (0...half).each { |i| assert_equal want[i], entries(vs[i]), "version #{i}" }
  end

  def test_an_old_version_updates_after_the_newest_moved_on
    vs = versions
    V["branches"].each do |b|
      i = Integer(b["i"])
      assert_equal b["entries"], entries(RT.map_insert(vs[i], 99, i)), "version #{i} with 99"
    end
  end

  def test_a_kept_version_after_many_updates
    bump = ->(m, k) { RT.map_insert(m, k, RT.map_get_d(m, k, 0) + 1) }
    kept = (0...10).reduce(RT.map_empty, &bump)
    m = kept
    Integer(V["bump"]["bumps"]).times { |i| m = bump.(m, i % 10) }
    assert_equal V["bump"]["final"], entries(m)
    assert_equal V["bump"]["kept"], entries(kept)
  end
end
