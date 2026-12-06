# frozen_string_literal: true

# Arrays held in HashMap values (Fixtures/MapValues.lean): host code steps
# a map of rooms one event at a time and keeps what each call hands out (a
# room's old log, the old map); every value must stay as Lean says while
# later calls run (tests/vectors/MapValues.lean).
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/map_values"

class MapValuesTest < Minitest::Test
  MV = Fixtures::MapValues

  def dump_j(d) = d.map { |k, xs| [k.to_s, xs.map(&:to_s)] }

  def test_rooms_in_a_map_stepped_from_host_code_are_leans
    JSON.parse(File.read(File.join(__dir__, "../vectors/mapvalues.json"))).each do |c|
      at = c["events"].to_s
      evs = c["events"].map { |e| MV.mk_ev(*e.map { Integer(_1, 10) }) }
      s = MV.init
      evs.each { |e| s = MV.step(s, e) }
      assert_equal c["rooms"], dump_j(MV.dump(s)), at
      assert_equal c["n"], s.n.to_s, at
      assert_equal c["rooms"], dump_j(MV.dump(MV.run(MV.init, evs))), at
      p = MV.init
      q = MV.init
      peeks = []
      keeps = []
      c["events"].select { _1[0] == "0" }.each do |e|
        k = Integer(e[1], 10)
        x = Integer(e[3], 10)
        p, l = MV.book_peek(p, k, x)
        peeks << l
        q, m = MV.book_keep(q, k, x)
        keeps << m
      end
      assert_equal c["peek"], dump_j(MV.dump(p)), at
      assert_equal c["peeks"], peeks.map { |l| l.map(&:to_s) }, at
      assert_equal c["keep"], dump_j(MV.dump(q)), at
      assert_equal c["keeps"], keeps.map { |m| dump_j(MV.dump_map(m)) }, at
    end
  end
end
