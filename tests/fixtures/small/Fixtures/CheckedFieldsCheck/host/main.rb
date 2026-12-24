require_relative "tests/fixtures/small/fixtures/checked_fields"

F = Tests::Fixtures::Small::Fixtures::CheckedFields

def refused(what)
  yield
rescue ArgumentError, TypeError
  nil
else
  abort "not refused: #{what}"
end

if __FILE__ == $PROGRAM_NAME
  puts "#{F.total(F::Order.new([1000, 500], ["a"]))} #{F.total(F::Order.new([], []))}"
  puts "#{F.size(F::Action::Pay.new([1, 2]))} #{F.size(F::Action::Log.new([3, 4]))} #{F.size(F::Action::Stop.new)} " \
       "#{F.paid([F::Action::Pay.new([1, 2]), F::Action::Stop.new, F::Action::Log.new([5])])}"
  grid = F::Grid.new([1, 2, 3], 4)
  puts "#{F.step(grid).at} #{F.steps(grid, 1000).at} #{F.sum(grid)} #{F.sum(F.steps(grid, 10))}"
  add = F::Event::Add.new([1, 2], [7])
  puts "#{F.weigh(add)} #{F.weigh(F.next_(add))} #{F.weigh(F.next_(F::Event::Rows.new([[5, 6], []])))} #{F.weigh(F.next_(F::Event::Grid.new(grid)))}"
  puts F.weigh_all([F::Event::None.new, F::Event::Grid.new(grid), F::Event::Rows.new([[], [1]]), F::Event::Add.new([9], [])])
  puts "#{F.score(F::Board.new([grid, F.step(grid)], [1, 1], [3, [8]], grid))} #{F.score(F::Board.new([], nil, [0, []], nil))}"
  puts "#{F.count(F::Box.new(1, [2, 3]))} #{F.letters(F::Box.new("abc", ["d"]))}"
  puts "#{F.weigh_crate(F::Crate::Full.new([1, 2], "abc"))} #{F.weigh_crate(F::Crate::Lists.new([4, 5]))} #{F.weigh_crate(F::Crate::Empty.new)} #{F.turn(F::Tray.new([7, 8], 1)).turn}"
  puts F.weight(F.flip(F::Rope::Node.new(F::Rope::Leaf.new([1, 2]), F::Rope::Leaf.new([]))))

  [-1, 1.0, nil, "1", true].each do |bad|
    at = "with #{bad.inspect}"
    xs = [1, bad, 2]
    refused("Order.items #{at}") { F::Order.new(xs, []) }
    refused("Action.Pay #{at}") { F::Action::Pay.new(xs) }
    refused("Action.Log #{at}") { F::Action::Log.new(xs) }
    refused("Grid #{at}: step") { F.step(F::Grid.new(xs, 0)) }
    refused("Grid #{at}: sum") { F.sum(F::Grid.new(xs, 0)) }
    refused("Event.Add.codes #{at}") { F.weigh(F::Event::Add.new(xs, [])) }
    refused("Event.Add.more #{at}") { F.next_(F::Event::Add.new([], xs)) }
    refused("Event.Rows #{at}") { F.weigh(F::Event::Rows.new([[], xs])) }
    refused("Event.Grid #{at}") { F.weigh(F::Event::Grid.new(F::Grid.new(xs, 0))) }
    refused("an array of Event #{at}") { F.weigh_all([F::Event::None.new, F::Event::Add.new(xs, [])]) }
    refused("Board.grids #{at}") { F.score(F::Board.new([F::Grid.new(xs, 0)], nil, [0, []], nil)) }
    refused("Board.best #{at}") { F.score(F::Board.new([], xs, [0, []], nil)) }
    refused("Board.pair #{at}") { F.score(F::Board.new([], nil, [0, xs], nil)) }
    refused("Board.last #{at}") { F.score(F::Board.new([], nil, [0, []], F::Grid.new(xs, 0))) }
    refused("Box.many #{at}") { F.count(F::Box.new(1, xs)) }
    refused("Box.value #{at}") { F.count(F::Box.new(bad, [])) }
    refused("Crate.Full #{at}") { F.weigh_crate(F::Crate::Full.new(xs, "")) }
    refused("Crate.Lists #{at}") { F.weigh_crate(F::Crate::Lists.new(xs)) }
    refused("Tray #{at}") { F.turn(F::Tray.new(xs, 0)) }
    refused("Rope #{at}") { F.weight(F::Rope::Leaf.new(xs)) }
  end
  refused("Order.notes") { F::Order.new([], [1]) }
  refused("Box of strings") { F.letters(F::Box.new("a", [1])) }
end
