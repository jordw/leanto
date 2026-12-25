require_relative "tests/fixtures/small/fixtures/nested_types"

N = Tests::Fixtures::Small::Fixtures::NestedTypes

if __FILE__ == $PROGRAM_NAME
  comment = N::Comment.new("a", 3, [N::Comment.new("b", 1, [N::Comment.new("c", 5, [])]), N::Comment.new("d", 4, [])])
  json = N::Json::Obj.new([["a", N::Json::Arr.new([N::Json::Num.new(-1), N::Json::Null.new, N::Json::Bool.new(true)])],
                           ["b", N::Json::Str.new("x")], ["c", N::Json::Obj.new([])]])
  [comment, N.above(2, comment), N.reply(comment, "new")].each { |c| puts "#{N.count(c)} #{N.total(c)}" }
  bin = N.sub(N.sub(N::Folder.new("", nil, ["x"]), "usr"), "bin")
  puts "#{N.path(bin)} #{N.parent_name(bin)} #{bin.files.size}"
  %w[a b zz].each do |k|
    j = N.get(json, k)
    puts j.nil? ? "none" : N.nodes(j)
  end
  puts N.nodes(json)
  inner = N::Expr::Block.new(N::Stmt::Add.new(N::Expr::Lit.new(3), N::Stmt::Done.new))
  puts "#{N.run(N.wrap(5))} #{N.run(N::Expr::Block.new(N::Stmt::Add.new(N::Expr::Lit.new(2), N::Stmt::Add.new(inner, N::Stmt::Done.new))))}"
  rose = N::Rose.new(1, [N::Rose.new(2, [N::Rose.new(3, [])]), N::Rose.new(4, [])])
  puts "#{N.sum(rose)} #{N.first(N::Rose.new("x", [N::Rose.new("y", []), N::Rose.new("z", [])]))} #{N.first(N::Rose.new("x", []))}"
  puts "#{N.same(N.index_of([3, 1, 2, 1]), N.index_of([3, 1, 1, 2]))} #{N.same(N.index_of([3, 1]), N.index_of([1, 3]))}"
  puts N.count((1..200).reduce(comment) { |c, _| N::Comment.new("up", 0, [c]) })
end
