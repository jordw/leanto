require_relative "tests/fixtures/small/fixtures/models/a/api"
require_relative "tests/fixtures/small/fixtures/models/b/api"

if __FILE__ == $PROGRAM_NAME
  # One Decision type, from B's API, passed into A's API.
  d = Tests::Fixtures::Small::Fixtures::Models::B::Api::Decision.new(7, [1, 2, 3])
  puts Tests::Fixtures::Small::Fixtures::Models::A::Api.score(d)
  puts Tests::Fixtures::Small::Fixtures::Models::B::Api.total(d)
  puts Tests::Fixtures::Small::Fixtures::Models::A::Api.bumped(d).amount
end
