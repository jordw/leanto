%w[g h i].each { |m| require_relative "tests/fixtures/small/fixtures/models/#{m}/api" }
M = Tests::Fixtures::Small::Fixtures::Models

[0, 7, 2**70].each { |n| puts M::G::Api.twice_score(n), M::H::Api.bumped_score(n), M::I::Api.inside(n) }
