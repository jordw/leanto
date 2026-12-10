# frozen_string_literal: true
# The corpus Ruby harness (corpus/harness/rb.rb) against a generated file
# shaped like the hard corpus's: a type's nested module (Config_Line) is
# closed before the entry functions defined on the outer module (Config).
# The harness must call the outer module, not the closed inner one.
require "json"
require "open3"
require "tmpdir"

GEN = <<~RUBY
  # frozen_string_literal: true
  module CorpusHard
    module Text
      module Config
        module_function
        module Config_Line
          def self.line_key(l)
            l
          end
        end

        # Lean: `Config.problems` (CorpusHard/Text/Config.lean:10)
        def problems(xs)
          xs.length
        end
      end
    end
  end
RUBY

Dir.mktmpdir do |d|
  gen = File.join(d, "config.rb")
  job = File.join(d, "job.json")
  File.write(gen, GEN)
  File.write(job, JSON.generate({
    "fn" => "Config.problems",
    "params" => [{ "k" => "list", "of" => "string" }],
    "ret" => "nat",
    "cases" => [
      { "args" => [["a", "b"]], "result" => "2" },
      { "args" => [[["a"]]], "result" => "1" },
    ],
  }))
  root = File.expand_path("../..", __dir__)
  out, err, st = Open3.capture3("ruby", File.join(root, "corpus/harness/rb.rb"), gen, job)
  abort "harness failed: #{out} #{err}" unless st.success?
  got = JSON.parse(out.lines.last)
  want = [{ "got" => "2" }, { "got" => "1" }]
  abort "harness answered #{got.inspect}, want #{want.inspect}" unless got == want
  puts "corpus rb harness: nested closed module is not picked for the entry"
end
