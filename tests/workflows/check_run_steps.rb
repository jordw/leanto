# Every workflow step's `run:` script parses as bash (`bash -n`).
# A YAML-valid step can still be broken shell: a plain (unquoted, not `|`)
# scalar folds its continuation lines into one line, which bash then
# rejects only when the step runs, possibly weeks later on a weekly job.
# `${{ ... }}` expressions are replaced by a word before parsing.
# Usage: ruby tests/workflows/check_run_steps.rb .github/workflows/*.yml
require "yaml"
require "open3"

bad = 0
count = 0
ARGV.each do |path|
  doc = YAML.load_file(path)
  (doc["jobs"] || {}).each do |job, spec|
    default_shell = spec.dig("defaults", "run", "shell") || doc.dig("defaults", "run", "shell")
    (spec["steps"] || []).each_with_index do |step, i|
      script = step["run"] or next
      shell = step["shell"] || default_shell || "bash"
      next unless shell.start_with?("bash")
      count += 1
      _out, err, status = Open3.capture3("bash", "-n", stdin_data: script.gsub(/\$\{\{.*?\}\}/m, "X"))
      next if status.success?
      bad += 1
      name = step["name"] || "step #{i + 1}"
      puts "::error file=#{path}::job #{job}, #{name}: run does not parse as bash"
      puts err
    end
  end
end
exit 1 if bad > 0
puts "#{count} run steps parse as bash"
