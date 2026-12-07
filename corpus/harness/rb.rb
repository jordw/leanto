# Corpus harness for generated Ruby: ruby rb.rb <generated .rb file> <job.json>
# Same protocol as ts.mjs: prints a JSON array, per case {"got": …} or {"error": …}.
require "json"

# the codecs' decode: a NaN is Lean's one canonical NaN (0x7ff8000000000000),
# whatever payload the JSON bits carried (Lean's decoder canonicalises)
def f64_from_bits(s)
  x = [s[2..].to_i(16)].pack("Q>").unpack1("G")
  x.nan? ? [0x7ff8000000000000].pack("Q>").unpack1("G") : x
end

file, job_file = ARGV
job = JSON.parse(File.read(job_file))
src = File.read(file)
lines = src.lines
# find the def after the doc comment `# Lean: `name` (file:line)`
i = lines.index { |l| l =~ /^\s*# Lean: `#{Regexp.escape(job["fn"])}` / }
unless i
  puts JSON.generate({ fatal: "no generated function for #{job["fn"]}" })
  exit 0
end
j = i + 1
j += 1 while lines[j] =~ /^\s*#/
name = lines[j][/def (?:self\.)?([a-z_0-9]+[?!]?)/, 1]
# module nesting before the def
mods = []
lines[0...j].each do |l|
  if (m = l.match(/^(\s*)module ([A-Z]\w*)/))
    depth = m[1].size / 2
    mods = mods[0...depth] + [m[2]]
  end
end
require File.expand_path(file)
mod = mods.reduce(Object) { |o, n| o.const_get(n, false) }

def kind(t) = t.is_a?(String) ? t : t["k"]
def dec(t, j)
  case kind(t)
  when "nat", "int", "uint" then Integer(j, 10)
  when "bool", "string", "char" then j
  when "float" then f64_from_bits(j)
  when "unit" then nil
  when "list", "array" then j.map { |x| dec(t["of"], x) }.freeze
  when "option" then j.nil? ? nil : dec(t["of"], j)
  when "prod" then [dec(t["fst"], j[0]), dec(t["snd"], j[1])].freeze
  else raise "cannot decode #{t.to_json}"
  end
end
def enc(t, v)
  case kind(t)
  when "nat", "int", "uint"
    raise "expected Integer, got #{v.class} #{v.inspect}" unless v.is_a?(Integer)
    v.to_s
  when "bool"
    raise "expected boolean, got #{v.inspect}" unless v == true || v == false
    v
  when "string"
    raise "expected String, got #{v.inspect}" unless v.is_a?(String)
    v
  when "char"
    raise "expected a one-character String, got #{v.inspect}" unless v.is_a?(String) && v.length == 1
    v
  when "unit" then nil
  when "float"
    raise "expected Float, got #{v.inspect}" unless v.is_a?(Float)
    "0x#{[v].pack("G").unpack1("Q>").to_s(16).rjust(16, "0")}"
  when "list", "array" then v.map { |x| enc(t["of"], x) }
  when "option" then v.nil? ? nil : enc(t["of"], v)
  when "prod" then [enc(t["fst"], v[0]), enc(t["snd"], v[1])]
  else raise "cannot encode #{t.to_json}"
  end
end
out = job["cases"].map do |c|
  args = c["args"].each_with_index.map { |a, k| dec(job["params"][k], a) }
  { got: enc(job["ret"], mod.public_send(name, *args)) }
rescue StandardError, SystemStackError => e
  { error: "#{e.class}: #{e.message}"[0, 300] + " | " + (e.backtrace || [])[0, 2].join(" | ") }
end
puts JSON.generate(out)
