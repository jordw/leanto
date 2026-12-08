# The differential fuzzer's Ruby driver (port of tests/ts/fuzz.ts; see
# tests/fuzz/README.md): reads cases (one JSON object per line: id, probe,
# input) from the file named by its argument and prints one result per line:
# the probe's output encoded by the generated codec, `reject` when the input
# does not decode (a DecodeError), or `crash` for anything else. bin/fuzz
# compares the results with Lean's. Not a test file (bin/test loads
# *_test.rb only).
require_relative "gen/fixtures/fuzz"

F = Fixtures::Fuzz
Rt = Leanto::Rt

PROBES = {
  "natProbe" => [F.nat_in_codec, F.method(:nat_probe), F.nat_out_codec],
  "intProbe" => [F.int_in_codec, F.method(:int_probe), F.int_out_codec],
  "uintProbe" => [F.u_in_codec, F.method(:uint_probe), F.u_out_codec],
  "sintProbe" => [F.s_in_codec, F.method(:sint_probe), F.s_out_codec],
  "optProbe" => [F.opt_in_codec, F.method(:opt_probe), F.opt_out_codec],
  "charProbe" => [F.char_in_codec, F.method(:char_probe), F.char_out_codec],
  "strProbe" => [F.str_in_codec, F.method(:str_probe), F.str_out_codec],
  "strsProbe" => [F.op_in_codec, F.method(:strs_probe), F.text_codec],
  "posProbe" => [F.op_in_codec, F.method(:pos_probe), F.text_codec],
  "casesProbe" => [F.op_in_codec, F.method(:cases_probe), F.text_codec],
  "listProbe" => [F.list_in_codec, F.method(:list_probe), F.list_out_codec],
  "mapProbe" => [F.map_in_codec, F.method(:map_probe), F.map_out_codec],
  "aliasProbe" => [F.alias_in_codec, F.method(:alias_probe), F.mach_codec],
  "echoRec" => [F.rec_codec, F.method(:echo_rec), F.rec_codec],
  "echoTree" => [F.tree_in_codec, F.method(:echo_tree), F.tree_in_codec],
  "treeSummary" => [F.tree_in_codec, F.method(:tree_summary), F.tree_stats_codec],
  "floatProbe" => [F.float_in_codec, F.method(:float_probe), F.float_out_codec]
}.freeze

# Error messages may quote invalid UTF-8 (a parser's cut-off excerpt).
def err_text(e) = "#{e.class}: #{e.message}".dup.force_encoding(Encoding::UTF_8).scrub("?")[0, 2000]

def run_case(c)
  probe = PROBES[c.probe]
  return F::FuzzResult.new(id: c.id, kind: "crash", text: "no probe #{c.probe}") unless probe

  in_c, f, out_c = probe
  begin
    x = in_c.decode(c.input)
  rescue Rt::DecodeError => e
    return F::FuzzResult.new(id: c.id, kind: "reject", text: err_text(e))
  rescue Exception => e # rubocop:disable Lint/RescueException -- a SystemStackError is a crash to report
    return F::FuzzResult.new(id: c.id, kind: "crash", text: "decoding: #{err_text(e)}")
  end
  begin
    F::FuzzResult.new(id: c.id, kind: "ok", text: out_c.encode(f.(x)))
  rescue Exception => e # rubocop:disable Lint/RescueException
    F::FuzzResult.new(id: c.id, kind: "crash", text: err_text(e))
  end
end

$stdout.sync = true
File.foreach(ARGV.fetch(0), chomp: true) do |line|
  next if line.empty?

  puts F.fuzz_result_codec.encode(run_case(F.fuzz_case_codec.decode(line)))
end
