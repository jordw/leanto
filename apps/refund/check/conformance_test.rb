# The generated Ruby against Lean's own runs (vectors/refund.json): fed the
# same responses, the generated workflow takes the same steps, and its
# generated trace recorder writes the trace Lean writes, byte for byte.
#
# The expected text is Lean's raw line, byte for byte (as the Go, Java and
# Rust checks compare it): never a re-encoding of the parsed value, which
# would hide a byte difference in key order, escape style or number form.
# Each field's raw bytes are read from the line without parsing them; only
# the input and response spans are parsed, to decode values through the
# generated codecs.
require "minitest/autorun"
require "json"
require_relative "../gen/rb/refund/workflow"

class ConformanceTest < Minitest::Test
  W = Refund::Workflow
  TEXT = File.read(File.join(__dir__, "../vectors/refund.json"))
  LINES = TEXT.lines.map(&:chomp).map { |l| l.end_with?(",") ? l[0...-1] : l }.select { |l| l.start_with?("{") }

  def skip_ws(s, i)
    i += 1 while i < s.length && " \t\r\n".include?(s[i])
    i
  end

  def string_end(s, i)
    j = i + 1
    j += s[j] == "\\" ? 2 : 1 while s[j] != '"'
    j + 1
  end

  def value_end(s, i)
    return string_end(s, i) if s[i] == '"'

    unless s[i] == "{" || s[i] == "["
      j = i
      j += 1 while j < s.length && !",}] \t\r\n".include?(s[j])
      return j
    end
    depth = 0
    j = i
    while j < s.length
      c = s[j]
      if c == '"'
        j = string_end(s, j)
      else
        depth += 1 if c == "{" || c == "["
        depth -= 1 if c == "}" || c == "]"
        j += 1
        return j if depth.zero?
      end
    end
    j
  end

  # Members of a JSON object/array as [key, raw value] pairs (key "" in an array).
  def members(s)
    obj = s[0] == "{"
    fin = s.length - 1
    out = []
    i = 1
    loop do
      i = skip_ws(s, i)
      break if i >= fin

      key = +""
      if obj
        ke = string_end(s, i)
        key = s[(i + 1)...(ke - 1)]
        i = skip_ws(s, ke)
        raise "expected ':' in #{s[0, 80]}" unless s[i] == ":"

        i = skip_ws(s, i + 1)
      end
      ve = value_end(s, i)
      out << [key, s[i...ve]]
      i = skip_ws(s, ve)
      i += 1 if i < fin && s[i] == ","
    end
    out
  end

  def field(s, key)
    pair = members(s).find { |k, _v| k == key }
    raise "no field #{key} in #{s[0, 80]}" unless pair

    pair[1]
  end

  def elements(s)
    members(s).map { |_k, v| v }
  end

  def test_vectors
    assert_operator LINES.length, :>, 40
    LINES.each_with_index do |line, i|
      assert line.end_with?("}"), "vector #{i} is not one trace on one line"
      run = W.workflow_recorder
      step = run.start(W.refund_request_codec.decode_value(JSON.parse(field(line, "input"))))
      elements(field(line, "steps")).each do |e|
        raw = field(e, "response")
        break if raw == "null"

        step = run.resume(step.state, W.response_codec.decode_value(JSON.parse(raw)))
      end
      assert_equal line, run.text, "vector #{i}"
    end
  end

  def test_resume_before_start
    error = assert_raises(RuntimeError) { W.workflow_recorder.resume(nil, W::Response::Notified.new) }
    assert_match(/resume before start/, error.message)
  end
end
