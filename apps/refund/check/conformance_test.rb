# The generated Ruby against Lean's own runs (vectors/refund.json): fed the
# same responses, the generated workflow takes the same steps, and the
# generated workflow_trace of the run is the trace Lean writes, byte for byte.
#
# The expected text is Lean's raw line, byte for byte (as the Go, Java and
# Rust checks compare it): never a re-encoding of the parsed value, which
# would hide a byte difference in key order, escape style or number form.
# Each field's raw bytes are read from the line without parsing them;
# the input and response spans are handed to the generated decoders as text.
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

  def ok(result)
    assert_instance_of W::Except::Ok, result
    result.a
  end

  def test_vectors
    assert_operator LINES.length, :>, 40
    LINES.each_with_index do |line, i|
      assert line.end_with?("}"), "vector #{i} is not one trace on one line"
      run = W.workflow_start(ok(W.decode_refund_request(field(line, "input"))))
      elements(field(line, "steps")).each do |e|
        raw = field(e, "response")
        break if raw == "null"

        assert_instance_of W::Step::Await, run.step, "vector #{i}"
        run = W.workflow_next(run, ok(W.decode_response(raw)))
      end
      assert_equal line, W.workflow_trace(run), "vector #{i}"
    end
  end

  # Was "resume before start is an error": a run only comes from
  # workflow_start now. What is left to check is a run that is done.
  def test_response_to_a_done_run
    run = W.workflow_start(W::RefundRequest.new("re_1", "pay_1", 0, "x"))
    assert_instance_of W::Step::Done, run.step
    assert_equal run, W.workflow_next(run, W::Response::Notified.new)
  end
end
