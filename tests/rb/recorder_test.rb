# frozen_string_literal: true

# Fixtures.Recorder (Fixtures/Recorder.lean): the generated trace recorders
# against Lean's own traces (tests/vectors/recorder.json, from
# tests/vectors/Recorder.lean): fed Lean's input and responses, each recorder
# must write Lean's raw line, byte for byte -- escapes (quote, backslash,
# newline, tab, U+0001, non-BMP), Int/Float values, and the boxed Option/Unit
# responses included. The expected text is the raw line Lean wrote, never a
# re-encoding of the parsed value.
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/recorder"
require_relative "gen/fixtures/lean_lib"

class RecorderTest < Minitest::Test
  R = Fixtures::Recorder
  Step = Fixtures::LeanLib::Leanto_Step
  TEXT = File.read(File.join(__dir__, "../vectors/recorder.json"))
  TRACES = TEXT.lines.map(&:chomp).map { |l| l.end_with?(",") ? l[0...-1] : l }.select { |l| l.start_with?("{") }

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
        raise "expected ':' in #{s}" unless s[i] == ":"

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
    raise "no field #{key} in #{s}" unless pair

    pair[1]
  end

  def elements(s)
    members(s).map { |_k, v| v }
  end

  # The response inside Lean's boxing ({"some": ...} for a nullable response).
  def unboxed(raw)
    raw.start_with?("{") ? field(raw, "some") : raw
  end

  def test_recorder_traces_are_leans_byte_for_byte
    assert_equal 6, TRACES.length
    opt = Leanto::Rt.option_codec(Leanto::Rt.string_codec)
    TRACES.each_with_index do |line, i|
      workflow = JSON.parse(field(line, "workflow"))
      steps = elements(field(line, "steps"))
      if workflow == "Fixtures.Recorder.echoWorkflow"
        run = R.echo_workflow_recorder
        step = run.start(R.echo_input_codec.decode_value(JSON.parse(field(line, "input"))))
        steps.each do |e|
          raw = field(e, "response")
          break if raw == "null"

          assert_instance_of Step::Await, step, "trace #{i}"
          step = run.resume(step.state, opt.decode_value(JSON.parse(unboxed(raw))))
        end
        assert_equal line, run.text, "trace #{i}"
      else
        assert_equal "Fixtures.Recorder.tickWorkflow", workflow, "trace #{i}"
        run = R.tick_workflow_recorder
        step = run.start(R.tick_input_codec.decode_value(JSON.parse(field(line, "input"))))
        steps.each do |e|
          raw = field(e, "response")
          break if raw == "null"

          assert_instance_of Step::Await, step, "trace #{i}"
          step = run.resume(step.state, Leanto::Rt.unit_codec.decode_value(JSON.parse(unboxed(raw))))
        end
        assert_equal line, run.text, "trace #{i}"
      end
    end
  end
end
