require_relative "/work/tests/rb/gen/runtime"
Rt = ::Leanto::Rt
def clk = Process.clock_gettime(Process::CLOCK_MONOTONIC)
def us(reps = 50)
  best = nil
  5.times { t = clk; reps.times { yield }; d = (clk - t) * 1e6 / reps; best = d if best.nil? || d < best }
  best
end
n = 16000
r_a = Rt.list_replicate(n, "a"); c = Rt.cons("é", r_a)
s = Rt.string_of_list(c)
q = Rt.list_replicate(n / 4, "a"); qa = Rt.list_append(q, Rt.cons("b", nil))
p = Rt.string_of_list(qa)
rows = {
  "list_replicate(n, a)  [n cells]" => -> { Rt.list_replicate(n, "a") },
  "cons(é, ...)" => -> { Rt.cons("é", r_a) },
  "string_of_list(s cells)  [n+1-cell walk]" => -> { Rt.string_of_list(c) },
  "list_replicate(n/4, a)" => -> { Rt.list_replicate(n / 4, "a") },
  "list_append(q, [b])  [n/4 walk + n/4 cells]" => -> { Rt.list_append(q, Rt.cons("b", nil)) },
  "string_of_list(p cells)" => -> { Rt.string_of_list(qa) },
  "string_find_str + utf8_size + get_d" => -> { Rt.option_get_d(Rt.string_find_str(s, p, 0), Rt.string_utf8_size(s)) },
  "WHOLE (generated sequence)" => -> {
    s6 = Rt.string_of_list(Rt.cons("é", Rt.list_replicate(n, "a")))
    pp = Rt.string_of_list(Rt.list_append(Rt.list_replicate(n / 4, "a"), Rt.cons("b", nil)))
    Rt.option_get_d(Rt.string_find_str(s6, pp, 0), Rt.string_utf8_size(s6)) },
  "main-like: arrays (Array.new + join + byteindex)" => -> {
    s6 = (["é"] + Array.new(n, "a")).join
    pp = (Array.new(n / 4, "a") + ["b"]).join
    i = s6.byteindex(pp, 0); i.nil? ? s6.bytesize : i },
}
rows.each { |l, f| puts "#{l}\t#{us { f.call }.round(1)} us" }
