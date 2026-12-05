# frozen_string_literal: true

# Host strings that are not UTF-8 (ASCII-8BIT from File.binread, sockets,
# Net::HTTP bodies; ISO-8859-1 from legacy sources) reach generated code
# unchecked: Lean's String is always UTF-8, Ruby's comparisons and lengths
# depend on the encoding tag.
require_relative "gen/probe/str"
require_relative "gen/probe/host"
S = Probe::Str
def show(label)
  puts "#{label}: => #{yield.inspect}"
rescue StandardError => e
  puts "#{label}: #{e.class}: #{e.message}"
end
bin = "café".b # the same bytes, tagged binary
show("eq(\"café\", \"café\".b)       (Lean: true)") { S.eq("café", bin) }
show("len(\"café\".b)              (Lean: 4)") { S.len(bin) }
show("drop(\"café\".b, 3)          (Lean: \"é\")") { S.drop(bin, 3) }
show("lt(\"café\".b, \"cafz\")       (Lean: false)") { S.lt(bin, "cafz") }
show("append_str(\"café\".b, 1)    (Lean: \"caféx\")") { Probe::Host.append_str(bin, 1) }
show("push(\"café\".b, \"é\")        (Lean: \"caféé\")") { S.push(bin, "é") }
latin = "caf\xE9".dup.force_encoding("ISO-8859-1")
show("len(ISO-8859-1 \"café\")     (Lean: 4)") { S.len(latin) }
show("eq(ISO-8859-1 \"café\", \"café\") (Lean: true)") { S.eq(latin, "café") }
