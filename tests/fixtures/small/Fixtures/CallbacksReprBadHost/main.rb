require_relative "tests/fixtures/small/fixtures/callbacks_repr"

C = Tests::Fixtures::Small::Fixtures::CallbacksRepr

# A host that returns a value outside the callback's type. Generated code must stop with an error; returning is the bug.
def bad(name)
  r = yield
  puts "WRONG #{name}: returned #{r.class} #{r.inspect}"
rescue StandardError, ScriptError
  puts "ok #{name}: error"
end

bad("u8 256") { C.via_u8(->(_x) { 256 }, 0) }
bad("u8 negative") { C.via_u8(->(_x) { -1 }, 0) }
bad("u8 a float") { C.via_u8(->(_x) { 1.0 }, 0) }
bad("u16 65536") { C.via_u16(->(_x) { 65_536 }, 0) }
bad("u16 negative") { C.via_u16(->(_x) { -1 }, 0) }
bad("u32 2^32") { C.via_u32(->(_x) { 4_294_967_296 }, 0) }
bad("u32 negative") { C.via_u32(->(_x) { -1 }, 0) }
bad("u64 2^64") { C.via_u64(->(_x) { 2**64 }, 0) }
bad("u64 negative") { C.via_u64(->(_x) { -1 }, 0) }
bad("u64 nil") { C.via_u64(->(_x) { nil }, 0) }
bad("int a float") { C.via_int(->(_x) { 1.0 }, 0) }
bad("char a lone surrogate") { C.via_char(->(_x) { 0xD800 }, 97) }
bad("char beyond Unicode") { C.via_char(->(_x) { 0x110000 }, 97) }
bad("char negative") { C.via_char(->(_x) { -1 }, 97) }
bad("char a string") { C.via_char(->(_x) { "a" }, 97) }
bad("string invalid UTF-8") { C.via_str(->(_x) { "\xff" }, "") }
bad("string a binary string") { C.via_str(->(_x) { "a".b }, "") }
bad("string a lone surrogate (UTF-8 bytes)") { C.via_str(->(_x) { "\xED\xA0\x80" }, "") }
