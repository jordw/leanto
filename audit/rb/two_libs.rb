# frozen_string_literal: true

# Repro: two independently generated libraries (audit/rb/gen: Lean lib
# `Probe`; audit/rb/gen-other: Lean lib `Other`) loaded into one process. Each
# ships its own runtime.rb defining ::Leanto::Rt and its own lean.rb defining
# ::Lean; the second load reassigns the constants, so values the first
# runtime made are no longer instances of `Leanto::Rt::Ok`/`Some`.
require_relative "gen-other/other"
early = Other.parse("42") # a Leanto::Rt::Ok of the first runtime
early_some = Other.deep(0)
puts "before: is_ok(early) = #{Other.is_ok(early)}"
require_relative "gen/probe/consts" # loads gen/runtime.rb and gen/lean.rb
puts "after:  is_ok(early) = #{Other.is_ok(early)}  (Lean: true)"
puts "after:  Other.parse(\"42\") == early: #{Other.parse('42') == early}  (Lean: true)"
codec = Leanto::Rt.except_codec(Leanto::Rt.string_codec, Leanto::Rt.nat_codec)
puts "after:  except codec encodes early as #{codec.encode(early)}  (Lean: {\"ok\":\"42\"})"
puts "after:  boxed option codec: #{Leanto::Rt.boxed_option_codec(Leanto::Rt.option_codec(Leanto::Rt.nat_codec)).encode(early_some)} (Lean: {\"some\":null})"
