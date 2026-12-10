import Leanto

/-! A type whose name ends in `_api` beside the type itself: in Rust, `T`'s
API codec function is `t_api_codec`, which is also the canonical codec
function of `T_api` (`leanto gen --to rs --json api` must not emit both
under that name; the build lane checks the generated names for duplicates).
Generated with `--json api` for Rust only (tests/lanes/build.sh). -/

namespace Fixtures.ApiNameClash

@[leanto] structure T where
  a : UInt8
  deriving Repr

@[leanto] structure T_api where
  b : UInt8
  deriving Repr

end Fixtures.ApiNameClash
