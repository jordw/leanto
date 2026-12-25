import Leanto.Cli.Gen.Rust

/-! The name of a Rust crate, by the parts of its module's name (tests/fixtures/small/Fixtures/CrateName-check.sh checks gen's). -/
open Leanto.Cli.Gen

#guard crateName ["foo", "api"] == "foo"
#guard crateName ["company", "billing", "api"] == "billing"
#guard crateName ["api"] == "api"
#guard crateName ["foo", "apis"] == "apis"
#guard crateName ["api", "types"] == "types"
#guard crateName ["foo"] == "foo"
-- Rust's own crates, and those that the code needs
#guard crateName ["foo", "std", "api"] == "api" && crateName ["foo", "core"] == "core_model"
#guard !crateNameOk "std" && !crateNameOk "num-bigint" && !crateNameOk "num_traits"
-- what the printer keeps from variables is not all Rust's
#guard crateNameOk "rt" && crateNameOk "union" && crateNameOk "api"
#guard !crateNameOk "crate" && !crateNameOk "Self" && !crateNameOk "_" && !crateNameOk ""
