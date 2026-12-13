//! The Rust runtime's Nat53/Int53 arithmetic, verified with Kani (tests/kani/README.md).
//!
//! `rt` is runtime/rs/rt.rs itself, included by path: the harnesses check the
//! functions the runtime ships, not copies of them. It is a module of its own so
//! that the proofs see only its public items (the ones generated code calls).

#[allow(dead_code, unused_imports, clippy::all)]
#[path = "../../../runtime/rs/rt.rs"]
pub mod rt;

#[cfg(kani)]
mod proofs;
