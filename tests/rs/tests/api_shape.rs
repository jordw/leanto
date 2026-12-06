//! The shape of the generated API (audit/rs R15, R16): Lean docstrings on
//! types, fields and constructors become `///` docs, and a public function
//! that only reads a string takes `&str`.

use fixtures::examples::semver::version_parse;
use fixtures::fixtures::semantics::str_len;
use fixtures::rt::Nat;

/// The generated source of a fixture module.
fn source(path: &str) -> String {
    let p = format!("{}/gen/src/{path}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{p}: {e}"))
}

#[test]
fn lean_docstrings_document_types_fields_and_constructors() {
    // Fixtures/Trees.lean and Examples/Semver.lean
    let trees = source("fixtures/trees.rs");
    assert!(trees.contains("/// The expressions of a small language.\n#[derive("));
    assert!(trees.contains("    /// Run the statements, then evaluate the result.\n    Block {"));
    let semver = source("examples/semver.rs");
    assert!(semver.contains("    /// Build metadata: kept for printing, ignored by precedence.\n    pub build:"));
    assert!(semver.contains("/// A pre-release identifier.\n#[derive("));
}

#[test]
fn read_only_strings_are_borrowed() {
    // no `String` to build: a `&str`, or a `&String`
    let s = String::from("1.2.3");
    assert!(version_parse(&s).is_some());
    assert!(version_parse("1.2").is_none());
    assert_eq!(str_len("héllo"), Nat::from(5u64));
}
