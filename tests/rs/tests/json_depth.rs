//! Deeply nested JSON given to a decoder (audit R2): a value or an error,
//! never a stack overflow (which aborts the process: no `catch_unwind` can
//! stop it). Parsing and decoding nest on the heap, not the host's stack, so
//! run on a thread with a small stack (256 KiB), smaller than any thread
//! pool's.

use fixtures::fixtures::trees::{Expr, expr_codec};
use fixtures::rt::{self, Int, Rec};

fn on_small_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(256 * 1024).spawn(f).unwrap().join().unwrap();
}

#[test]
fn deep_input_is_rejected() {
    on_small_stack(|| {
        let n = 1_000_000;
        for (text, msg) in [
            (format!("{}{}", "[".repeat(n), "]".repeat(n)), "expected an Expr"),
            ("{\"a\":".repeat(n) + "1" + &"}".repeat(n), "expected a constructor of Expr"),
            ("[".repeat(n), "not JSON: unexpected end"),
        ] {
            let e = expr_codec().decode(&text).unwrap_err();
            assert!(e.path.starts_with('$'), "{e}");
            assert!(e.message.contains(msg), "{e}");
        }
        // JSON nests as deep as its length allows
        let deep = format!("{}{}", "[".repeat(n), "]".repeat(n));
        assert!(rt::parse_json(&deep).is_ok());
    });
}

#[test]
fn recursive_values_round_trip() {
    // an `Expr` nested 100,000 deep encodes, and decodes back to itself, on
    // the small stack too
    on_small_stack(|| {
        let mut e = Expr::Lit { n: Int::from(1) };
        for i in 0..100_000 {
            e = Expr::Add { a: Rec::new(e), b: Rec::new(Expr::Lit { n: Int::from(i) }) };
        }
        let text = expr_codec().encode(&e);
        assert!(expr_codec().decode(&text) == Ok(e));
    });
}
