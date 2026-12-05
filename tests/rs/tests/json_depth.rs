//! Deeply nested JSON given to a decoder (audit R2): an error, not a stack
//! overflow (which aborts the process: no `catch_unwind` can stop it). Run on
//! a thread with a small stack (256 KiB), smaller than any thread pool's.

use fixtures::fixtures::trees::{Expr, expr_codec};
use fixtures::rt::{self, Int, MAX_JSON_DEPTH};
use std::sync::Arc;

fn on_small_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(256 * 1024).spawn(f).unwrap().join().unwrap();
}

#[test]
fn deep_input_is_rejected() {
    on_small_stack(|| {
        let n = 1_000_000;
        for text in [
            format!("{}{}", "[".repeat(n), "]".repeat(n)),
            "{\"a\":".repeat(n) + "1" + &"}".repeat(n),
            "[".repeat(n),
        ] {
            let e = expr_codec().decode(&text).unwrap_err();
            assert_eq!(e.path, "$");
            assert!(e.message.contains(&format!("nested more than {MAX_JSON_DEPTH} deep")), "{e}");
        }
        // up to the limit, JSON parses
        let at = format!("{}{}", "[".repeat(MAX_JSON_DEPTH), "]".repeat(MAX_JSON_DEPTH));
        assert!(rt::parse_json(&at).is_ok());
        let over = format!("[{at}]");
        assert!(rt::parse_json(&over).is_err());
    });
}

#[test]
fn recursive_values_below_the_limit() {
    // an `Expr` nested 200 deep is 201 objects deep: it encodes, and decodes
    // back to itself (on a larger stack: the decoders of a recursive type
    // take several frames per level)
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(|| {
            let mut e = Expr::Lit { n: Int::from(1) };
            for i in 0..200 {
                e = Expr::Add { a: Arc::new(e), b: Arc::new(Expr::Lit { n: Int::from(i) }) };
            }
            let text = expr_codec().encode(&e);
            assert_eq!(expr_codec().decode(&text), Ok(e));
        })
        .unwrap()
        .join()
        .unwrap();
}
