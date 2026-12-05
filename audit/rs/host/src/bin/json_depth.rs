//! Untrusted JSON at the host boundary: `from_json` on deeply nested input.
//! The parser (rt.rs `JsonParser::value`) recurses once per `[`/`{`, so the
//! process aborts with a stack overflow, before any type checking: any
//! generated type's `from_json` (here `Chain`, from Probe/Deep.lean) does.
//! `json_depth <depth> [thread]`: with `thread`, decode on a spawned thread
//! (2 MiB stack by default, as in most thread pools and async runtimes).
use deep::probe::deep::Chain;

fn decode(depth: usize) {
    // not even a Chain: an array nested `depth` deep
    let text = format!("{}{}", "[".repeat(depth), "]".repeat(depth));
    println!("decoding {} bytes of nested arrays...", text.len());
    match Chain::from_json(&text) {
        Ok(_) => println!("decoded"),
        Err(e) => println!("rejected: {e}"),
    }
}

fn main() {
    let depth: usize = std::env::args().nth(1).map_or(1_000_000, |s| s.parse().unwrap());
    if std::env::args().nth(2).as_deref() == Some("thread") {
        std::thread::spawn(move || decode(depth)).join().unwrap();
    } else {
        decode(depth);
    }
}
