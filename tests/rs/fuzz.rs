//! The differential fuzzer's Rust driver (port of tests/ts/fuzz.ts; see
//! tests/fuzz/README.md): reads cases (one JSON object per line: id, probe,
//! input) from the file named by its argument and prints one result per line:
//! the probe's output encoded by the generated codec, `reject` when the input
//! does not decode (an `rt::DecodeError`), or `crash` for anything else (a
//! panic). A stack overflow aborts the process; bin/fuzz charges the case it
//! was running with it and starts the driver again on the rest. Built with
//! `cargo build --bin fuzz`.

use fixtures::fixtures::fuzz as f;
use fixtures::rt::Codec;
use std::io::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};

/// The outcome of decoding a case's input: how to run it, or the result.
type Decoded = Result<Box<dyn FnOnce() -> String>, f::FuzzResult>;

/// A probe: decodes its input; the closure runs it and encodes the output.
type Probe = Box<dyn Fn(&str, &str) -> Decoded>;

fn probe<I: 'static, O: 'static>(cin: Codec<I>, run: fn(I) -> O, cout: Codec<O>) -> Probe {
    let cout = std::rc::Rc::new(cout);
    Box::new(move |id: &str, text: &str| match cin.decode(text) {
        Ok(x) => {
            let cout = cout.clone();
            Ok(Box::new(move || cout.encode(&run(x))) as Box<dyn FnOnce() -> String>)
        }
        Err(e) => Err(result(id, "reject", &e.to_string())),
    })
}

fn result(id: &str, kind: &str, text: &str) -> f::FuzzResult {
    let text: String = text.chars().take(2000).collect();
    f::FuzzResult { id: id.to_string(), kind: kind.to_string(), text }
}

fn panic_text(p: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        format!("panic: {s}")
    } else if let Some(s) = p.downcast_ref::<String>() {
        format!("panic: {s}")
    } else {
        "panic".to_string()
    }
}

fn probes() -> Vec<(&'static str, Probe)> {
    vec![
        ("natProbe", probe(f::nat_in_codec(), f::nat_probe, f::nat_out_codec())),
        ("intProbe", probe(f::int_in_codec(), f::int_probe, f::int_out_codec())),
        ("uintProbe", probe(f::u_in_codec(), f::uint_probe, f::u_out_codec())),
        ("sintProbe", probe(f::s_in_codec(), f::sint_probe, f::s_out_codec())),
        ("optProbe", probe(f::opt_in_codec(), f::opt_probe, f::opt_out_codec())),
        ("charProbe", probe(f::char_in_codec(), f::char_probe, f::char_out_codec())),
        ("strProbe", probe(f::str_in_codec(), f::str_probe, f::str_out_codec())),
        ("strsProbe", probe(f::op_in_codec(), |x| f::strs_probe(&x), f::text_codec())),
        ("posProbe", probe(f::op_in_codec(), |x| f::pos_probe(&x), f::text_codec())),
        ("casesProbe", probe(f::op_in_codec(), f::cases_probe, f::text_codec())),
        ("listProbe", probe(f::list_in_codec(), f::list_probe, f::list_out_codec())),
        ("mapProbe", probe(f::map_in_codec(), f::map_probe, f::map_out_codec())),
        ("aliasProbe", probe(f::alias_in_codec(), f::alias_probe, f::mach_codec())),
        ("echoRec", probe(f::rec_codec(), f::echo_rec, f::rec_codec())),
        ("echoTree", probe(f::tree_in_codec(), f::echo_tree, f::tree_in_codec())),
        ("treeSummary", probe(f::tree_in_codec(), f::tree_summary, f::tree_stats_codec())),
        ("floatProbe", probe(f::float_in_codec(), f::float_probe, f::float_out_codec())),
    ]
}

fn run_case(probes: &[(&'static str, Probe)], c: &f::FuzzCase) -> f::FuzzResult {
    let Some((_, p)) = probes.iter().find(|(name, _)| *name == c.probe) else {
        return result(&c.id, "crash", &format!("no probe {}", c.probe));
    };
    let run = match catch_unwind(AssertUnwindSafe(|| p(&c.id, &c.input))) {
        Ok(Ok(run)) => run,
        Ok(Err(r)) => return r,
        Err(e) => return result(&c.id, "crash", &format!("decoding: {}", panic_text(e.as_ref()))),
    };
    match catch_unwind(AssertUnwindSafe(run)) {
        Ok(text) => f::FuzzResult { id: c.id.clone(), kind: "ok".to_string(), text },
        Err(e) => result(&c.id, "crash", &panic_text(e.as_ref())),
    }
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: fuzz <cases.jsonl>");
    let data = std::fs::read_to_string(path).expect("cases file");
    let probes = probes();
    let case_codec = f::fuzz_case_codec();
    let result_codec = f::fuzz_result_codec();
    let mut out = std::io::stdout().lock();
    for line in data.split('\n').filter(|l| !l.is_empty()) {
        let c = case_codec.decode(line).expect("a case line");
        let r = run_case(&probes, &c);
        // flushed per case, so a stack overflow later leaves every earlier result written
        writeln!(out, "{}", result_codec.encode(&r)).expect("stdout");
        out.flush().expect("stdout");
    }
}
