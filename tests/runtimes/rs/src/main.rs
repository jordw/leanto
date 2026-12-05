//! Reads Lean's results (Cases.lean) on stdin and prints them recomputed
//! with two generated crates on one `leanto-rt` (see Cargo.toml).
use examples_cart::examples::cart::{line_item_codec, subtotal};
use examples_cart::rt;
use examples_semver::examples::semver::{satisfies, version_parse, version_to_string};
use std::io::BufRead;

fn main() {
    let codec = rt::list_codec(line_item_codec());
    let mut items = None;
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("stdin");
        let f: Vec<&str> = line.split('\t').collect();
        match f[0] {
            "items" => {
                let decoded = codec.decode(f[1]).expect("items decode");
                println!("items\t{}", codec.encode(&decoded));
                items = Some(decoded);
            }
            "subtotal" => println!("subtotal\t{}", subtotal(items.clone().expect("items first"))),
            "version" => {
                let v = version_parse(f[1].to_string()).expect("a version");
                println!("version\t{}\t{}", f[1], version_to_string(v));
            }
            "satisfies" => {
                let v = version_parse(f[2].to_string()).expect("a version");
                println!("satisfies\t{}\t{}\t{}", f[1], f[2], satisfies(f[1].to_string(), v));
            }
            _ => panic!("unknown line: {line}"),
        }
    }
}
