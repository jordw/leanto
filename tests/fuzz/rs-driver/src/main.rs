// Differential fuzz driver (Rust): see driver.mts for the protocol.
use pricing::tests::fixtures::small::fixtures::pricing as pricing_mod;
use std::str::FromStr;

fn nat(s: &str) -> pricing::rt::Nat { pricing::rt::Nat::from_str(s).unwrap() }
fn int(s: &str) -> pricing::rt::Int { pricing::rt::Int::from_str(s).unwrap() }
// Host twins (Leanto/Frontend/HostTwin.lean): allocate takes and returns a
// Vec<Nat> where Lean has a list; instalments returns a Vec<Int>.
fn nat_vec(xs: &[serde_json::Value]) -> Vec<pricing::rt::Nat> {
    xs.iter().map(|x| nat(x.as_str().unwrap())).collect()
}
fn enc_nat_vec(l: &[pricing::rt::Nat]) -> Vec<String> {
    l.iter().map(|x| x.to_string()).collect()
}
fn enc_int_vec(l: &[pricing::rt::Int]) -> Vec<String> {
    l.iter().map(|x| x.to_string()).collect()
}
fn bnat(s: &str) -> billing::rt::Nat { billing::rt::Nat::from_str(s).unwrap() }

fn main() {
    let text = std::fs::read_to_string(&std::env::args().nth(1).unwrap()).unwrap();
    let (mut bad, mut n) = (0, 0);
    for line in text.lines() {
        if line.trim().is_empty() { continue; }
        let c: serde_json::Value = serde_json::from_str(line).unwrap();
        let f = c["fn"].as_str().unwrap();
        let a = &c["args"];
        let got: serde_json::Value = match f {
            "basisPoints" => pricing_mod::basis_points(&nat(a[0].as_str().unwrap()), &nat(a[1].as_str().unwrap())).to_string().into(),
            "allocate" => serde_json::to_value(enc_nat_vec(&pricing_mod::allocate(&nat(a[0].as_str().unwrap()), nat_vec(a[1].as_array().unwrap())))).unwrap(),
            "instalments" => serde_json::to_value(enc_int_vec(&pricing_mod::instalments(&int(a[0].as_str().unwrap()), nat(a[1].as_str().unwrap())))).unwrap(),
            "isLeap" => billing::billing::is_leap(&bnat(a[0].as_str().unwrap())).into(),
            "daysInMonth" => billing::billing::days_in_month(&bnat(a[0].as_str().unwrap()), &bnat(a[1].as_str().unwrap())).to_string().into(),
            "parseDigits" => match billing::billing::parse_digits(a[0].as_str().unwrap()) {
                Some(v) => v.to_string().into(),
                None => serde_json::Value::Null,
            },
            _ => continue,
        };
        n += 1;
        if got != c["want"] {
            bad += 1;
            if bad <= 5 { println!("DIFF {} got {} Lean {}", f, got, c["want"]); }
        }
    }
    println!("fuzz-rs: {} of {} agree with Lean", n - bad, n);
    if bad > 0 { std::process::exit(1); }
}
