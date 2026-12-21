use nested_option::rt::Nat;
use nested_option::tests::fixtures::small::fixtures::nested_option::{code, keep, wrap};

fn show(x: &Option<Option<Nat>>) -> String {
    match x {
        None => "none".to_string(),
        Some(None) => "some none".to_string(),
        Some(Some(n)) => format!("some (some {n})"),
    }
}

fn main() {
    // none, some none, some (some 5): three different values, none of them collapsed
    let inputs: Vec<Option<Option<Nat>>> = vec![None, Some(None), Some(Some(Nat::from(5)))];
    for x in inputs {
        println!("{} {}", code(&x), show(&keep(x.clone())));
    }
    for k in 0..3u64 {
        let s = match wrap(vec!["a".to_string(), "b".to_string()], &Nat::from(k)) {
            None => "none".to_string(),
            Some(None) => "some none".to_string(),
            Some(Some(xs)) => format!("some (some [{}])", xs.iter().cloned().collect::<Vec<_>>().join(",")),
        };
        println!("{s}");
    }
}
