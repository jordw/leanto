use map_beside::rt::Nat;
use map_beside::tests::fixtures::small::fixtures::map_beside::{book, count, entries, no_counts, pages_in, Tagged};

fn tagged(ns: &[u64]) -> Tagged {
    Tagged { tags: ns.iter().map(|n| Nat::from(*n)).collect::<Vec<_>>().into() }
}

fn main() {
    let m = count(&count(&no_counts(), "a".to_string(), &tagged(&[1, 2])), "b".to_string(), &tagged(&[]));
    println!("{}", entries(m.clone()).join(","));
    println!("{}", entries(count(&m, "a".to_string(), &tagged(&[3]))).join(","));
    println!("{}", pages_in(&book(vec!["x".to_string(), "yy".to_string(), "x".to_string()])));
}
