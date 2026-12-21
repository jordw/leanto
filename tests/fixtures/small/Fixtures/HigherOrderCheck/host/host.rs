use higher_order::rt::Nat;
use higher_order::tests::fixtures::small::fixtures::higher_order::{
    iterated, iterated_def, nested, with_chosen, with_def, with_lambda, with_partial, with_two,
};

fn n(x: u64) -> Nat {
    Nat::from(x)
}

fn main() {
    for x in [0u64, 3, 7] {
        println!("withDef={}", with_def(&n(x)));
        println!("withLambda={}", with_lambda(&n(x)));
        println!("withTwo={}", with_two(&n(x)));
        println!("nested={}", nested(&n(x)));
    }
    for (x, k) in [(2u64, 5u64), (0, 4)] {
        println!("withPartial={}", with_partial(&n(x), &n(k)));
    }
    for (x, y, k) in [(2u64, 9u64, 5u64), (9, 2, 5), (1, 8, 0)] {
        println!("withChosen={}", with_chosen(n(x), n(y), &n(k)));
    }
    for (n_, x, k) in [(0u64, 5u64, 2u64), (3, 5, 2)] {
        println!("iterated={}", iterated(n(n_), n(x), &n(k)));
    }
    for (n_, x) in [(3u64, 5u64), (1, 0)] {
        println!("iteratedDef={}", iterated_def(n(n_), n(x)));
    }
}
