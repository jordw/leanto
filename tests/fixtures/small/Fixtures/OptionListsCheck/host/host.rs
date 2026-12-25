use option_lists::rt::Nat;
use option_lists::tests::fixtures::small::fixtures::option_lists::{gather, leaf, shown, wrap};

fn main() {
    let t = gather(vec![Some(leaf(Nat::from(2u64))), None, Some(leaf(Nat::from(3u64)))]);
    let once = wrap(gather(vec![Some(leaf(Nat::from(2u64))), None, Some(leaf(Nat::from(3u64)))]));
    for x in [t, once, wrap(wrap(leaf(Nat::from(7u64))))] {
        println!("{}", shown(&x));
    }
}
