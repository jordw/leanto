use std::cell::RefCell;

use callbacks_dead::rt::Nat;

use callbacks_dead::tests::fixtures::small::fixtures::callbacks_dead::{unused_let, one_branch};
fn u(x: &Nat) -> u64 {
    x.to_u64().unwrap()
}

fn main() {
    let log: RefCell<Vec<String>> = RefCell::new(Vec::new());
    let report = |what: &str, value: String| {
        println!("{what} {value} | {}", log.borrow().join("; "));
        log.borrow_mut().clear();
    };
    let n = Nat::from;
    let f = |x: Nat| { log.borrow_mut().push(format!("f {}", u(&x))); n(3 * u(&x) + 1) };
    let p = |x: Nat| { log.borrow_mut().push(format!("p {}", u(&x))); u(&x) % 2 == 0 };
    report("unusedLet small", unused_let(&f, n(4)).to_string());
    report("unusedLet large", unused_let(&f, n(8)).to_string());
    report("oneBranch even", one_branch(&p, &f, n(2)).to_string());
    report("oneBranch odd", one_branch(&p, &f, n(3)).to_string());
}
