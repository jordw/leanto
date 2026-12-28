use std::cell::RefCell;

use callbacks_order::rt::Nat;

use callbacks_order::tests::fixtures::small::fixtures::callbacks_order::{and_order, arg_order, cond_order, filter_count, fold_firsts, fold_twice, foldr_order, if_order, let_order, map_sum, match_order, nested, or_order, rec_list, spec, sum_order, via_branch};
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
    let h = |a: Nat, b: Nat| { log.borrow_mut().push(format!("h {} {}", u(&a), u(&b))); n(10 * u(&a) + u(&b)) };
    let p = |x: Nat| { log.borrow_mut().push(format!("p {}", u(&x))); u(&x) % 2 == 0 };
    report("argOrder", arg_order(&f, &h, n(1), n(2)).to_string());
    report("sumOrder", sum_order(&f, n(1), n(2)).to_string());
    report("andOrder 0 1", and_order(&p, n(0), n(1)).to_string());
    report("andOrder 1 0", and_order(&p, n(1), n(0)).to_string());
    report("orOrder 0 1", or_order(&p, n(0), n(1)).to_string());
    report("orOrder 1 0", or_order(&p, n(1), n(0)).to_string());
    report("ifOrder 2", if_order(&p, &f, n(2)).to_string());
    report("ifOrder 3", if_order(&p, &f, n(3)).to_string());
    report("condOrder 2 4", cond_order(&p, &f, n(2), n(4)).to_string());
    report("condOrder 2 3", cond_order(&p, &f, n(2), n(3)).to_string());
    report("condOrder 1 4", cond_order(&p, &f, n(1), n(4)).to_string());
    report("matchOrder succ", match_order(&f, &n(5)).to_string());
    report("matchOrder zero", match_order(&f, &n(0)).to_string());
    report("letOrder", let_order(&f, n(1), n(2)).to_string());
    report("nested", nested(&f, &h, n(1), n(2)).to_string());
    report("mapSum", map_sum(&f, vec![n(1), n(2), n(3)]).to_string());
    report("foldrOrder", foldr_order(&h, vec![n(1), n(2), n(3)]).to_string());
    report("foldTwice", fold_twice(&h, vec![n(1), n(2), n(3)]).to_string());
    report("foldFirsts", fold_firsts(&f, vec![n(1), n(2), n(3)]).to_string());
    report("filterCount", filter_count(&p, vec![n(1), n(2), n(3), n(4)]).to_string());
    report("recList", rec_list(&f, vec![n(1), n(2), n(3)]).to_string());
    report("spec", spec(&f, n(1)).to_string());
    report("viaBranch even", via_branch(&p, &f, n(2)).to_string());
    report("viaBranch odd", via_branch(&p, &f, n(3)).to_string());
}
