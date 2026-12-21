use host_twins::rt;
use host_twins::rt::Nat;
use host_twins::tests::fixtures::small::fixtures::host_twins::{
    advance, begin, encode_step, encode_trail_of_list_nat, encode_trail_of_nat, extend, finish, rows_of, start_trail, trail_rows, trail_sum, Step, Trail,
};

type S = Step<rt::Array<String>, Nat, rt::Array<Nat>>;

fn nat(xs: &[u64]) -> Vec<Nat> {
    xs.iter().map(|&x| Nat::from(x)).collect()
}

fn ns(xs: &[Nat]) -> String {
    xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}

fn render_trail(t: &Trail<Nat>) -> String {
    let best = t.best.as_ref().map_or("-".to_string(), |n| n.to_string());
    format!("{}|{}|{}", t.label, ns(&t.seen), best)
}

fn render_rows(t: &Trail<rt::Array<Nat>>) -> String {
    format!("{}|{}", t.label, t.seen.iter().map(|r| ns(r)).collect::<Vec<_>>().join(";"))
}

fn render_step(s: &S) -> String {
    match s {
        Step::Await { state, request } => format!("await [{}] {}", state.join(","), request),
        Step::Done { result } => format!("done [{}]", ns(result)),
    }
}

fn main() {
    let t = extend(&start_trail("x".to_string(), nat(&[1, 2, 3])), Nat::from(10u64));
    println!("{}", trail_sum(&t));
    println!("{}", render_trail(&t));
    println!("{}", trail_sum(&Trail { label: "h".to_string(), seen: nat(&[7, 8]).into(), best: None }));
    println!("{}", trail_rows(&rows_of(nat(&[4, 5]))));
    println!("{}", render_rows(&rows_of(nat(&[4, 5]))));
    let rows: Vec<rt::Array<Nat>> = vec![nat(&[1]).into(), nat(&[2, 3]).into()];
    println!("{}", trail_rows(&Trail { label: "ab".to_string(), seen: rows.into(), best: None }));
    let b = begin(vec!["p".to_string(), "q".to_string()]);
    println!("{}", render_step(&b));
    println!("{}", render_step(&advance(&b, Nat::from(9u64))));
    println!("{}", ns(&finish(&advance(&b, Nat::from(9u64)))));
    let done: S = Step::Done { result: nat(&[5]).into() };
    println!("{}", render_step(&advance(&done, Nat::from(3u64))));
    println!("{}", render_step(&begin(vec![])));
    println!("{}", ns(&finish(&Step::Done { result: nat(&[1, 2]).into() })));
    println!("{}", encode_trail_of_nat(&t));
    println!("{}", encode_step(&advance(&b, Nat::from(9u64))));
    println!("{}", encode_trail_of_list_nat(&rows_of(nat(&[4, 5]))));
}
