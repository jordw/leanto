use callbacks::rt::{Int, Nat};
use callbacks::tests::fixtures::small::fixtures::callbacks::{combine, iterate, label, pick, shift, sum_mapped, twice};

// the same functions as Answers.lean's: f x = 3 x + 1, g a b = 10 a + b, even, name n = "n" ++ n, neg x = 7 - x
fn u(x: &Nat) -> u64 {
    x.to_u64().unwrap()
}

fn main() {
    let n = Nat::from;
    let f = |x: Nat| n(3 * u(&x) + 1);
    let g = |a: Nat, b: Nat| n(10 * u(&a) + u(&b));
    let even = |x: Nat| u(&x) % 2 == 0;
    let name = |x: Nat| format!("n{}", u(&x));
    let neg = |x: Int| Int::from(7 - x.to_i64().unwrap());
    println!("twice {}", twice(&f, n(5)));
    println!("combine {}", combine(&g, n(2), n(3)));
    println!("pick {} {}", pick(&even, n(4), n(7)), pick(&even, n(5), n(7)));
    println!("label {}", label(&name, n(12)));
    println!("sumMapped {}", sum_mapped(&f, vec![n(1), n(2), n(3), n(4)]));
    println!("iterate {}", iterate(&f, n(4), n(1)));
    println!("shift {} {}", shift(&neg, "v=".to_string(), Int::from(10)), shift(&neg, "v=".to_string(), Int::from(3)));
}
