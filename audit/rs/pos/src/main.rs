#[path = "../rt_rustic_crow.rs"]
#[allow(dead_code, clippy::all)]
mod rt;
use rt::Nat;

fn main() {
    let samples = ["", "a", "é", "aé😀b", "日本", "x😀"];
    for s in samples {
        let len = s.chars().count();
        let n = s.len() + 2;
        for i in 0..n {
            let p = Nat::from(i as u64);
            println!("get {len} {i} {}", rt::str_get(s, &p) as u32);
            println!("valid {len} {i} {}", rt::str_is_valid(s, &p));
            println!("prev {len} {i} {}", rt::str_prev(s, &p));
            for j in 0..n {
                let e: Vec<u32> = rt::str_extract(s, &p, &Nat::from(j as u64)).chars().map(|c| c as u32).collect();
                println!("extract {len} {i} {j} {e:?}");
            }
        }
    }
}
