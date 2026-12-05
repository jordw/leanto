#[path = "../../../../runtime/rs/rt.rs"]
#[allow(dead_code, clippy::all)]
mod rt;
use rt::Nat;

fn show(o: Option<Nat>) -> String {
    o.map_or("-".to_string(), |n| n.to_string())
}

fn main() {
    // as PosLean.lean's `preds` and `pats`
    let preds: [&dyn Fn(char) -> bool; 4] = [&|c| c == 'é', &|c| c == 'b', &|_| true, &|c| c as u32 > 127];
    let pats = ["", "é", "😀b", "本", "a", "aé😀b", "aé😀bx"];
    let samples = ["", "a", "é", "aé😀b", "日本", "x😀"];
    for s in samples {
        let len = s.chars().count();
        let n = s.len() + 2;
        for i in 0..n {
            let p = Nat::from(i as u64);
            println!("get {len} {i} {}", rt::str_get(s, &p) as u32);
            println!("valid {len} {i} {}", rt::str_is_valid(s, &p));
            println!("prev {len} {i} {}", rt::str_prev(s, &p));
            for (k, pr) in preds.iter().enumerate() {
                println!("find {len} {i} {k} {}", show(rt::str_find(s, *pr, &p)));
                println!("rev {len} {i} {k} {}", show(rt::str_rev_find(s, *pr, &p)));
            }
            for (k, pat) in pats.iter().enumerate() {
                println!("fstr {len} {i} {k} {}", show(rt::str_find_str(s, pat, &p)));
            }
            for j in 0..n {
                let e: Vec<u32> = rt::str_extract(s, &p, &Nat::from(j as u64)).chars().map(|c| c as u32).collect();
                println!("extract {len} {i} {j} {e:?}");
            }
        }
        // searches from far past the end (past 2^64 too)
        for i in [Nat::from((s.len() + 10) as u64), Nat::from(u64::MAX) + Nat::from(4u64)] {
            for (k, pr) in preds.iter().enumerate() {
                println!("find {len} {i} {k} {}", show(rt::str_find(s, *pr, &i)));
                println!("rev {len} {i} {k} {}", show(rt::str_rev_find(s, *pr, &i)));
            }
            for (k, pat) in pats.iter().enumerate() {
                println!("fstr {len} {i} {k} {}", show(rt::str_find_str(s, pat, &i)));
            }
        }
    }
}
