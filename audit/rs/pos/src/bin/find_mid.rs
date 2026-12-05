//! runtime/rs/rt.rs `str_find`/`str_rev_find`/`str_find_str` with a
//! position inside a character (a host passes a `String.Pos` as a bare
//! `Nat`). Before the fix (R20) slicing `s[i..]` panicked; now `None`, as
//! Lean's search from such a `String.Pos.Raw` (pos/run.sh checks every offset).
#[path = "../../../../../runtime/rs/rt.rs"]
#[allow(dead_code, clippy::all)]
mod rt;
use rt::Nat;

fn main() {
    let s = "é!"; // 'é' is bytes 0..2
    let which = std::env::args().nth(1).unwrap_or_default();
    let p = Nat::from(1u64);
    match which.as_str() {
        "rev" => println!("{:?}", rt::str_rev_find(s, &|c| c == '!', &p)),
        "str" => println!("{:?}", rt::str_find_str(s, "!", &p)),
        _ => println!("{:?}", rt::str_find(s, &|c| c == '!', &p)),
    }
}
