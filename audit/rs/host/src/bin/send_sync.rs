//! Which generated values can cross threads. Before R11 was fixed, function
//! values were `Arc<dyn Fn>` without `Send + Sync`, so a structure holding
//! one (Probe/Generic.lean `Handler`) and every `Codec` did not compile here
//! (E0277). Now all are `Send + Sync`.
use generic::probe::generic::{Handler, Pair};
use generic::rt::{Codec, List, Nat};

fn assert_send_sync<T: Send + Sync>() {}

fn main() {
    assert_send_sync::<Nat>();
    assert_send_sync::<List<Nat>>();
    assert_send_sync::<Pair<Nat, String>>();
    assert_send_sync::<Handler>();
    assert_send_sync::<Codec<Nat>>();
    println!("Nat, List<Nat>, Pair<Nat, String>, Handler, Codec<Nat>: Send + Sync.");
}
