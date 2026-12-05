//! Which generated values can cross threads. Function values are
//! `Arc<dyn Fn>` without `Send + Sync`, so a structure holding one (Probe/
//! Generic.lean `Handler`) cannot be sent to another thread or kept in a
//! `static`; neither can any `Codec` (its encoder and decoder are `Arc<dyn
//! Fn>` too), so codecs are rebuilt on every `to_json`/`from_json` call.
//! The commented lines do not compile (E0277); the rest do.
use generic::probe::generic::{Handler, Pair};
use generic::rt::{Codec, List, Nat};

fn assert_send_sync<T: Send + Sync>() {}

fn main() {
    assert_send_sync::<Nat>();
    assert_send_sync::<List<Nat>>();
    assert_send_sync::<Pair<Nat, String>>();
    // assert_send_sync::<Handler>();      // E0277: `dyn Fn(Nat) -> Option<Nat>` cannot be sent between threads safely
    // assert_send_sync::<Codec<Nat>>();   // E0277: likewise
    let _ = std::marker::PhantomData::<(Handler, Codec<Nat>)>;
    println!("Nat, List<Nat>, Pair<Nat, String>: Send + Sync. Handler, Codec<_>: not (see the comments).");
}
