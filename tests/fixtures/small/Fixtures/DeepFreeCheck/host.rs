// Values of each recursive type of DeepFree.lean, a million deep, built and freed on a thread with a small stack: freeing that
// nests would end this program.
use deep_free::leanto::result::Except;
use deep_free::rt::{self, Nat};
use deep_free::tests::fixtures::small::fixtures::deep_free::*;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

const DEEP: usize = 1_000_000;

fn small_stack(what: &str, f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(64 * 1024).spawn(f).expect("a thread").join().expect("no panic");
    println!("freed: {what}");
}

fn deep<T>(mut t: T, mut wrap: impl FnMut(usize, T) -> T) -> T {
    for i in 0..DEEP {
        t = wrap(i, t);
    }
    t
}

fn nat() -> Nat {
    Nat::from(1u64)
}
fn leaf() -> Rule {
    Rule::Leaf { n: nat() }
}

fn expr_core(i: usize, e: ExprCore) -> ExprCore {
    let done = || Arc::new(StmtCore::Done);
    let s = match i % 4 {
        0 => StmtCore::Add { e: Arc::new(e), rest: done() },
        1 => StmtCore::All { es: rt::cons(e, rt::List::new()) },
        2 => StmtCore::Each { xs: vec![StmtCore::Add { e: Arc::new(e), rest: done() }].into() },
        _ => StmtCore::Tried { r: Arc::new(Except::Ok { a: e }) },
    };
    ExprCore::Block { s: Arc::new(s) }
}
fn expr(i: usize, e: Expr) -> Expr {
    let done = || Arc::new(Stmt::Done);
    let s = match i % 4 {
        0 => Stmt::Add { e: Arc::new(e), rest: done() },
        1 => Stmt::All { es: vec![e].into() },
        2 => Stmt::Each { xs: vec![Stmt::Add { e: Arc::new(e), rest: done() }].into() },
        _ => Stmt::Tried { r: Arc::new(Except::Ok { a: e }) },
    };
    Expr::Block { s: Arc::new(s) }
}

/// A value whose destructor panics, once, on the way.
struct Bomb(usize);
static DROPPED: AtomicUsize = AtomicUsize::new(0);
impl Drop for Bomb {
    fn drop(&mut self) {
        DROPPED.fetch_add(1, SeqCst);
        assert!(self.0 != DEEP / 2, "a destructor that panics");
    }
}

fn main() {
    small_stack("fields of its own", || {
        drop(deep(leaf(), |_, r| Rule::Not { r: Arc::new(r) }));
        drop(deep(leaf(), |_, r| Rule::And { a: Arc::new(r), b: Arc::new(leaf()) }));
        drop(deep(leaf(), |_, r| Rule::And { a: Arc::new(leaf()), b: Arc::new(r) }));
        // on both sides at once
        drop(deep(leaf(), |_, r| Rule::And { a: Arc::new(Rule::Not { r: Arc::new(leaf()) }), b: Arc::new(r) }));
    });
    small_stack("an option and a pair", || {
        drop(deep(Step::Stop, |_, s| Step::Go { next: Arc::new(Some((nat(), s))) }));
    });
    small_stack("a list", || {
        drop(deep(ThreadCore { replies: rt::List::new() }, |_, t| ThreadCore { replies: rt::cons(t, rt::List::new()) }));
        drop(deep(Thread { replies: rt::Array::new() }, |_, t| Thread { replies: vec![t].into() }));
    });
    small_stack("a map", || {
        drop(deep(Folder::File { size: nat() }, |i, f| {
            // the value is at the root, or below it on either side
            let other = rt::node(nat(), "b".to_string(), Folder::File { size: nat() }, rt::Map::new(), rt::Map::new());
            let entries = match i % 3 {
                0 => rt::node(nat(), "a".to_string(), f, rt::Map::new(), rt::Map::new()),
                1 => rt::node(Nat::from(2u64), "c".to_string(), Folder::File { size: nat() }, rt::node(nat(), "a".to_string(), f, rt::Map::new(), rt::Map::new()), rt::Map::new()),
                _ => rt::node(Nat::from(2u64), "a".to_string(), Folder::File { size: nat() }, rt::Map::new(), rt::node(nat(), "b".to_string(), f, rt::Map::new(), other.clone())),
            };
            Folder::Dir { entries }
        }));
    });
    small_stack("types made of each other", || {
        drop(deep(ExprCore::Lit { n: nat() }, expr_core));
        drop(deep(Expr::Lit { n: nat() }, expr));
        drop(deep(StmtCore::Done, |_, s| StmtCore::Add { e: Arc::new(ExprCore::Lit { n: nat() }), rest: Arc::new(s) }));
    });
    small_stack("types made of each other, with parts in every constructor of two", || {
        let end = || Arc::new(End::Done);
        drop(Ask::Last { e: end() });
        drop(Tell::Last { e: end() });
        drop(Ask::Tell { t: Arc::new(Tell::Last { e: end() }) });
        drop(Tell::Ask { a: Arc::new(Ask::Last { e: end() }) });
        drop(deep(Ask::Last { e: end() }, |i, a| match i % 3 {
            0 => Ask::Tell { t: Arc::new(Tell::Ask { a: Arc::new(a) }) },
            1 => Ask::Last { e: Arc::new(End::More { a: Arc::new(a) }) },
            _ => Ask::Tell { t: Arc::new(Tell::Last { e: Arc::new(End::More { a: Arc::new(a) }) }) },
        }));
    });
    small_stack("a parameter, with a value of it in every constructor", || {
        drop(deep(Chain::Last { x: "a".to_string() }, |i, c| Chain::Link { x: i.to_string(), next: Arc::new(c) }));
        drop(deep(Chain::Last { x: "a".to_string() }, |i, c| {
            let tip = Arc::new(Chain::Last { x: i.to_string() });
            let (a, b) = if i % 2 == 0 { (Arc::new(c), tip) } else { (tip, Arc::new(c)) };
            Chain::Fork { x: i.to_string(), a, b }
        }));
    });
    small_stack("a parameter, through a list", || {
        drop(deep(RoseCore { value: nat(), kids: rt::List::new() }, |_, r| RoseCore { value: nat(), kids: rt::cons(r, rt::List::new()) }));
        drop(deep(Rose { value: nat(), kids: rt::Array::new() }, |_, r| Rose { value: nat(), kids: vec![r].into() }));
    });
    small_stack("a structure", || {
        let account = |parent| Account { name: "a".to_string(), limit: nat(), cents: nat(), parent: Arc::new(parent) };
        drop(deep(account(None), |_, a| account(Some(a))));
    });
    small_stack("shared parts", || {
        // what someone else holds is left whole, whether it is held twice by what is freed or once
        let held = Arc::new(deep(leaf(), |_, r| Rule::Not { r: Arc::new(r) }));
        let both = Rule::And { a: held.clone(), b: held.clone() };
        drop(deep(both, |_, r| Rule::And { a: Arc::new(r), b: held.clone() }));
        let mut n = 0;
        let mut at: &Rule = &held;
        while let Rule::Not { r } = at {
            at = r;
            n += 1;
        }
        assert_eq!(n, DEEP, "a shared part was taken apart");
        drop(held);
        let list = deep(rt::List::new(), |_, l| rt::cons(ThreadCore { replies: l }, rt::List::new()));
        drop(ThreadCore { replies: list.clone() });
        let mut n = 0;
        let mut at = &list;
        while !at.is_empty() {
            at = &at.head().replies;
            n += 1;
        }
        assert_eq!(n, DEEP, "a shared list was taken apart");
        // a list whose tail is shared
        let tail = rt::cons(ThreadCore { replies: rt::List::new() }, rt::List::new());
        let longer = rt::cons(ThreadCore { replies: list }, tail.clone());
        drop(ThreadCore { replies: longer });
        assert!(!tail.is_empty(), "a shared tail was taken apart");
        let array: rt::Array<Thread> = vec![deep(Thread { replies: rt::Array::new() }, |_, t| Thread { replies: vec![t].into() })].into();
        drop(Thread { replies: array.clone() });
        assert_eq!(array[0].replies.len(), 1, "a shared array was taken apart");
    });
    small_stack("what the generated code builds", || {
        let n = Nat::from(DEEP as u64);
        drop(negations(n.clone()));
        drop(stepping(n.clone()));
        drop(blocked_core(n.clone()));
        assert!(!threaded(n.clone()));
        assert!(!foldered(n));
    });
    small_stack("a destructor that panics on the way", || {
        let chain = deep(Chain::Last { x: Bomb(DEEP) }, |i, c| Chain::Fork { x: Bomb(i), a: Arc::new(c), b: Arc::new(Chain::Last { x: Bomb(DEEP + 1 + i) }) });
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || drop(chain))).is_err());
        assert_eq!(DROPPED.load(SeqCst), 2 * DEEP + 1, "not every value was dropped");
    });
}
