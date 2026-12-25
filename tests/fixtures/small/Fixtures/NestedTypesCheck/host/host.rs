use nested_types::rt::{Int, Nat};
use nested_types::tests::fixtures::small::fixtures::nested_types::{
    above, count, first, get, index_of, nodes, parent_name, path, reply, run, same, sub, sum, total, wrap, Comment, Expr, Folder, Json, Rose, Stmt,
};
use std::sync::Arc;

fn mk(text: &str, score: u64, replies: Vec<Comment>) -> Comment {
    Comment { text: text.to_string(), score: Nat::from(score), replies: replies.into() }
}
fn node<A>(value: A, kids: Vec<Rose<A>>) -> Rose<A> {
    Rose { value, kids: kids.into() }
}
fn lit(n: u64) -> Expr {
    Expr::Lit { n: Nat::from(n) }
}
fn add(e: Expr, rest: Stmt) -> Stmt {
    Stmt::Add { e: Arc::new(e), rest: Arc::new(rest) }
}
fn block(s: Stmt) -> Expr {
    Expr::Block { s: Arc::new(s) }
}
fn nats(ks: &[u64]) -> Vec<Nat> {
    ks.iter().map(|k| Nat::from(*k)).collect()
}

fn main() {
    let comment = mk("a", 3, vec![mk("b", 1, vec![mk("c", 5, vec![])]), mk("d", 4, vec![])]);
    let list = Json::Arr { xs: vec![Json::Num { n: Int::from(-1) }, Json::Null, Json::Bool { b: true }].into() };
    let field = |k: &str, j: Json| (k.to_string(), j);
    let fields = vec![field("a", list), field("b", Json::Str { s: "x".to_string() }), field("c", Json::Obj { fields: vec![].into() })];
    let json = Json::Obj { fields: fields.into() };
    for c in [comment.clone(), above(&Nat::from(2), &comment), reply(&comment, "new".to_string())] {
        println!("{} {}", count(&c), total(&c));
    }
    let root = Folder { name: String::new(), parent: Arc::new(None), files: vec!["x".to_string()].into() };
    let bin = sub(sub(root, "usr".to_string()), "bin".to_string());
    println!("{} {} {}", path(&bin), parent_name(&bin), bin.files.len());
    for k in ["a", "b", "zz"] {
        println!("{}", get(&json, k).map_or("none".to_string(), |j| nodes(&j).to_string()));
    }
    println!("{}", nodes(&json));
    println!("{} {}", run(&wrap(Nat::from(5))), run(&block(add(lit(2), add(block(add(lit(3), Stmt::Done)), Stmt::Done)))));
    let n = |k: u64| Nat::from(k);
    let rose = node(n(1), vec![node(n(2), vec![node(n(3), vec![])]), node(n(4), vec![])]);
    let s = |x: &str, kids| node(x.to_string(), kids);
    println!("{} {} {}", sum(&rose), first(&s("x", vec![s("y", vec![]), s("z", vec![])])), first(&s("x", vec![])));
    let same_of = |a: &[u64], b: &[u64]| same(&index_of(nats(a)), &index_of(nats(b)));
    println!("{} {}", same_of(&[3, 1, 2, 1], &[3, 1, 1, 2]), same_of(&[3, 1], &[1, 3]));
    let deep = (0..200).fold(comment, |c, _| mk("up", 0, vec![c]));
    println!("{}", count(&deep));
}
