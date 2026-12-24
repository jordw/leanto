use recursive_types::rt::Nat;
use recursive_types::tests::fixtures::small::fixtures::recursive_types::{
    allows, depth, first, insert, last, names, same, simplify, sum, swap, text, Named, Path, Query, Rule, Tree, Who,
};
use std::sync::Arc;

fn role(name: &str) -> Rule {
    Rule::Role { name: name.to_string() }
}
fn not(r: Rule) -> Rule {
    Rule::Not { r: Arc::new(r) }
}
fn above(cents: u64) -> Rule {
    Rule::Above { cents: Nat::from(cents) }
}
fn tags(names: &[&str]) -> Query {
    Query::Tags { names: names.iter().map(|s| s.to_string()).collect::<Vec<_>>().into() }
}
fn both(a: Query, b: Query) -> Query {
    Query::Both { a: Arc::new(a), b: Arc::new(b) }
}
fn keys(t: &Tree<Nat>) -> Vec<String> {
    match t {
        Tree::Leaf => vec![],
        Tree::Node { left, key, right } => [keys(left), vec![key.to_string()], keys(right)].concat(),
    }
}
fn who(role: &str, cents: u64) -> Who {
    Who { role: role.to_string(), cents: Nat::from(cents) }
}

fn main() {
    let rule = Rule::And {
        a: Arc::new(not(not(role("admin")))),
        b: Arc::new(Rule::Or { a: Arc::new(above(100)), b: Arc::new(not(role("guest"))) }),
    };
    let query = both(tags(&["a", "b"]), both(tags(&[]), tags(&["c"])));
    let simple = simplify(&rule);
    println!("{}", text(&rule));
    println!("{}", text(&simple));
    println!("{} {}", depth(&rule), depth(&simple));
    println!("{} {}", same(&rule, &simple), same(&simple, &simplify(&simple)));
    for w in [who("admin", 5), who("guest", 500), who("admin", 500)] {
        println!("{}", allows(&w, &rule));
    }
    for cents in [500, 0] {
        let rules = vec![Named { name: "x".to_string(), rule: rule.clone() }, Named { name: "y".to_string(), rule: above(1) }];
        println!("{}", first(&who("guest", cents), rules).map_or("none".to_string(), |r| text(&r)));
    }
    println!("{} {}", names(&query).join(","), names(&swap(query.clone())).join(","));
    let t = [4u64, 2, 9, 2, 7].iter().fold(Tree::Leaf, |t, k| insert(Nat::from(*k), &t));
    println!("{} {}", sum(&t), keys(&t).join(","));
    let path = Path::Step { name: "a".to_string(), rest: Arc::new(Path::Step { name: "b".to_string(), rest: Arc::new(Path::Done) }) };
    println!("{}", last("-".to_string(), &path));
    println!("{}", last("-".to_string(), &Path::Done));
    let deep = (0..200).fold(rule, |r, _| Rule::And { a: Arc::new(r), b: Arc::new(role("x")) });
    println!("{}", depth(&deep));
}
