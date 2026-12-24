use checked_fields::rt::{self, Nat};
use checked_fields::tests::fixtures::small::fixtures::checked_fields::{
    count, flip, letters, next, paid, score, size, step, steps, sum, total, turn, weigh, weigh_all, weigh_crate, weight, Action, Board, Box_,
    Crate, Event, Grid, Order, Rope, Tray,
};
use std::sync::Arc;

fn ns(ks: &[u64]) -> Vec<Nat> {
    ks.iter().map(|k| Nat::from(*k)).collect()
}

fn main() {
    let order = |items: &[u64], notes: Vec<String>| Order { items: ns(items).into(), notes: notes.into() };
    println!("{} {}", total(&order(&[1000, 500], vec!["a".to_string()])), total(&order(&[], vec![])));
    let pay = || Action::Pay { parts: ns(&[1, 2]).into() };
    let log = |ks: &[u64]| Action::Log { codes: ns(ks).into() };
    println!("{} {} {} {}", size(&pay()), size(&log(&[3, 4])), size(&Action::Stop), paid(vec![pay(), Action::Stop, log(&[5])]));
    let grid = Grid { cells: ns(&[1, 2, 3]).into(), at: Nat::from(4u64) };
    println!("{} {} {} {}", step(&grid).at, steps(grid.clone(), Nat::from(1000u64)).at, sum(&grid), sum(&steps(grid.clone(), Nat::from(10u64))));
    let add = Event::Add { codes: ns(&[1, 2]).into(), more: ns(&[7]).into() };
    let rows = |xs: Vec<Vec<Nat>>| Event::Rows { rows: xs.into_iter().map(|x| x.into()).collect::<Vec<_>>().into() };
    println!(
        "{} {} {} {}",
        weigh(&add),
        weigh(&next(&add)),
        weigh(&next(&rows(vec![ns(&[5, 6]), ns(&[])]))),
        weigh(&next(&Event::Grid { g: grid.clone() }))
    );
    let events = rt::Array::from(vec![Event::None, Event::Grid { g: grid.clone() }, rows(vec![ns(&[]), ns(&[1])]), Event::Add { codes: ns(&[9]).into(), more: ns(&[]).into() }]);
    println!("{}", weigh_all(&events));
    let board = Board {
        grids: vec![grid.clone(), step(&grid)].into(),
        best: Some(ns(&[1, 1]).into()),
        pair: (Nat::from(3u64), ns(&[8]).into()),
        last: Some(grid),
    };
    let empty = Board { grids: vec![].into(), best: None, pair: (Nat::from(0u64), vec![].into()), last: None };
    println!("{} {}", score(&board), score(&empty));
    let letter = Box_ { value: "abc".to_string(), many: vec!["d".to_string()].into() };
    println!("{} {}", count(&Box_ { value: Nat::from(1u64), many: ns(&[2, 3]).into() }), letters(&letter));
    let full = Crate::Full { items: ns(&[1, 2]).into(), label: "abc".to_string() };
    let tray = Tray { slots: ns(&[7, 8]).into(), turn: Nat::from(1u64) };
    println!("{} {} {} {}", weigh_crate(&full), weigh_crate(&Crate::Lists { rows: ns(&[4, 5]).into() }), weigh_crate(&Crate::Empty), turn(&tray).turn);
    let rope = Rope::Node { left: Arc::new(Rope::Leaf { cells: ns(&[1, 2]).into() }), right: Arc::new(Rope::Leaf { cells: vec![].into() }) };
    println!("{}", weight(&flip(&rope)));
}
