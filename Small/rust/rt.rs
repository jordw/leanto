//! What generated Rust calls.
//!
//! `rsop` (Small/RustOps.lean) says what each function does, and is proved equal to the operation of
//! Small/Core.lean. The numbers are in num.rs.
pub use crate::num::{Int, Nat, char_of_nat};
use std::fmt;
use std::ops::Deref;
use std::sync::Arc;

/// A list. A copy of it shares its elements.
pub struct List<T>(Option<Arc<Cons<T>>>);

struct Cons<T> {
    head: T,
    tail: List<T>,
}

pub fn cons<T>(head: T, tail: List<T>) -> List<T> {
    List(Some(Arc::new(Cons { head, tail })))
}

impl<T> List<T> {
    pub const fn new() -> List<T> {
        List(None)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    fn cell(&self) -> &Cons<T> {
        self.0.as_ref().expect("a list that is not empty")
    }

    /// The first element, of a list that is not empty.
    pub fn head(&self) -> &T {
        &self.cell().head
    }

    /// What follows the first element, of a list that is not empty.
    pub fn tail(&self) -> &List<T> {
        &self.cell().tail
    }

    pub fn iter(&self) -> Iter<'_, T> {
        Iter(self)
    }
}

// One cell after another: the tail's own drop would call itself once for each element.
impl<T> Drop for List<T> {
    fn drop(&mut self) {
        let mut next = self.0.take();
        while let Some(mut cell) = next.and_then(Arc::into_inner) {
            next = cell.tail.0.take();
        }
    }
}

impl<T> Clone for List<T> {
    fn clone(&self) -> List<T> {
        List(self.0.clone())
    }
}

impl<T> Default for List<T> {
    fn default() -> List<T> {
        List::new()
    }
}

impl<T: PartialEq> PartialEq for List<T> {
    fn eq(&self, other: &List<T>) -> bool {
        let (mut a, mut b) = (self, other);
        while let (Some(x), Some(y)) = (&a.0, &b.0) {
            if Arc::ptr_eq(x, y) {
                return true;
            }
            if x.head != y.head {
                return false;
            }
            (a, b) = (&x.tail, &y.tail);
        }
        a.is_empty() && b.is_empty()
    }
}

impl<T: Eq> Eq for List<T> {}

impl<T: fmt::Debug> fmt::Debug for List<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

pub struct Iter<'a, T>(&'a List<T>);

impl<'a, T> Iterator for Iter<'a, T> {
    type Item = &'a T;
    fn next(&mut self) -> Option<&'a T> {
        let cell = self.0.0.as_ref()?;
        self.0 = &cell.tail;
        Some(&cell.head)
    }
}

impl<'a, T> IntoIterator for &'a List<T> {
    type Item = &'a T;
    type IntoIter = Iter<'a, T>;
    fn into_iter(self) -> Iter<'a, T> {
        self.iter()
    }
}

impl<T> From<Vec<T>> for List<T> {
    fn from(xs: Vec<T>) -> List<T> {
        xs.into_iter().rev().fold(List::new(), |l, x| cons(x, l))
    }
}

impl<T> FromIterator<T> for List<T> {
    fn from_iter<I: IntoIterator<Item = T>>(xs: I) -> List<T> {
        xs.into_iter().collect::<Vec<T>>().into()
    }
}

/// An array. A copy of it shares its elements; a change is made in place if there is no other copy.
#[derive(PartialEq, Eq)]
pub struct Array<T>(Arc<Vec<T>>);

impl<T> Array<T> {
    pub fn new() -> Array<T> {
        Array(Arc::new(Vec::new()))
    }

    pub fn size(&self) -> Nat {
        Nat::from_usize(self.0.len())
    }
}

impl<T> Clone for Array<T> {
    fn clone(&self) -> Array<T> {
        Array(self.0.clone())
    }
}

impl<T> Default for Array<T> {
    fn default() -> Array<T> {
        Array::new()
    }
}

impl<T> Deref for Array<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.0
    }
}

impl<T: fmt::Debug> fmt::Debug for Array<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl<T> From<Vec<T>> for Array<T> {
    fn from(xs: Vec<T>) -> Array<T> {
        Array(Arc::new(xs))
    }
}

/// A map, a balanced tree. A copy of it shares its entries.
#[derive(Debug, PartialEq, Eq)]
pub struct Map<K, V>(Option<Arc<Node<K, V>>>);

#[derive(Debug, PartialEq, Eq)]
pub struct Node<K, V> {
    pub size: Nat,
    pub key: K,
    pub val: V,
    pub left: Map<K, V>,
    pub right: Map<K, V>,
}

impl<K, V> Map<K, V> {
    pub const fn new() -> Map<K, V> {
        Map(None)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// The root, of a map that is not empty.
    pub fn node(&self) -> &Node<K, V> {
        self.0.as_ref().expect("a map that is not empty")
    }
}

impl<K, V> Clone for Map<K, V> {
    fn clone(&self) -> Map<K, V> {
        Map(self.0.clone())
    }
}

impl<K, V> Default for Map<K, V> {
    fn default() -> Map<K, V> {
        Map::new()
    }
}

pub fn node<K, V>(size: Nat, key: K, val: V, left: Map<K, V>, right: Map<K, V>) -> Map<K, V> {
    Map(Some(Arc::new(Node { size, key, val, left, right })))
}

/// A set: a map's keys, in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Set<K> {
    pub tree: Map<K, bool>,
}

/// Where in an array `n` is; beyond every array if it is too big for a `usize`.
pub fn index(n: &Nat) -> usize {
    n.to_usize().unwrap_or(usize::MAX)
}

/// `a < b`, by the UTF-8 bytes: the order of the characters.
pub fn str_lt(a: &str, b: &str) -> bool {
    a < b
}

pub fn chars(s: &str) -> List<char> {
    s.chars().rev().fold(List::new(), |l, c| cons(c, l))
}

pub fn string(l: &List<char>) -> String {
    l.iter().collect()
}

/// `xs` with `x` at `i`. The array comes last, so that what is before can still read it.
pub fn set<T: Clone>(i: &Nat, x: T, mut xs: Array<T>) -> Array<T> {
    Arc::make_mut(&mut xs.0)[index(i)] = x;
    xs
}

pub fn push<T: Clone>(x: T, mut xs: Array<T>) -> Array<T> {
    Arc::make_mut(&mut xs.0).push(x);
    xs
}

pub fn append<T: Clone>(mut xs: Array<T>, ys: &Array<T>) -> Array<T> {
    Arc::make_mut(&mut xs.0).extend_from_slice(ys);
    xs
}

/// From `i` up to `j`, or to the end.
pub fn slice<T: Clone>(xs: &Array<T>, i: &Nat, j: &Nat) -> Array<T> {
    let end = index(j).min(xs.len());
    xs[index(i).min(end)..end].to_vec().into()
}

pub fn array<T: Clone>(l: &List<T>) -> Array<T> {
    l.iter().cloned().collect::<Vec<T>>().into()
}

pub fn list_of<T: Clone>(xs: &Array<T>) -> List<T> {
    xs.iter().rev().fold(List::new(), |l, x| cons(x.clone(), l))
}

pub fn reverse<T: Clone>(l: &List<T>) -> List<T> {
    reverse_onto(l, List::new())
}

/// `l` backwards, then `rest`.
pub fn reverse_onto<T: Clone>(l: &List<T>, rest: List<T>) -> List<T> {
    l.iter().fold(rest, |r, x| cons(x.clone(), r))
}
