//! What generated Rust calls.
//!
//! `rsop` (Leanto/Backend/Rust/RustOps.lean) says what each function does, and is proved equal to the operation of
//! Leanto/Core/Core.lean. The numbers are in num.rs.
pub use crate::num::{Int, Nat, char_of_nat};
use std::fmt;
use std::ops::Deref;
use std::sync::Arc;

/// A list. A copy of it shares its elements.
///
/// The elements are in blocks, the first element of the list last, so that one more goes in place if
/// nothing else holds the block; `1` is how many of the block's elements this list has.
pub struct List<T>(Option<Arc<Block<T>>>, usize);

struct Block<T> {
    items: Vec<T>,
    tail: List<T>,
}

pub fn cons<T>(head: T, mut tail: List<T>) -> List<T> {
    let n = tail.1;
    if let Some(block) = tail.0.as_mut().and_then(Arc::get_mut) {
        block.items.truncate(n);
        block.items.push(head);
        tail.1 = n + 1;
        return tail;
    }
    List(Some(Arc::new(Block { items: vec![head], tail })), 1)
}

impl<T> List<T> {
    pub const fn new() -> List<T> {
        List(None, 0)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// The first element, of a list that is not empty.
    pub fn head(&self) -> &T {
        &self.block().items[self.1 - 1]
    }

    /// What follows the first element, of a list that is not empty.
    pub fn tail(mut self) -> List<T> {
        if self.1 > 1 {
            self.1 -= 1;
            return self;
        }
        self.block().tail.clone()
    }

    /// The element that `n` others come before, of a list that has it.
    pub fn nth(&self, n: usize) -> &T {
        self.iter().nth(n).expect("a list that is long enough")
    }

    /// Whether there are `n` elements, of a list that has as many.
    pub fn ends_at(&self, n: usize) -> bool {
        self.iter().nth(n).is_none()
    }

    pub fn iter(&self) -> Iter<'_, T> {
        Iter { items: self.items().iter().rev(), list: self }
    }

    fn block(&self) -> &Block<T> {
        self.0.as_ref().expect("a list that is not empty")
    }

    /// This list's elements in its first block, the last one first.
    fn items(&self) -> &[T] {
        self.0.as_ref().map_or(&[], |b| &b.items[..self.1])
    }

    /// The list whose elements are `items`, the last one first, and then `tail`'s.
    fn of(items: Vec<T>, tail: List<T>) -> List<T> {
        let n = items.len();
        if n == 0 { tail } else { List(Some(Arc::new(Block { items, tail })), n) }
    }
}

// One block after another: the tail's own drop would call itself once for each.
impl<T> Drop for List<T> {
    fn drop(&mut self) {
        let mut next = self.0.take();
        while let Some(mut block) = next.and_then(Arc::into_inner) {
            next = block.tail.0.take();
        }
    }
}

impl<T> Clone for List<T> {
    fn clone(&self) -> List<T> {
        List(self.0.clone(), self.1)
    }
}

impl<T> Default for List<T> {
    fn default() -> List<T> {
        List::new()
    }
}

impl<T: PartialEq> PartialEq for List<T> {
    fn eq(&self, other: &List<T>) -> bool {
        self.iter().eq(other.iter())
    }
}

impl<T: Eq> Eq for List<T> {}

impl<T: fmt::Debug> fmt::Debug for List<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

pub struct Iter<'a, T> {
    items: std::iter::Rev<std::slice::Iter<'a, T>>,
    list: &'a List<T>,
}

impl<'a, T> Iterator for Iter<'a, T> {
    type Item = &'a T;
    fn next(&mut self) -> Option<&'a T> {
        loop {
            if let Some(x) = self.items.next() {
                return Some(x);
            }
            self.list = &self.list.0.as_ref()?.tail;
            self.items = self.list.items().iter().rev();
        }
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
    fn from(mut xs: Vec<T>) -> List<T> {
        xs.reverse();
        List::of(xs, List::new())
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
    List::of(s.chars().rev().collect(), List::new())
}

pub fn string(l: &List<char>) -> String {
    l.iter().collect()
}

/// The pieces of JSON text (Leanto/Core/JsonText.lean); `["!"]` if a string is malformed.
pub fn json_tokens(text: &str) -> List<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        match c {
            '"' => {
                let Some((s, after)) = json_string(&rest[1..]) else {
                    return cons("!".to_string(), List::new());
                };
                out.push("\"".to_string());
                out.push(s);
                rest = after;
            }
            ' ' | '\n' | '\r' | '\t' => rest = &rest[1..],
            _ => {
                let word = |c: char| !matches!(c, ',' | ':' | '{' | '}' | '[' | ']' | '"' | ' ' | '\n' | '\r' | '\t');
                let n = if word(c) { rest.find(|c| !word(c)).unwrap_or(rest.len()) } else { 1 };
                out.push(rest[..n].to_string());
                rest = &rest[n..];
            }
        }
    }
    out.reverse();
    List::of(out, List::new())
}

/// The string that `text` is after its first quote, and what follows its last one.
fn json_string(text: &str) -> Option<(String, &str)> {
    let mut s = String::new();
    let mut rest = text;
    loop {
        let n = rest.find(|c: char| c == '"' || c == '\\' || c < ' ')?;
        s.push_str(&rest[..n]);
        let special = rest.as_bytes()[n];
        rest = &rest[n + 1..];
        match special {
            b'"' => return Some((s, rest)),
            b'\\' => {}
            _ => return None,
        }
        let c = rest.chars().next()?;
        rest = &rest[c.len_utf8()..];
        s.push(match c {
            '"' | '\\' | '/' => c,
            'n' => '\n',
            't' => '\t',
            'r' => '\r',
            'b' => '\x08',
            'f' => '\x0c',
            'u' => {
                let mut n = hex4(rest)?;
                rest = &rest[4..];
                if (0xD800..0xDC00).contains(&n) {
                    let low = hex4(rest.strip_prefix("\\u")?)?;
                    n = 0x10000 + ((n - 0xD800) << 10) + low.checked_sub(0xDC00).filter(|l| *l < 0x400)?;
                    rest = &rest[6..];
                }
                char::from_u32(n)?
            }
            _ => return None,
        });
    }
}

fn hex4(text: &str) -> Option<u32> {
    text.as_bytes().get(..4)?.iter().try_fold(0, |n, &d| Some(16 * n + (d as char).to_digit(16)?))
}

pub fn json_quote(s: &str) -> String {
    let mut r = String::with_capacity(s.len() + 2);
    r.push('"');
    for c in s.chars() {
        match c {
            '"' => r.push_str("\\\""),
            '\\' => r.push_str("\\\\"),
            '\n' => r.push_str("\\n"),
            '\t' => r.push_str("\\t"),
            '\r' => r.push_str("\\r"),
            '\x08' => r.push_str("\\b"),
            '\x0c' => r.push_str("\\f"),
            c if c < ' ' => r.push_str(&format!("\\u{:04x}", c as u32)),
            c => r.push(c),
        }
    }
    r.push('"');
    r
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

/// The vector an array holds: no copy when nothing else holds it.
pub fn into_vec<T: Clone>(xs: Array<T>) -> Vec<T> {
    Arc::try_unwrap(xs.0).unwrap_or_else(|v| (*v).clone())
}

pub fn list_of<T: Clone>(xs: &Array<T>) -> List<T> {
    xs.to_vec().into()
}

pub fn reverse<T: Clone>(l: List<T>) -> List<T> {
    reverse_onto(l, List::new())
}

/// `l` backwards, then `rest`.
pub fn reverse_onto<T: Clone>(mut l: List<T>, rest: List<T>) -> List<T> {
    let n = l.1;
    if rest.is_empty()
        && let Some(block) = l.0.as_mut().and_then(Arc::get_mut)
        && block.tail.is_empty()
    {
        block.items.truncate(n);
        block.items.reverse();
        return l;
    }
    l.iter().fold(rest, |r, x| cons(x.clone(), r))
}
