package leanto.rt;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;
import java.util.function.BiPredicate;
import java.util.function.Predicate;

/**
 * Lean's {@code Std.TreeMap K V} (and {@code Std.TreeSet K}, a map to {@link Unit}), docs/design.md
 * §3.3.1: a persistent AVL tree in key order. A node is never changed once made: an update copies
 * the nodes on its path (O(log n)) and shares the rest, so an older version stays exact. A map
 * holds the comparison of its key type, named by the key kind the generated code passes
 * ({@code "nat"}, {@code "int"}, {@code "string"}, {@code "char"}, {@code "bool"}, {@code
 * "uint8"}…{@code "uint64"}): Nat and Int as Lean compares them, strings by code point (Java's
 * {@code compareTo} counts UTF-16 units), characters by code point, unsigned 64-bit values unsigned.
 */
public final class TreeMap<K, V> {
  /** A node. Never changed once made. */
  static final class Node<K, V> {
    final K key;
    final V value;
    final Node<K, V> left;
    final Node<K, V> right;
    final int height;
    final int size;

    Node(K key, V value, Node<K, V> left, Node<K, V> right) {
      this.key = key;
      this.value = value;
      this.left = left;
      this.right = right;
      this.height = 1 + Math.max(heightOf(left), heightOf(right));
      this.size = 1 + sizeOf(left) + sizeOf(right);
    }
  }

  final Node<K, V> root;
  final Comparator<K> cmp;

  private TreeMap(Node<K, V> root, Comparator<K> cmp) {
    this.root = root;
    this.cmp = cmp;
  }

  static int heightOf(Node<?, ?> n) {
    return n == null ? 0 : n.height;
  }

  static int sizeOf(Node<?, ?> n) {
    return n == null ? 0 : n.size;
  }

  /** The comparison of the keys of kind {@code kind}. */
  @SuppressWarnings("unchecked")
  static <K> Comparator<K> comparatorOf(String kind) {
    Comparator<?> c =
        switch (kind) {
          case "nat", "int" -> (Comparator<BigInteger>) BigInteger::compareTo;
          case "uint8", "uint16", "uint32" -> (Comparator<Long>) Long::compare;
          case "uint64" -> (Comparator<Long>) Long::compareUnsigned;
          case "char" -> (Comparator<Integer>) Integer::compare;
          case "bool" -> (Comparator<Boolean>) Boolean::compare;
          case "string" -> (Comparator<String>) TreeMap::compareCodePoints;
          default -> throw new IllegalArgumentException("leanto: no ordered-map comparison for " + kind);
        };
    return (Comparator<K>) c;
  }

  /** Lean's order on strings: by code point. */
  static int compareCodePoints(String a, String b) {
    int i = 0;
    int j = 0;
    while (i < a.length() && j < b.length()) {
      int x = a.codePointAt(i);
      int y = b.codePointAt(j);
      if (x != y) return Integer.compare(x, y);
      i += Character.charCount(x);
      j += Character.charCount(y);
    }
    boolean ea = i >= a.length();
    boolean eb = j >= b.length();
    return ea && eb ? 0 : ea ? -1 : 1;
  }

  private static <K, V> Node<K, V> node(K k, V v, Node<K, V> l, Node<K, V> r) {
    return new Node<>(k, v, l, r);
  }

  /** A node whose subtrees differ in height by at most 2, rotated into balance. */
  private static <K, V> Node<K, V> balance(K k, V v, Node<K, V> l, Node<K, V> r) {
    int hl = heightOf(l);
    int hr = heightOf(r);
    if (hl > hr + 1) {
      if (heightOf(l.left) >= heightOf(l.right)) return node(l.key, l.value, l.left, node(k, v, l.right, r));
      Node<K, V> lr = l.right;
      return node(lr.key, lr.value, node(l.key, l.value, l.left, lr.left), node(k, v, lr.right, r));
    }
    if (hr > hl + 1) {
      if (heightOf(r.right) >= heightOf(r.left)) return node(r.key, r.value, node(k, v, l, r.left), r.right);
      Node<K, V> rl = r.left;
      return node(rl.key, rl.value, node(k, v, l, rl.left), node(r.key, r.value, rl.right, r.right));
    }
    return node(k, v, l, r);
  }

  private static <K, V> Node<K, V> insert(Node<K, V> n, K k, V v, Comparator<K> cmp) {
    if (n == null) return node(k, v, null, null);
    int c = cmp.compare(k, n.key);
    if (c < 0) return balance(n.key, n.value, insert(n.left, k, v, cmp), n.right);
    if (c > 0) return balance(n.key, n.value, n.left, insert(n.right, k, v, cmp));
    return node(k, v, n.left, n.right);
  }

  private static <K, V> Node<K, V> eraseMin(Node<K, V> n) {
    if (n.left == null) return n.right;
    return balance(n.key, n.value, eraseMin(n.left), n.right);
  }

  private static <K, V> Node<K, V> erase(Node<K, V> n, K k, Comparator<K> cmp) {
    if (n == null) return null;
    int c = cmp.compare(k, n.key);
    if (c < 0) {
      Node<K, V> l = erase(n.left, k, cmp);
      return l == n.left ? n : balance(n.key, n.value, l, n.right);
    }
    if (c > 0) {
      Node<K, V> r = erase(n.right, k, cmp);
      return r == n.right ? n : balance(n.key, n.value, n.left, r);
    }
    if (n.left == null) return n.right;
    if (n.right == null) return n.left;
    Node<K, V> m = n.right;
    while (m.left != null) m = m.left;
    return balance(m.key, m.value, n.left, eraseMin(n.right));
  }

  private static <K, V> Node<K, V> find(Node<K, V> n, K k, Comparator<K> cmp) {
    while (n != null) {
      int c = cmp.compare(k, n.key);
      if (c == 0) return n;
      n = c < 0 ? n.left : n.right;
    }
    return null;
  }

  /** A balanced tree of the sorted entries {@code es[lo, hi)}, in linear time. */
  private static <K, V> Node<K, V> build(List<Pair<K, V>> es, int lo, int hi) {
    if (lo >= hi) return null;
    int mid = (lo + hi) >>> 1;
    return node(es.get(mid).fst(), es.get(mid).snd(), build(es, lo, mid), build(es, mid + 1, hi));
  }

  private static <K, V> void walk(Node<K, V> n, java.util.function.Consumer<Node<K, V>> visit) {
    if (n == null) return;
    walk(n.left, visit);
    visit.accept(n);
    walk(n.right, visit);
  }

  /** The entries in key order. */
  private static <K, V> List<Pair<K, V>> entries(TreeMap<K, V> m) {
    List<Pair<K, V>> out = new ArrayList<>(sizeOf(m.root));
    walk(m.root, n -> out.add(new Pair<>(n.key, n.value)));
    return out;
  }

  /** {@code Std.TreeMap.empty} for keys of kind {@code kind}. */
  public static <K, V> TreeMap<K, V> empty(String kind) {
    return new TreeMap<>(null, comparatorOf(kind));
  }

  /** {@code Std.TreeMap.ofList}: on a repeated key, the last value. */
  public static <K, V> TreeMap<K, V> of(String kind, List<Pair<K, V>> kvs) {
    TreeMap<K, V> m = empty(kind);
    for (Pair<K, V> kv : kvs) m = insert(m, kv.fst(), kv.snd());
    return m;
  }

  /** {@code Std.TreeSet.ofList}. */
  public static <K> TreeMap<K, Unit> setOf(String kind, List<K> xs) {
    TreeMap<K, Unit> m = empty(kind);
    for (K x : xs) m = insert(m, x, Unit.UNIT);
    return m;
  }

  public static <K, V> TreeMap<K, V> insert(TreeMap<K, V> m, K k, V v) {
    return new TreeMap<>(insert(m.root, k, v, m.cmp), m.cmp);
  }

  public static <K, V> TreeMap<K, V> erase(TreeMap<K, V> m, K k) {
    Node<K, V> r = erase(m.root, k, m.cmp);
    return r == m.root ? m : new TreeMap<>(r, m.cmp);
  }

  /** The value at {@code k}, or {@code null} (a map of {@code Option} values is refused, §3.3.1). */
  public static <K, V> V get(TreeMap<K, V> m, K k) {
    Node<K, V> n = find(m.root, k, m.cmp);
    return n == null ? null : n.value;
  }

  public static <K, V> V getD(TreeMap<K, V> m, K k, V d) {
    Node<K, V> n = find(m.root, k, m.cmp);
    return n == null ? d : n.value;
  }

  public static <K, V> boolean contains(TreeMap<K, V> m, K k) {
    return find(m.root, k, m.cmp) != null;
  }

  public static <K, V> int size(TreeMap<K, V> m) {
    return sizeOf(m.root);
  }

  public static <K, V> boolean isEmpty(TreeMap<K, V> m) {
    return m.root == null;
  }

  public static <K, V> List<Pair<K, V>> toList(TreeMap<K, V> m) {
    return entries(m);
  }

  public static <K, V> List<K> keys(TreeMap<K, V> m) {
    List<K> out = new ArrayList<>(sizeOf(m.root));
    walk(m.root, n -> out.add(n.key));
    return out;
  }

  public static <K, V> List<V> values(TreeMap<K, V> m) {
    List<V> out = new ArrayList<>(sizeOf(m.root));
    walk(m.root, n -> out.add(n.value));
    return out;
  }

  /** {@code foldl f init m}: {@code f acc k v} over the entries in key order. */
  public static <K, V, D> D foldl(Fn3<D, K, V, D> f, D init, TreeMap<K, V> m) {
    D acc = init;
    for (Pair<K, V> kv : entries(m)) acc = f.apply(acc, kv.fst(), kv.snd());
    return acc;
  }

  public static <K, D> D setFoldl(java.util.function.BiFunction<D, K, D> f, D init, TreeMap<K, Unit> m) {
    D acc = init;
    for (K k : keys(m)) acc = f.apply(acc, k);
    return acc;
  }

  public static <K, V> TreeMap<K, V> filter(BiPredicate<K, V> f, TreeMap<K, V> m) {
    List<Pair<K, V>> kept = new ArrayList<>();
    for (Pair<K, V> kv : entries(m)) if (f.test(kv.fst(), kv.snd())) kept.add(kv);
    return new TreeMap<>(build(kept, 0, kept.size()), m.cmp);
  }

  public static <K> TreeMap<K, Unit> setFilter(Predicate<K> f, TreeMap<K, Unit> m) {
    List<Pair<K, Unit>> kept = new ArrayList<>();
    for (K k : keys(m)) if (f.test(k)) kept.add(new Pair<>(k, Unit.UNIT));
    return new TreeMap<>(build(kept, 0, kept.size()), m.cmp);
  }

  public static <K, V> boolean all(TreeMap<K, V> m, BiPredicate<K, V> f) {
    for (Pair<K, V> kv : entries(m)) if (!f.test(kv.fst(), kv.snd())) return false;
    return true;
  }

  public static <K, V> boolean any(TreeMap<K, V> m, BiPredicate<K, V> f) {
    for (Pair<K, V> kv : entries(m)) if (f.test(kv.fst(), kv.snd())) return true;
    return false;
  }

  public static <K> boolean setAll(TreeMap<K, Unit> m, Predicate<K> f) {
    for (K k : keys(m)) if (!f.test(k)) return false;
    return true;
  }

  public static <K> boolean setAny(TreeMap<K, Unit> m, Predicate<K> f) {
    for (K k : keys(m)) if (f.test(k)) return true;
    return false;
  }

  /** Equal maps hold the same entries (the comparison is the key kind's, so it is not compared). */
  @Override
  public boolean equals(Object o) {
    return o instanceof TreeMap<?, ?> other && toList(this).equals(toList(other));
  }

  @Override
  public int hashCode() {
    return toList(this).hashCode();
  }

  /** The least key, or {@code null} for an empty map. */
  public static <K, V> K minKey(TreeMap<K, V> m) {
    if (m.root == null) return null;
    Node<K, V> n = m.root;
    while (n.left != null) n = n.left;
    return n.key;
  }

  /** The greatest key, or {@code null} for an empty map. */
  public static <K, V> K maxKey(TreeMap<K, V> m) {
    if (m.root == null) return null;
    Node<K, V> n = m.root;
    while (n.right != null) n = n.right;
    return n.key;
  }

}
