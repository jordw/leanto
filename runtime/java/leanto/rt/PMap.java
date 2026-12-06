package leanto.rt;

import java.util.AbstractMap;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.locks.StampedLock;
import java.util.function.BiConsumer;
import java.util.function.Consumer;
import java.util.function.Function;

/**
 * One version of a {@code Std.HashMap} (docs/design.md §3.4, "Map updates"). The newest version of
 * a line of updates holds the entries in a {@link HashMap}; an update changes that map in place,
 * hands it to the new version and leaves the old version a note of how to undo the change. So a map
 * updated in a loop, through a structure field or across calls costs what Lean's does (Lean updates
 * in place when nothing else holds the map). Reading an older version first gives it its own copy,
 * which is what every update cost before. Iteration runs over a copy. The versions of one line
 * share a lock, so threads may share them as they would any immutable value. Unmodifiable: the
 * {@link Map} mutators throw.
 */
// NonApiType: the versions share one HashMap (its clone is the copy), in private members only
@SuppressWarnings("NonApiType")
public final class PMap<K, V> extends AbstractMap<K, V> {
  /** A key, whether it was present, and its value then. */
  private record Undo<K, V>(K key, boolean had, V value) {}

  /** Changes made by {@link #edit}: set and delete entries. */
  public interface Edit<K, V> {
    void apply(BiConsumer<K, V> set, Consumer<K> delete);
  }

  private final StampedLock lock;
  // newest version: its entries; otherwise null
  private HashMap<K, V> data;
  // otherwise: the next version, and what to restore (last first) to get this one from it
  private PMap<K, V> next;
  private List<Undo<K, V>> undo;

  private PMap(HashMap<K, V> data, StampedLock lock) {
    this.data = data;
    this.lock = lock;
  }

  /** A map holding {@code data}, which nothing else may hold. */
  static <K, V> PMap<K, V> of(HashMap<K, V> data) {
    return new PMap<>(data, new StampedLock());
  }

  /** This version's entries, held by it alone (call with the write lock held). */
  private HashMap<K, V> own() {
    if (data != null) return data;
    List<List<Undo<K, V>>> undos = new ArrayList<>();
    PMap<K, V> v = this;
    while (v.data == null) {
      undos.add(v.undo);
      v = v.next;
    }
    HashMap<K, V> d = new HashMap<>(v.data);
    for (int i = undos.size() - 1; i >= 0; i--) {
      List<Undo<K, V>> u = undos.get(i);
      for (int j = u.size() - 1; j >= 0; j--) {
        Undo<K, V> x = u.get(j);
        if (x.had()) d.put(x.key(), x.value());
        else d.remove(x.key());
      }
    }
    data = d;
    next = null;
    undo = null;
    return d;
  }

  private <R> R read(Function<HashMap<K, V>, R> f) {
    long s = lock.readLock();
    try {
      if (data != null) return f.apply(data);
    } finally {
      lock.unlockRead(s);
    }
    long w = lock.writeLock();
    try {
      return f.apply(own());
    } finally {
      lock.unlockWrite(w);
    }
  }

  /**
   * {@code m} changed by {@code f}: in place when {@code m} is a {@code PMap} (which keeps a note to
   * undo it), otherwise on a copy.
   */
  public static <K, V> Map<K, V> edit(Map<K, V> m, Edit<K, V> f) {
    if (!(m instanceof PMap<K, V> old)) {
      HashMap<K, V> d = new HashMap<>(m);
      f.apply(d::put, d::remove);
      return of(d);
    }
    long w = old.lock.writeLock();
    try {
      HashMap<K, V> d = old.own();
      List<Undo<K, V>> u = new ArrayList<>(1);
      f.apply(
          (k, v) -> {
            u.add(new Undo<>(k, d.containsKey(k), d.get(k)));
            d.put(k, v);
          },
          k -> {
            u.add(new Undo<>(k, d.containsKey(k), d.get(k)));
            d.remove(k);
          });
      PMap<K, V> out = new PMap<>(d, old.lock);
      old.data = null;
      old.next = out;
      old.undo = u;
      return out;
    } finally {
      old.lock.unlockWrite(w);
    }
  }

  @Override
  public int size() {
    return read(HashMap::size);
  }

  @Override
  public boolean isEmpty() {
    return read(HashMap::isEmpty);
  }

  @Override
  public boolean containsKey(Object k) {
    return read(d -> d.containsKey(k));
  }

  @Override
  public V get(Object k) {
    return read(d -> d.get(k));
  }

  @Override
  public V getOrDefault(Object k, V dflt) {
    return read(d -> d.getOrDefault(k, dflt));
  }

  @Override
  public Set<Map.Entry<K, V>> entrySet() {
    return Collections.unmodifiableMap(read(d -> new HashMap<>(d))).entrySet();
  }
}
