import Lean

/-!
# Parallel chunk helpers for `leanto check`

Pure chunking of a list into contiguous, balanced chunks, plus a task
runner that evaluates one pure function per chunk on separate threads
(`Task.spawn`, core Lean only) and collects the results in chunk order.
Workers share their input read-only (an immutable hash set or map is
passed by reference, never copied per worker); only the per-chunk inputs
and outputs are theirs.

Determinism is by construction: chunks are contiguous slices in list
order, results are collected in chunk order, and every merge in
`Leanto.Machine` consumes them in that order, so the parallel search and
re-checks produce exactly what the sequential ones do. The worker count
is the machine's core count, overridable with `LEANTO_THREADS`
(`LEANTO_THREADS=1` selects the sequential path in the callers).
-/

namespace Leanto

/-- The number of parallel workers: `LEANTO_THREADS` if it parses to a
positive number (unparsable or `0` means the default), else the core
count (`/proc/cpuinfo`'s processor lines where that file exists, else
8), capped at 256 so a huge machine does not spawn unbounded tasks.
Read once, at module initialization. -/
initialize parWorkers : Nat ← do
  let fallback ← do
    try
      let text ← IO.FS.readFile ⟨"/proc/cpuinfo"⟩
      let n := (text.splitOn "\n").countP (·.startsWith "processor")
      pure (if n != 0 then n else 8)
    catch _ => pure 8
  match ← IO.getEnv "LEANTO_THREADS" with
  | some s =>
    match s.toNat with
    | 0 => pure (min fallback 256)
    | n => pure n
  | none => pure (min fallback 256)

/-- Split into chunks of `size` by repeated `take`/`drop`, `fuel` bounding
the recursion (`size = 0` still terminates: the fuel decreases). -/
def parChunksAux {α : Type} (size : Nat) : Nat → List α → List (List α)
  | 0, l => [l]
  | _ + 1, [] => []
  | fuel + 1, l => l.take size :: parChunksAux size fuel (l.drop size)

/-- The chunks of `l` at `size` each flatten back to `l`, for every fuel. -/
theorem par_flatten_chunksAux {α : Type} (size : Nat) :
    ∀ (fuel : Nat) (l : List α), (parChunksAux size fuel l).flatten = l := by
  intro fuel
  induction fuel with
  | zero => intro l; rfl
  | succ fuel ih =>
    intro l
    cases l with
    | nil => rfl
    | cons a t =>
      show ((a :: t).take size :: parChunksAux size fuel ((a :: t).drop size)).flatten = a :: t
      simp only [List.flatten_cons]
      rw [ih]
      exact List.take_append_drop size (a :: t)

/-- `l` in balanced contiguous chunks for `parWorkers` workers: one chunk
(no spawning) when sequential (`parWorkers ≤ 1`) or `l` is tiny, else about
`parWorkers` chunks of near-equal size. -/
def parChunksFor {α : Type} (l : List α) : List (List α) :=
  if parWorkers ≤ 1 || l.length ≤ 32 then
    match l with
    | [] => []
    | _ => [l]
  else
    let size := (l.length + parWorkers - 1) / parWorkers
    parChunksAux size l.length l

/-- The chunks for `parWorkers` flatten back to the list, whatever the
worker count is (the proof never needs its value). -/
theorem par_flatten_chunksFor {α : Type} (l : List α) :
    (parChunksFor l).flatten = l := by
  unfold parChunksFor
  split
  · cases l with
    | nil => rfl
    | cons a t => rfl
  · exact par_flatten_chunksAux _ _ l

/-- `(flatten css).all p` is every chunk's `all p`: chunking does not
change an `all` verdict. -/
theorem par_all_flatten {α : Type} (p : α → Bool) :
    ∀ css : List (List α), css.flatten.all p = css.all (fun c => c.all p) := by
  intro css
  induction css with
  | nil => rfl
  | cons c css ih =>
    simp only [List.flatten_cons, List.all_append, ih, List.all_cons]

/-- An `all` of conjunctions splits into the conjunction of the `all`s. -/
theorem par_all_and {α : Type} (p q : α → Bool) :
    ∀ l : List α, l.all (fun x => p x && q x) = (l.all p && l.all q) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

/-- `findMap` over a flattening is the first chunk's `findMap` that hits:
chunking does not change the first violation found. -/
theorem par_findMap_flatten {α β : Type} (f : α → Option β) :
    ∀ css : List (List α),
      css.flatten.findMap f = css.findMap (fun c => c.findMap f) := by
  intro css
  induction css with
  | nil => rfl
  | cons c css ih =>
    simp only [List.flatten_cons, List.findMap_append, ih]
    cases h : c.findMap f with
    | none => rfl
    | some b => rfl

/-- Evaluate `f` on each chunk: in place when there is at most one chunk,
else one spawned task per chunk, collected in chunk order. A chunk's
result depends only on the chunk (and read-only data `f` closes over),
so this is `css.map f` run in parallel. -/
def parMapTasks {α β : Type} (f : List α → β) (css : List (List α)) : List β :=
  if css.length ≤ 1 then css.map f
  else (css.map fun c => Task.spawn (fun _ => f c)).map Task.get

/-- Every chunk's `all p`, evaluated in parallel (`par_all_flatten` makes
this the sequential `all` over the flattened list). -/
def parAllTasks {α : Type} (p : α → Bool) (css : List (List α)) : Bool :=
  (parMapTasks (fun c => c.all p) css).foldr (· && ·) true

end Leanto
