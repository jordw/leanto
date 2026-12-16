# Link 2, self tail call loop: notes for the next step (2026-12-16)

- `lb.sh <Module>`: builds a dev module and prints its errors.
- cursorize (List.elem): the next pass to prove. Closures capture the whole
  environment (`.lambda` evaluates to `.fn ps ret body env`), so a relation
  between the cursor loop and the loop program needs either a lambda-free
  check on the loop body or a value relation up to closure environments.
  The environments differ in `x` (`xs` vs `xs.drop k`), in `i` (q only) and
  in the tail binding (p only), and scopes trim by length: relate them
  segment by segment, as TailLoopRel does with `L ++ ps.zip vs`.
- Lowered List.elem: `var i := index_zero; loop [if list_done x i then return
  false else let head := list_at x i; if beq a2 head then return true else
  i := index_add i 1; continue]`.
