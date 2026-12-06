---
section: Changed
---
- Go: big `rt.Nat`/`rt.Int` values (2^64 and above) keep their `big.Word`s
  in place instead of bytes that every operation copied in and out: big
  arithmetic is several times faster with a fifth of the allocation
  (Fibonacci(20,000): 60 → 19 ms, 139,357 → 19,912 allocations), the same as
  `math/big` with a new result per operation. `String()` on small values
  uses `strconv`. API and `==` unchanged (audit/go G15).
