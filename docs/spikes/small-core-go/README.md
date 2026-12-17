# Faster Go numbers, for 0.9

`num-fast-path.patch` gives `Nat` and `Int` in the small core's Go runtime
(`rt/num.go`) short paths for small values. Measured on a loaded machine, the
geometric mean of new over old output went from 1.58 to 1.42. It is not applied:
the theorems about `num.go` do not cover the new functions yet, and nobody has
checked that each of them is still inlined.
