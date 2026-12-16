# Python perf after lists became cons cells (branch `proofs-e2e-python`)

tests/py/perf.py (seconds per call, `bench<TAB>n<TAB>seconds`), run 2026-12-16
on aarch64, 2 cores, nothing else running, alternating the two trees:
`old1..3.tsv` on origin/main 50aff2c8 (the baseline of ../python-baseline;
main has not changed the Python backend or runtime since), `new1..3.tsv` on
this branch at commit 5f944ebf. `compare.txt`: per benchmark, the median of
the three runs at the largest size both trees reached, new/old, and their
geometric mean (docs/costs.md, "Python's lists are cons cells").
