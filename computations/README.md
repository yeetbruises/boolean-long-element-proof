# Computations

Independent numerical checks of the results in `../paper/quotient_long_element.pdf`.
They confirm the theorems for small cases; they are not part of the proof.

Run everything with `./run_all.sh` (needs `gcc` and `python3`, standard library only; about
10 minutes on two cores). Outputs go to `results/`.

| File | What it does |
|---|---|
| `rank.c` | Rank of a sparse integer matrix modulo a prime (column reduction). |
| `poshom.py` | Reduced homology of the order complex of a finite poset, via ranks of boundary matrices over `F_2`, `F_3` and `F_p`, `p = 2^31 − 1`; reports free rank and the number of 2- and 3-primary torsion summands (universal coefficients). |
| `w0quot.py`, `runq.py` | Homology of `Δ(B̄_n)` and `Δ(B̄_n/w_0)` for `n ≤ 9`. |
| `bigq.c` | Faster engine for `Δ(B̄_n/σ)` up to `n = 10` (43.7 million simplices), ranks mod `p` with clearing. Usage: `./bigq n p [k]` (`k` = number of 2-cycles; default `⌊n/2⌋`, i.e. `w_0`). |
| `countchains.py` | f-vectors of `Δ(P̄_n)`. |
| `checks.py` | Homology of the geometric quotient `|Δ(B̄_n)|/w_0` from the coinvariant (orbit) chain complex. |
| `fibers.py` | Checks that every fibre of the comparison map in Theorem A is acyclic (`n ≤ 7`). |
| `general.py` | Compares `Δ(B̄_n/G)` with `|Δ(B̄_n)|/G` for all involutions (`n ≤ 7`) and for some groups of order 3 and 4. |
| `randtest.py` | Random posets with an involution: tests Theorem A and the role of hypothesis (★). |
| `cmcheck.py`, `cm8.py` | Cohen–Macaulay check: homology of every open interval of `P_n` over `F_3`, `F_5`, `F_2`. |
