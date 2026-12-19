#!/usr/bin/env bash
# Reproduce every computation reported in Section 7 of the paper.
# Requires gcc and python3 (standard library only).  Total time ~10 minutes on 2 cores.
set -e
cd "$(dirname "$0")"
mkdir -p results
gcc -O2 -w -o rank rank.c
gcc -O2 -march=native -w -o bigq bigq.c
echo "== (1) chain counts / f-vectors of Delta(P_n-bar), n=6..10"            ; python3 countchains.py              | tee results/01_chain_counts.txt
echo "== (2) homology of B_n-bar and of B_n-bar/w0, n=2..9 (mod 2, 3, 2^31-1)" ; python3 w0quot.py 8                  | tee results/02_homology_small_n.txt
python3 runq.py 9                                                              | tee -a results/02_homology_small_n.txt
echo "== (3) n=6..10 with the C engine (mod 2, 3; mod 5 for n=10)"
for n in 6 7 8 9 10; do for p in 2 3; do ./bigq $n $p 2>/dev/null; done; done  | tee results/03_homology_C_engine.txt
./bigq 10 5 2>/dev/null                                                         | tee -a results/03_homology_C_engine.txt
echo "== (4) geometric quotient Delta(B_n-bar)/w0 via the orbit chain complex"  ; python3 checks.py 8                  | tee results/04_geometric_quotient.txt
echo "== (5) fibres of phi are acyclic, n=3..7"                                 ; python3 fibers.py 7                  | tee results/05_fibres.txt
echo "== (6) all involutions of B_n (n<=7) and some non-involutions"           ; python3 general.py                   | tee results/06_other_groups.txt
echo "== (7) random posets with an involution"                                  ; python3 randtest.py 1 400 6 13       | tee results/07_random_posets.txt
python3 randtest.py 7 300 8 16                                                  | tee -a results/07_random_posets.txt
echo "== (8) Cohen-Macaulay check of all intervals (F_3, F_5, F_2), n<=7; F_3 for n=8"
python3 cmcheck.py 7                                                            | tee results/08_cohen_macaulay.txt
python3 cm8.py 8 3                                                              | tee -a results/08_cohen_macaulay.txt
echo "done"
