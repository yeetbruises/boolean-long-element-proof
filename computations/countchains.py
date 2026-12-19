import sys
from checks import group_closure, quotient_poset, w0perm
for n in range(6,13):
    G=group_closure([w0perm(n)],n)
    orbs,less=quotient_poset(n,G) if n<=10 else (None,None)
    if orbs is None: break
    # count chains by length via DP over elements sorted by rank
    order=sorted(range(len(orbs)),key=lambda i: -bin(next(iter(orbs[i]))).count('1'))
    from collections import defaultdict
    cnt=[defaultdict(int) for _ in orbs]  # cnt[i][L] = number of chains starting at i with L elements
    for i in order:
        cnt[i][1]=1
        for j in less[i]:
            for L,c in cnt[j].items(): cnt[i][L+1]+=c
    tot=defaultdict(int)
    for i in range(len(orbs)):
        for L,c in cnt[i].items(): tot[L]+=c
    print(n, len(orbs), [tot[L] for L in sorted(tot)], "total", sum(tot.values()), flush=True)
