from checks import *
from poshom import order_complex_homology, summarize
import itertools
def test(n, gens, label):
    G=group_closure(gens,n)
    orbs,less=quotient_poset(n,G)
    fv,res=order_complex_homology(orbs,less,tag="gq")
    a=summarize(fv,res)
    fv2,res2=orbit_complex_homology(chains_of_boolean(n),G,"go")
    b=summarize(fv2,res2)
    print(f"n={n} {label:28s} |G|={len(G):3d}  Δ(Q̄): {a}   Δ(B̄)/G: {b}   {'SAME' if a==b else '*** DIFFERENT ***'}",flush=True)
for n in range(4,8):
    for k in range(1,n//2+1):
        p=list(range(n))
        for t in range(k): p[2*t],p[2*t+1]=p[2*t+1],p[2*t]
        test(n,[tuple(p)],f"involution, {k} transp.")
for n in range(3,8):
    test(n,[tuple((i+1)%n for i in range(n))],"cyclic rotation C_n")
for n in range(4,8):
    test(n,[tuple([1,2,0]+list(range(3,n)))],"3-cycle")
    test(n,[tuple([1,2,3,0]+list(range(4,n)))],"4-cycle")
    test(n,[tuple([1,0]+list(range(2,n))),tuple([0,1,3,2]+list(range(4,n)))],"Klein (12),(34)")
