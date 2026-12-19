import sys
from checks import *
from poshom import summarize
N=int(sys.argv[1])
for n in range(3,N+1):
    G=group_closure([w0perm(n)],n); w=w0perm(n)
    allch=chains_of_boolean(n)
    bad=0; cnt=0; done=set()
    for y in range(1,(1<<n)-1):
        wy=perm_on_set(y,w)
        key=frozenset({y,wy})
        if key in done: continue
        done.add(key)
        ch=[c for c in allch if (c[-1]&~y)==0 or (c[-1]&~wy)==0]
        fv,res=orbit_complex_homology(ch,G,f"f{n}_{y}")
        s=summarize(fv,res); cnt+=1
        if s!=["all reduced homology zero"]: bad+=1; print("  NONACYCLIC fiber",n,bin(y),s)
    print(f"n={n}: checked {cnt} fibers K_y, non-acyclic: {bad}",flush=True)
