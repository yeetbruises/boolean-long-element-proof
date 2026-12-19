import sys, time
from poshom import *
from w0quot import quotient_proper, w0
n=int(sys.argv[1]); t=time.time()
orbs,less=quotient_proper(n,lambda S:w0(S,n))
fv,res=order_complex_homology(orbs,less,tag=f"Q{n}")
print(f"n={n}: {len(orbs)} elems, f-vector {fv}, time {time.time()-t:.1f}s")
print("   ", summarize(fv,res), flush=True)
