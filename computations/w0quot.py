import sys
from poshom import *
def boolean_proper(n):
    el=[S for S in range(1,(1<<n)-1)]
    pos={S:i for i,S in enumerate(el)}
    less=[set() for _ in el]
    for i,S in enumerate(el):
        for j,T in enumerate(el):
            if S!=T and S&T==S: less[i].add(j)
    return el,less
def w0(S,n):
    return sum(1<<(n-1-i) for i in range(n) if S>>i&1)
def quotient_proper(n, perm):
    seen={}; orbs=[]
    for S in range(1,(1<<n)-1):
        o=frozenset({S,perm(S)})
        if o not in seen: seen[o]=len(orbs); orbs.append(o)
    less=[set() for _ in orbs]
    for i,A in enumerate(orbs):
        for j,B in enumerate(orbs):
            if i!=j and any(s&t==s and s!=t for s in A for t in B): less[i].add(j)
    return orbs,less
if __name__=="__main__":
    for n in range(2,int(sys.argv[1])+1):
        el,less=boolean_proper(n); fv,res=order_complex_homology(el,less,tag=f"B{n}")
        print(f"B_{n} proper part: {summarize(fv,res)}")
        orbs,less=quotient_proper(n,lambda S:w0(S,n)); fv,res=order_complex_homology(orbs,less,tag=f"Q{n}")
        print(f"B_{n}/w0 proper part ({len(orbs)} elems, f={fv[:3]}...{fv[-1]}): {summarize(fv,res)}",flush=True)
