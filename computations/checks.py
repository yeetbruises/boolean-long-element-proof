import sys, struct, subprocess, os
from collections import defaultdict
from poshom import order_complex_homology, summarize, PRIMES
def perm_on_set(S, p):  # p: tuple images of 0..n-1
    T=0
    for i in range(len(p)):
        if S>>i&1: T|=1<<p[i]
    return T
def group_closure(gens, n):
    idp=tuple(range(n)); G={idp}; frontier=[idp]
    while frontier:
        new=[]
        for g in frontier:
            for h in gens:
                gh=tuple(h[g[i]] for i in range(n))
                if gh not in G: G.add(gh); new.append(gh)
        frontier=new
    return list(G)
def quotient_poset(n, G):
    seen={}; orbs=[]
    for S in range(1,(1<<n)-1):
        if S in seen: continue
        o=frozenset(perm_on_set(S,g) for g in G)
        for T in o: seen[T]=len(orbs)
        orbs.append(o)
    less=[set() for _ in orbs]
    for i,A in enumerate(orbs):
        s=next(iter(A))
        for j,B in enumerate(orbs):
            if i!=j and any((s&t)==s for t in B): less[i].add(j)
    return orbs,less
def chains_of_boolean(n, maxset=None):
    # all nonempty chains of proper nonempty subsets (optionally inside subsets of maxset)
    el=[S for S in range(1,(1<<n)-1) if (maxset is None or (S & ~maxset)==0)]
    up={S:[T for T in el if T!=S and (S&T)==S] for S in el}
    out=[]
    def dfs(ch):
        out.append(tuple(ch))
        for T in up[ch[-1]]:
            ch.append(T); dfs(ch); ch.pop()
    for S in el: dfs([S])
    return out
def orbit_complex_homology(chains, G, tag):
    # coinvariant chain complex: basis = G-orbits of chains (chains are G-closed set here)
    rep={}; orbit_id={}
    for c in chains:
        if c in orbit_id: continue
        imgs={tuple(perm_on_set(S,g) for S in c) for g in G}
        k=len(rep); rep[k]=c
        for d in imgs: orbit_id[d]=k
    bydim=defaultdict(list)
    for k,c in rep.items(): bydim[len(c)-1].append(k)
    D=max(bydim)
    pos={}
    for d in bydim:
        for t,k in enumerate(bydim[d]): pos[k]=t
    fvec=[1]+[len(bydim[d]) for d in range(D+1)]
    ranks={p:{} for p in PRIMES}
    for d in range(D+1):
        fn=f"/tmp/oc_{tag}_{d}.bin"
        with open(fn,"wb") as fh:
            fh.write(struct.pack("<i",len(bydim[d])))
            for k in bydim[d]:
                c=rep[k]
                if d==0:
                    fh.write(struct.pack("<iii",1,0,1)); continue
                acc=defaultdict(int)
                for i in range(d+1):
                    face=c[:i]+c[i+1:]
                    acc[pos[orbit_id[face]]]+= (-1 if i%2 else 1)
                ent=[(r,v) for r,v in acc.items() if v]
                fh.write(struct.pack("<i",len(ent)))
                for r,v in ent: fh.write(struct.pack("<ii",r,v))
        for p in PRIMES:
            ranks[p][d]=int(subprocess.run(["./rank",fn,str(p)],capture_output=True,text=True).stdout)
        os.remove(fn)
    res={}
    for p in PRIMES:
        res[p]=[fvec[d+1]-ranks[p].get(d,0)-ranks[p].get(d+1,0) for d in range(-1,D+1)]
    return fvec,res
def w0perm(n): return tuple(n-1-i for i in range(n))
if __name__=="__main__":
    N=int(sys.argv[1])
    for n in range(4,N+1):
        G=group_closure([w0perm(n)],n)
        ch=chains_of_boolean(n)
        fv,res=orbit_complex_homology(ch,G,f"g{n}")
        print(f"n={n} geometric quotient Δ(B̄n)/w0: {summarize(fv,res)}",flush=True)
