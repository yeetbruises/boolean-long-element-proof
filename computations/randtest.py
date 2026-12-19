# Stress test of Theorem 1 on random posets with an involution w:
# if (*) [P_{<=y} ∩ P_{<=wy} empty or has a max, for all y] holds, then H(Δ(P/w)) = H(Δ(P)/w).
import random, struct, subprocess, os, sys
from collections import defaultdict
from poshom import order_complex_homology, summarize, PRIMES
def closure(le, N):
    for k in range(N):
        for i in range(N):
            if le[i][k]:
                for j in range(N):
                    if le[k][j]: le[i][j]=True
def rand_wposet(N, nfix, density):
    # elements 0..N-1; w pairs (2t,2t+1) for t < (N-nfix)//2, rest fixed
    npair=(N-nfix)//2
    w=list(range(N))
    for t in range(npair): w[2*t],w[2*t+1]=2*t+1,2*t
    le=[[i==j for j in range(N)] for i in range(N)]
    pairs=[(a,b) for a in range(N) for b in range(N) if a!=b]
    random.shuffle(pairs)
    for a,b in pairs[:int(density*len(pairs))]:
        # try adding a<b and w(a)<w(b); reject if it creates a cycle (b<=a or wb<=wa) or a<=wa-type contradictions
        trial=[row[:] for row in le]
        trial[a][b]=True; trial[w[a]][w[b]]=True
        closure(trial,N)
        if any(trial[i][j] and trial[j][i] for i in range(N) for j in range(i+1,N)): continue
        le=trial
    return le,w
def star_holds(le,w,N):
    for y in range(N):
        common=[x for x in range(N) if le[x][y] and le[x][w[y]]]
        if common and not any(all(le[c][m] for c in common) for m in common): return False
    return True
def quotient(le,w,N):
    orbs=[]; idx={}
    for x in range(N):
        if x in idx: continue
        idx[x]=idx[w[x]]=len(orbs); orbs.append((x,w[x]))
    less=[set() for _ in orbs]
    for i,(a,_) in enumerate(orbs):
        for j,(b,wb) in enumerate(orbs):
            if i!=j and (le[a][b] or le[a][wb]): less[i].add(j)
    return orbs,less
def orbit_complex(le,w,N,tag):
    up={i:[j for j in range(N) if j!=i and le[i][j]] for i in range(N)}
    chains=[]
    def dfs(ch):
        chains.append(tuple(ch))
        for j in up[ch[-1]]: ch.append(j); dfs(ch); ch.pop()
    for i in range(N): dfs([i])
    oid={}; reps=[]
    for c in chains:
        if c in oid: continue
        wc=tuple(w[x] for x in c)
        oid[c]=oid[wc]=len(reps); reps.append(c)
    bydim=defaultdict(list)
    for k,c in enumerate(reps): bydim[len(c)-1].append(k)
    pos={}
    for d in bydim:
        for t,k in enumerate(bydim[d]): pos[k]=t
    D=max(bydim); fvec=[1]+[len(bydim[d]) for d in range(D+1)]
    ranks={p:{} for p in PRIMES}
    for d in range(D+1):
        fn=f"/tmp/rt_{tag}_{d}.bin"
        with open(fn,"wb") as fh:
            fh.write(struct.pack("<i",len(bydim[d])))
            for k in bydim[d]:
                c=reps[k]
                if d==0: fh.write(struct.pack("<iii",1,0,1)); continue
                acc=defaultdict(int)
                for i in range(d+1):
                    acc[pos[oid[c[:i]+c[i+1:]]]]+=(-1 if i%2 else 1)
                ent=[(r,v) for r,v in acc.items() if v]
                fh.write(struct.pack("<i",len(ent)))
                for r,v in ent: fh.write(struct.pack("<ii",r,v))
        for p in PRIMES: ranks[p][d]=int(subprocess.run(["./rank",fn,str(p)],capture_output=True,text=True).stdout)
        os.remove(fn)
    res={p:[fvec[d+1]-ranks[p].get(d,0)-ranks[p].get(d+1,0) for d in range(-1,D+1)] for p in PRIMES}
    return fvec,res
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
lo,hi=(int(sys.argv[3]),int(sys.argv[4])) if len(sys.argv)>4 else (6,13)
stats=defaultdict(int)
for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 300):
    N=random.randint(lo,hi); nfix=random.randint(0,3)
    if (N-nfix)%2: nfix+=1
    le,w=rand_wposet(N,nfix,random.uniform(0.05,0.35))
    st=star_holds(le,w,N)
    orbs,less=quotient(le,w,N)
    fa,ra=order_complex_homology(orbs,less,tag=f"rq{trial}"); a=summarize(fa,ra)
    fb,rb=orbit_complex(le,w,N,f"r{trial}"); b=summarize(fb,rb)
    same=(a==b)
    stats[(st,same)]+=1
    if st and not same: print("COUNTEREXAMPLE?", N, w, a, b, flush=True)
print("(star holds, homology same) -> count:", dict(stats))
