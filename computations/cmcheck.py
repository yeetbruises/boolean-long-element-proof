# Check Cohen-Macaulayness of P_n = B_n/w0 over F_p: every open interval (x,y) (incl. bottom/top)
# must have reduced homology only in top degree rk(y)-rk(x)-2.
import sys, itertools
from collections import defaultdict
def betti_modp(elems_up, p):
    # elems_up: dict i -> sorted list of j>i (strict order within the interval); returns reduced betti list indexed by dim+1
    nodes=sorted(elems_up)
    faces=defaultdict(list)
    def dfs(ch):
        faces[len(ch)-1].append(tuple(ch))
        for j in elems_up[ch[-1]]:
            ch.append(j); dfs(ch); ch.pop()
    for i in nodes: dfs([i])
    if not faces: return {-1:1}
    D=max(faces); idx={d:{f:k for k,f in enumerate(faces[d])} for d in faces}
    rank={}
    for d in range(0,D+1):
        # rank of boundary d -> d-1 over F_p via incremental elimination
        if d==0: rank[0]=1 if faces[0] else 0; continue
        piv={}  # pivot row -> reduced row dict
        r=0
        for f in faces[d]:
            vec={}
            for k in range(d+1):
                g=f[:k]+f[k+1:]; vec[idx[d-1][g]]=(vec.get(idx[d-1][g],0)+(-1)**k)%p
            vec={a:b for a,b in vec.items() if b}
            while vec:
                lead=max(vec)
                if lead not in piv: piv[lead]=vec; r+=1; break
                pv=piv[lead]; c=vec[lead]*pow(pv[lead],p-2,p)%p
                for a,b in pv.items():
                    nv=(vec.get(a,0)-c*b)%p
                    if nv: vec[a]=nv
                    else: vec.pop(a,None)
        rank[d]=r
    out={}
    out[-1]=1-rank[0]
    for d in range(0,D+1):
        out[d]=len(faces[d])-rank.get(d,0)-rank.get(d+1,0)
    return out
def run(n,p):
    w=lambda S: sum(1<<(n-1-i) for i in range(n) if S>>i&1)
    orbs=[]; seen=set()
    for S in range(0,1<<n):
        if S in seen: continue
        seen|={S,w(S)}; orbs.append((S,w(S)))
    rk=[bin(o[0]).count('1') for o in orbs]
    def lt(a,b):
        S,wS=orbs[a]; T,wT=orbs[b]
        return rk[a]<rk[b] and ((S&T)==S or (wS&T)==wS)
    N=len(orbs); LT=[[lt(a,b) for b in range(N)] for a in range(N)]
    bad=0; tot=0
    for x in range(N):
        for y in range(N):
            if not LT[x][y]: continue
            inside=[z for z in range(N) if LT[x][z] and LT[z][y]]
            up={z:[u for u in inside if LT[z][u]] for z in inside}
            b=betti_modp(up,p); top=rk[y]-rk[x]-2; tot+=1
            low={d:v for d,v in b.items() if v and d<top}
            if low: bad+=1; 
            if low and bad<=3: print("   non-CM interval:",orbs[x],orbs[y],"betti",dict((d,v) for d,v in b.items() if v),"top",top)
    print(f"n={n} p={p}: intervals checked {tot}, violating CM: {bad}",flush=True)
if __name__=="__main__":
  for n in range(2,int(sys.argv[1])+1):
    for p in (3,5,2):
        run(n,p)
