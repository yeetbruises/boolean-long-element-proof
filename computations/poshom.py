import itertools, struct, subprocess, sys, os
from collections import defaultdict
PRIMES=[2,3,2147483647]
def order_complex_homology(elems, less, tag="x", maxdim=None):
    """elems: list; less[i]: set of j with elems[i] < elems[j]. Returns dict p-> list of reduced dims, plus f-vector."""
    n=len(elems)
    up=[sorted(less[i]) for i in range(n)]
    faces=defaultdict(list)  # dim -> list of tuples
    def dfs(ch):
        faces[len(ch)-1].append(tuple(ch))
        for j in up[ch[-1]]:
            ch.append(j); dfs(ch); ch.pop()
    for i in range(n): dfs([i])
    D=max(faces) if faces else -1
    idx={d:{f:k for k,f in enumerate(faces[d])} for d in faces}
    fvec=[1]+[len(faces[d]) for d in range(D+1)]
    ranks={p:{} for p in PRIMES}
    for d in range(0,D+1):
        fn=f"/tmp/bd_{tag}_{d}.bin"
        with open(fn,"wb") as fh:
            fh.write(struct.pack("<i",len(faces[d])))
            for f in faces[d]:
                if d==0:
                    fh.write(struct.pack("<iii",1,0,1))
                else:
                    ent=[]
                    for k in range(d+1):
                        g=f[:k]+f[k+1:]
                        ent.append((idx[d-1][g], -1 if k%2 else 1))
                    fh.write(struct.pack("<i",len(ent)))
                    for r,v in ent: fh.write(struct.pack("<ii",r,v))
        for p in PRIMES:
            out=subprocess.run(["./rank",fn,str(p)],capture_output=True,text=True).stdout.strip()
            ranks[p][d]=int(out)
        os.remove(fn)
    res={}
    for p in PRIMES:
        h=[]
        for d in range(-1,D+1):
            fd=fvec[d+1]
            rd=ranks[p].get(d,0)  # rank of boundary from dim d to d-1 (d=0: augmentation)
            rd1=ranks[p].get(d+1,0)
            h.append(fd-rd-rd1)
        res[p]=h  # index 0 is dim -1
    return fvec,res
def summarize(fvec,res):
    b=res[2147483647]; out=[]
    D=len(b)-2
    t={2:[0]*(D+2),3:[0]*(D+2)}
    for p in (2,3):
        prev=0
        for i in range(D+2):
            ti=res[p][i]-b[i]-prev
            t[p][i]=ti; prev=ti
    for i in range(D+2):
        if b[i] or t[2][i] or t[3][i]:
            out.append(f"H~_{i-1}: Z^{b[i]}"+(f" + (2-torsion x{t[2][i]})" if t[2][i] else "")+(f" + (3-torsion x{t[3][i]})" if t[3][i] else ""))
    return out if out else ["all reduced homology zero"]
