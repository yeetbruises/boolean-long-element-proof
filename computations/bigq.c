// Homology of the order complex of the proper part of B_n/<sigma> for an involution sigma (default w0).
// Ranks of boundary maps mod p (p = 2 or 3 or other small prime) with top-down clearing.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n, NE, P;
static int elem_set[2048], elem_rank[2048];
static int perm[16];
static uint64_t lessbits[2048][32]; // up to 2048 elements
static int sigma_set(int S){int T=0; for(int i=0;i<n;i++) if(S>>i&1) T|=1<<perm[i]; return T;}
// chains storage per dimension
static uint16_t *CH[16]; static int64_t NC[16], CAP[16];
static void push_chain(int d, uint16_t *c){ if(NC[d]==CAP[d]){ CAP[d]=CAP[d]?CAP[d]*2:1024; CH[d]=realloc(CH[d],sizeof(uint16_t)*(d+1)*CAP[d]); if(!CH[d]){fprintf(stderr,"oom\n");exit(1);} } memcpy(CH[d]+(d+1)*NC[d],c,sizeof(uint16_t)*(d+1)); NC[d]++; }
static uint16_t cur[16];
static void dfs(int len){ push_chain(len-1,cur); int last=cur[len-1]; for(int j=last+1;j<NE;j++) if(lessbits[last][j>>6]>>(j&63)&1){ cur[len]=j; dfs(len+1);} }
static int cmpch(const uint16_t*a,const uint16_t*b,int L){ for(int i=0;i<L;i++){ if(a[i]!=b[i]) return a[i]<b[i]?-1:1;} return 0; }
static int64_t find(int d, const uint16_t *c){ int64_t lo=0,hi=NC[d]-1; while(lo<=hi){ int64_t m=(lo+hi)/2; int r=cmpch(CH[d]+(d+1)*m,c,d+1); if(!r) return m; if(r<0) lo=m+1; else hi=m-1;} return -1; }
typedef struct { uint32_t *r; uint8_t *v; int n, cap; } col_t;
static void cpush(col_t*c,uint32_t r,uint8_t v){ if(c->n==c->cap){ c->cap=c->cap?c->cap*2:8; c->r=realloc(c->r,4*c->cap); c->v=realloc(c->v,c->cap);} c->r[c->n]=r; c->v[c->n]=v; c->n++; }
static int inv_mod(int a){ for(int x=1;x<P;x++) if(a*x%P==1) return x; return 0; }
int main(int argc,char**argv){
  n=atoi(argv[1]); P=atoi(argv[2]); int k = argc>3? atoi(argv[3]) : n/2; // number of transpositions (i, n+1-i) among outer pairs
  for(int i=0;i<n;i++) perm[i]=i;
  for(int t=0;t<k;t++){ perm[t]=n-1-t; perm[n-1-t]=t; }
  // elements: orbit reps of proper nonempty subsets, ordered by rank then set value
  static int id_of[1<<16]; NE=0;
  for(int r=1;r<n;r++) for(int S=1;S<(1<<n)-1;S++){ if(__builtin_popcount(S)!=r) continue; int T=sigma_set(S); if(T<S) continue; elem_set[NE]=S; elem_rank[NE]=r; id_of[S]=NE; id_of[T]=NE; NE++; }
  memset(lessbits,0,sizeof lessbits);
  for(int i=0;i<NE;i++) for(int j=0;j<NE;j++){ if(elem_rank[i]>=elem_rank[j]) continue; int S=elem_set[i], wS=sigma_set(S), T=elem_set[j];
      if(((S&T)==S)||((wS&T)==wS)) lessbits[i][j>>6]|=1ULL<<(j&63); }
  for(int i=0;i<NE;i++){ cur[0]=i; dfs(1); }
  int D=0; while(NC[D+1]) D++;
  fprintf(stderr,"n=%d k=%d p=%d elements=%d f:",n,k,P,NE); for(int d=0;d<=D;d++) fprintf(stderr," %lld",(long long)NC[d]); fprintf(stderr,"\n");
  // ranks with clearing, top-down
  int64_t rank[16]; memset(rank,0,sizeof rank);
  uint8_t *cleared=NULL; // for current dim d: cleared[d-simplex index]
  for(int d=D; d>=1; d--){
    int64_t ncol=NC[d], nrow=NC[d-1];
    int64_t *piv=malloc(sizeof(int64_t)*nrow); for(int64_t i=0;i<nrow;i++) piv[i]=-1;
    col_t *cols=calloc(ncol,sizeof(col_t));
    uint8_t *nextclear=calloc(nrow,1);
    uint16_t face[16];
    for(int64_t j=0;j<ncol;j++){
      if(cleared && cleared[j]) continue;
      col_t *c=&cols[j]; const uint16_t *s=CH[d]+(d+1)*j;
      // build boundary column: faces sorted by row index; collect then sort small
      uint32_t rr[16]; uint8_t vv[16]; int m=0;
      for(int t=0;t<=d;t++){ int q=0; for(int u=0;u<=d;u++) if(u!=t) face[q++]=s[u]; int64_t idx=find(d-1,face); if(idx<0){fprintf(stderr,"face not found\n"); exit(1);} rr[m]=(uint32_t)idx; vv[m]=(uint8_t)((t%2)? (P-1)%P : 1%P); m++; }
      for(int a=1;a<m;a++){ uint32_t r0=rr[a]; uint8_t v0=vv[a]; int b=a-1; while(b>=0&&rr[b]>r0){ rr[b+1]=rr[b]; vv[b+1]=vv[b]; b--; } rr[b+1]=r0; vv[b+1]=v0; }
      for(int a=0;a<m;a++) if(vv[a]) cpush(c,rr[a],vv[a]);
      // reduce
      while(c->n>0){ uint32_t low=c->r[c->n-1]; int64_t q=piv[low]; if(q<0) break; col_t *b=&cols[q];
        int f=(int)((P - (int)c->v[c->n-1]) % P) * inv_mod(b->v[b->n-1]) % P; // c + f*b kills low
        col_t nc={0,0,0,0}; int x=0,y=0;
        while(x<c->n||y<b->n){
          if(y>=b->n||(x<c->n&&c->r[x]<b->r[y])){ cpush(&nc,c->r[x],c->v[x]); x++; }
          else if(x>=c->n||b->r[y]<c->r[x]){ int v=(f*b->v[y])%P; if(v) cpush(&nc,b->r[y],v); y++; }
          else { int v=(c->v[x]+f*b->v[y])%P; if(v) cpush(&nc,c->r[x],v); x++; y++; }
        }
        free(c->r); free(c->v); *c=nc; }
      if(c->n>0){ piv[c->r[c->n-1]]=j; rank[d]++; nextclear[c->r[c->n-1]]=1; }
      else { free(c->r); free(c->v); c->r=NULL; c->v=NULL; c->n=c->cap=0; }
    }
    for(int64_t j=0;j<ncol;j++){ free(cols[j].r); free(cols[j].v);} free(cols); free(piv);
    free(cleared); cleared=nextclear;
    fprintf(stderr,"  rank d=%d : %lld\n",d,(long long)rank[d]);
  }
  free(cleared);
  rank[0]= NC[0]>0 ? 1:0; // augmentation
  printf("n=%d k=%d p=%d reduced Betti mod p:",n,k,P);
  for(int d=0; d<=D; d++){ int64_t b=NC[d]-rank[d]-rank[d+1]; if(b) printf(" b%d=%lld",d,(long long)b); }
  printf("\n"); return 0;
}
