// Column-reduction rank of a sparse integer matrix mod a prime p.
// Input (binary, little-endian int32): ncols, then for each column: len, then len pairs (row, val).
// Output: rank mod p.  Uses the standard "pivot = lowest row index" reduction.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct { int n, cap; int *r; int64_t *v; } col_t;
static int64_t P;
static int64_t md(int64_t a){ a%=P; if(a<0)a+=P; return a; }
static int64_t inv(int64_t a){ int64_t r=1,e=P-2; a=md(a); while(e){ if(e&1) r=(__int128)r*a%P; a=(__int128)a*a%P; e>>=1;} return r; }
static void push(col_t*c,int r,int64_t v){ if(c->n==c->cap){ c->cap=c->cap?2*c->cap:8; c->r=realloc(c->r,c->cap*sizeof(int)); c->v=realloc(c->v,c->cap*sizeof(int64_t)); } c->r[c->n]=r; c->v[c->n]=v; c->n++; }
// columns kept sorted by row ascending; pivot = last (max row)
static col_t addmul(col_t *a, col_t *b, int64_t f){ // a + f*b
  col_t c={0,0,0,0}; int i=0,j=0;
  while(i<a->n||j<b->n){
    if(j>=b->n || (i<a->n && a->r[i]<b->r[j])){ push(&c,a->r[i],a->v[i]); i++; }
    else if(i>=a->n || b->r[j]<a->r[i]){ int64_t v=md((__int128)f*b->v[j]%P); if(v) push(&c,b->r[j],v); j++; }
    else { int64_t v=md(a->v[i]+(__int128)f*b->v[j]%P); if(v) push(&c,a->r[i],v); i++; j++; }
  }
  return c;
}
static int cmpi(const void*x,const void*y){ int64_t a=*(int64_t*)x,b=*(int64_t*)y; return (a>b)-(a<b); }
int main(int argc,char**argv){
  P=atoll(argv[2]); FILE*f=fopen(argv[1],"rb"); int32_t nc; if(fread(&nc,4,1,f)!=1){printf("0\n");return 0;}
  int maxrow=0; col_t *cols=calloc(nc,sizeof(col_t));
  for(int k=0;k<nc;k++){ int32_t len; fread(&len,4,1,f); int64_t *tmp=malloc(sizeof(int64_t)*2*len);
    for(int t=0;t<len;t++){ int32_t r,v; fread(&r,4,1,f); fread(&v,4,1,f); tmp[2*t]=((int64_t)r<<1)>>1; tmp[2*t]=r; tmp[2*t+1]=v; if(r>maxrow)maxrow=r; }
    // sort pairs by row
    int64_t *pr=malloc(sizeof(int64_t)*len); for(int t=0;t<len;t++) pr[t]=((int64_t)tmp[2*t]<<32)|((uint32_t)(int32_t)tmp[2*t+1]);
    qsort(pr,len,sizeof(int64_t),cmpi);
    for(int t=0;t<len;t++){ int r=(int)(pr[t]>>32); int32_t v=(int32_t)(uint32_t)(pr[t]&0xffffffff); int64_t vv=md(v); if(vv) push(&cols[k],r,vv); }
    free(tmp); free(pr);
  }
  fclose(f);
  int *piv=malloc(sizeof(int)*(maxrow+1)); for(int i=0;i<=maxrow;i++) piv[i]=-1;
  int rank=0;
  for(int k=0;k<nc;k++){
    col_t *c=&cols[k];
    while(c->n>0){ int low=c->r[c->n-1]; int q=piv[low]; if(q<0) break;
      col_t *b=&cols[q]; int64_t fct=md(-(__int128)c->v[c->n-1]*inv(b->v[b->n-1])%P);
      col_t nc2=addmul(c,b,fct); free(c->r); free(c->v); *c=nc2; }
    if(c->n>0){ piv[c->r[c->n-1]]=k; rank++; }
  }
  printf("%d\n",rank); return 0;
}
