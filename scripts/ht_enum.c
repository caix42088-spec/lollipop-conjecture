/* Direct geng callback. Tested with nauty 2.9.1 (-c, WORDSIZE=32).
   All eliminations and comparisons are integral; no tolerance or random pruning.
   For n<=12 all Laplacian minors are <= 12^11 by Hadamard (row norm <12).
   Bareiss products/subtractions fit signed 128 bits; minors fit signed 64.
   The final H numerators are <= 132*11*12^10 and HT numerator <= 66 times this. */
#include "gtools.h"
#include <inttypes.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdio.h>

#if WORDSIZE != 32
#error use WORDSIZE=32
#endif
#define NMAX 12
#define REQ(X) do { if (!(X)) {fprintf(stderr,"failed %s:%d %s\n",__FILE__,__LINE__,#X); abort();} } while(0)
typedef int64_t I;
typedef __int128 Wide;
typedef uint32_t Mask;
static uint64_t seen, discarded, discarded2, exact, hits, edges_hist[67];
static const I num[]={0,0,1,10,38,102,224,933,4354,7632,7595,11950,42697};
static const I den[]={1,1,1,1,1,1,1,2,5,5,3,3,7};
static inline unsigned pop(Mask x) {return __builtin_popcount(x);}
static inline int first(Mask x) {return __builtin_clz(x);}
static inline Mask bmask(int i) {return 0x80000000u >> i;}

static I gcd_pos(I a, I b) {while(b) {I c=a%b; a=b; b=c;} return a;}

static void direct(graph *g, int n, int m)
{
    ++exact;
    const int p=n-1;
    I a[NMAX][2*NMAX]={{0}}, potential[NMAX]={0};
    I H[NMAX][NMAX]={{0}};
    int degree[NMAX]={0};
    for(int i=0;i<n;++i){
        degree[i]=pop(g[i]);
        if(i==p) break;
        for(int j=0;j<p;++j) a[i][j]=i==j ? degree[i] : -(I)!!(g[i]&bmask(j));
        a[i][p+i]=1;
    }
    I det=1;
    for(int k=0;k<p;++k){
        I pivot=a[k][k];
        REQ(pivot>0);
        for(int i=0;i<p;++i) if(i!=k){
            I x=a[i][k];
            for(int j=k+1;j<2*p;++j){
                Wide w=(Wide)pivot*a[i][j]-(Wide)x*a[k][j];
                I y=(I)(w/det);
                REQ((Wide)y*det==w);
                a[i][j]=y;
            }
        }
        det=pivot;
    }
    /* b(i,j) is the grounded inverse scaled by the spanning-tree count. */
#define BB(i,j) ((i)==p || (j)==p ? (I)0 : a[(i)][p+(j)])
    for(int i=0;i<p;++i) for(int k=0;k<p;++k)
        potential[i]+=BB(i,k)*degree[k];
    I score=0;
    for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(i!=j){
        H[i][j]=potential[i]-potential[j]+2*m*(BB(j,j)-BB(i,j));
        REQ(H[i][j]>0 && H[i][j]<=(I)(2*m*(n-1))*det);
        if(i>j) score+=H[i][j]>H[j][i] ? H[i][j] : H[j][i];
    }
#undef BB
    /* Independent check for every target using the defining linear system. */
    for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(i!=j){
        I residual=(H[i][j]-det)*degree[i];
        for(Mask x=g[i];x;x&=x-1) residual-=H[31-__builtin_ctz(x)][j];
        REQ(residual==0);
    }
    if((Wide)score*den[n]>=(Wide)num[n]*det){
        ++hits;
        I z=gcd_pos(score,det);
        printf("hit %d %d %" PRId64 " %" PRId64 " %s",n,m,score/z,det/z,ntog6(g,1,n));
        fflush(stdout);
    }
}

void ht_visit(FILE *out, graph *g, int n)
{
    (void)out;
    REQ(n>=2 && n<=NMAX);
    ++seen;
    int twice=0;
    for(int i=0;i<n;++i) twice+=pop(g[i]);
    ++edges_hist[twice/2];
    /* R_uv <= distance, sum_{e in E} R_e = n-1 by Foster.
       Both directed hitting times >= distance.
       Thus HT <= 2m(n-1+W-m) - W. W = m+2*(N-m)+sum_{d>=3} #(dist>=d). */
    const Mask all=~(Mask)0 << (32-n);
    int W=n*(n-1)-twice/2;
    for(int i=0;i<n-1;++i){
        Mask layer=g[i], reached=layer|bmask(i), higher=(bmask(i)-1)&all;
        while((higher&~reached)!=0){
            Mask next=0;
            for(Mask z=layer;z;z&=z-1) next|=g[31-__builtin_ctz(z)];
            layer=next&~reached;
            REQ(layer!=0);
            reached|=layer;
            W+=pop(higher&~reached);
        }
    }
    int K=n-1+W-twice/2;
    if((twice*K-W)*den[n]<num[n]){++discarded;return;}
    /* Two common neighbours give two parallel paths of length 2.
       Replacing R<=2 by R<=1 is safe for each such nonedge. */
    for(int i=0;i<n-1;++i){
        Mask missing=(bmask(i)-1)&all&~g[i];
        for(;missing;missing&=missing-1){
            const Mask common=g[i]&g[31-__builtin_ctz(missing)];
            K-=!!(common&(common-1));
        }
    }
    if((twice*K-W)*den[n]<num[n]){++discarded2;return;}
    direct(g,n,twice/2);
}

void ht_done(nauty_counter nout, double cpu)
{
    REQ((uint64_t)nout==seen && discarded+discarded2+exact==seen);
    printf("summary %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %.3f\n",
           seen,discarded,discarded2,exact,hits,cpu);
    printf("edges");
    for(int i=0;i<67;i++) printf(" %" PRIu64,edges_hist[i]);
    printf("\n");
}
