/* Independent all-graph audit, STRICTLY no pruning. n<=10. Requires nauty
   compiled with WORDSIZE=32. Grounding is not used: invert Laplacian + J
   by principal pivot transforms and verify A*adj(A) = det(A) I.
   Then check all hitting-time equations, local bounds, and the telescoping
   inequality on every graph. For n<=10 the augmented matrix has row norm
   <11 and all minors are bounded by 11^10; scaled values fit signed 64 bits.
   Use signed 128-bit products in comparing ratios and in pivot steps. */
#include "gtools.h"
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#if WORDSIZE != 32
#error "compile nauty with WORDSIZE=32"
#endif

#define LIMIT 10
#define CHECK(q) do {if(!(q)){fprintf(stderr,"audit failure: %s:%d: %s\n",__FILE__,__LINE__,#q);abort();}} while(0)
typedef int64_t I;
typedef __int128 W;
typedef uint32_t Mask;
#define MEMBERS(i,s) for(Mask bits##i=(s),i;bits##i && ((i=__builtin_ctz(bits##i)),1);bits##i&=bits##i-1)
#define BIT(i) (1u<<(i))
static inline int pop(Mask x){return __builtin_popcount(x);}
static inline I maximum(I a,I b){return a>b?a:b;}
static inline W maximum_wide(W a,W b){return a>b?a:b;}
static inline int C(int k){return k*(k-1)/2;}
static inline I reduce(I x,I y){while(y){I r=x%y;x=y;y=r;}return x;}

typedef struct {I kn,kd,dn,dd,mn,md;} Cap;
#include "audit_bounds.h"

static struct {
    int n,m,rank,used_edges;
    Mask adj[LIMIT],all;
    I den,H[LIMIT][LIMIT],R[LIMIT][LIMIT],sum_segments,upper,P[LIMIT+1];
} Z;
static uint64_t graphs,total_blocks,bridges,merged,checks,dist_checks;
typedef struct {I top,bot;uint64_t multiplicity;char g6[32];} Record;
static Record first={0,1,0,{0}},second={0,1,0,{0}};

static Mask component(Mask seen,Mask allowed){
    for(;;){
        Mask add=0;
        MEMBERS(u,seen) add|=Z.adj[u];
        Mask next=seen|(allowed&add);
        if(next==seen)return seen;
        seen=next;
    }
}
static void block(Mask mask){
    /* Split at any cut vertex and recurse on both sides, including that
       vertex on each side. Every resulting piece is a block. */
    int p=pop(mask),h=p-1;
    CHECK(p>=2);
    if(p>=3){
        MEMBERS(v,mask){
            Mask remain=mask^BIT(v);
            Mask side=component(remain&(-remain),remain);
            if(side!=remain){
                block(side|BIT(v));block(mask^side);return;
            }
        }
    }
    total_blocks++;
    int t=Z.n-p,weight[LIMIT]={0},sum=0;
    MEMBERS(i,mask){
        Mask allowed=(Z.all^mask)|BIT(i);
        weight[i]=(mask==Z.all)?1:pop(component(BIT(i),allowed));
        sum+=weight[i];
    }
    CHECK(sum==Z.n);
    if(p==2){
        int i=__builtin_ctz(mask),j=__builtin_ctz(mask^BIT(i));
        CHECK((Z.adj[i]&BIT(j)) && Z.R[i][j]==Z.den);
        I c=weight[i]*weight[j]*maximum(Z.H[i][j],Z.H[j][i]);
        int z=weight[i];
        CHECK(c<=(Z.P[z]-Z.P[z-1])*Z.den);
        Z.sum_segments+=c;
        bridges++;
        Z.used_edges++;
        return;
    }
    int twice=0,degree=Z.n,cross=0;
    I K=0,D=0,M=0,F=0,part=0,den=Z.den;
    MEMBERS(i,mask){
        int di=pop(Z.adj[i]&mask);
        if(di<degree)degree=di;
        twice+=di;
        I row=0;
        MEMBERS(j,mask){
            I r=Z.R[i][j];
            row+=r;
            if(j<=i)continue;
            CHECK((W)4*r*r<=(W)Z.H[i][j]*den && (W)4*r*r<=(W)Z.H[j][i]*den);
            CHECK(Z.H[i][j]>=2*den && Z.H[j][i]>=2*den);
            K+=r;
            M=maximum(M,r);
            if(Z.adj[i]&BIT(j))F+=r;
            cross+=(weight[i]-1)*(weight[j]-1);
            part+=weight[i]*weight[j]*maximum(Z.H[i][j],Z.H[j][i]);
        }
        D=maximum(D,row);
    }
    CHECK(F==h*den);
    int e=twice/2,ell=e-h,A=C(p)-e,delta=h-A>2?h-A:2;
    CHECK(ell>=1 && ell<=C(h) && degree>=delta);
    Z.rank+=ell;
    Z.used_edges+=e;
    Z.sum_segments+=part;
    for(int which=0;which<2;which++){
        Cap b=table[h][ell][which];
        CHECK(b.kd>0 && b.dd>0 && b.md>0);
        CHECK((W)K*b.kd<=(W)den*b.kn);
        CHECK((W)D*b.dd<=(W)den*b.dn);
        CHECK((W)M*b.md<=(W)den*b.mn);
        checks++;
    }
    /* Actual minimum degree in the local inequality, and the refined
       Cauchy subtraction computed from the actual K,D rather than caps. */
    MEMBERS(i,mask)MEMBERS(j,mask)if(i!=j)CHECK(Z.H[i][j]>=degree*den);
    I f=A?A:1;
    W d1=(W)degree*C(p)*f*den*den;
    if(A)d1=maximum_wide(d1,(W)degree*e*A*den*den+4*(W)(K-h*den)*(K-h*den));
    W d2=maximum_wide((W)degree*h*h*den*den,4*(W)D*D);
    I raw=2*Z.m*(K+t*D);
    CHECK((W)(raw+2*Z.m*M*cross-part)*f*h*den >= d1*h+d2*t*f);
    I E=raw-(I)(d1/(f*den))-t*(I)(d2/(h*den));
    Z.upper-=Z.P[h]*den-E;
}

static void rank_score(graph *g,I score,I den,int n){
    W above=(W)score*first.bot-(W)first.top*den;
    if(above==0){first.multiplicity++;return;}
    Record *at;
    if(above>0){second=first;at=&first;}
    else{
        W cmp=(W)score*second.bot-(W)second.top*den;
        if(cmp==0){second.multiplicity++;return;}
        if(cmp<0)return;
        at=&second;
    }
    I d=reduce(score,den);
    at->top=score/d;at->bot=den/d;at->multiplicity=1;
    const char *s=ntog6(g,1,n);
    int k=0;
    while(s[k] && s[k]!='\r' && s[k]!='\n'){CHECK(k<30);at->g6[k]=s[k];k++;}
    at->g6[k]=0;
}

void ht_visit(FILE *unused,graph *g,int n){
    (void)unused;
    CHECK(n>=6 && n<=LIMIT);
    graphs++;
    Z.n=n;
    Z.all=BIT(n)-1;
    int deg[LIMIT],edges=0;
    I a[LIMIT][LIMIT],u[LIMIT]={0};
    for(int i=0;i<n;i++){
        Z.adj[i]=0;deg[i]=pop(g[i]);
        for(int j=0;j<n;j++){
            int edge=(g[i] >> (31-j))&1;
            if(edge)Z.adj[i]|=BIT(j);
            a[i][j]=1-edge+(i==j?deg[i]:0);
        }
        CHECK(deg[i]==pop(Z.adj[i]));
        edges+=deg[i];
    }
    int m=edges/2;
    Z.m=m;
    I den=1;
    for(int k=0;k<n;k++){
        I pivot=a[k][k];CHECK(pivot>0);
        for(int i=0;i<n;i++)if(i!=k){
            I e=a[i][k];
            for(int j=0;j<n;j++)if(j!=k){
                W z=(W)pivot*a[i][j]-(W)e*a[k][j];
                I val=(I)(z/den);
                CHECK((W)val*den==z);
                a[i][j]=val;
            }
            a[i][k]=-e;
        }
        a[k][k]=den;den=pivot;
    }
    Z.den=den;
    I col[LIMIT]={0};
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        col[j]+=a[i][j];u[j]+=deg[i]*a[i][j];
    }
    I score=0,F=0,Wdist=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        I z=col[j]+deg[i]*a[i][j];
        MEMBERS(b,Z.adj[i])z-=a[b][j];
        CHECK(z==(i==j?den:0) && a[i][j]==a[j][i]);
        I r=a[i][i]+a[j][j]-2*a[i][j];
        I H=u[i]-u[j]+2*m*(a[j][j]-a[i][j]);
        Z.R[i][j]=r;Z.H[i][j]=H;
        CHECK((i==j && r==0 && H==0)||(i!=j && r>0 && H>=den));
        CHECK((W)H*den>=(W)r*r);
        if(i>j){
            CHECK(H+Z.H[j][i]==2*m*r);
            score+=maximum(H,Z.H[j][i]);
            if(Z.adj[i]&BIT(j))F+=r;
        }
    }
    CHECK(F==(n-1)*den);
    for(int i=0;i<n;i++){
        Mask reach=BIT(i),layer=BIT(i);
        for(int level=1;reach!=Z.all;level++){
            Mask add=0;
            MEMBERS(a1,layer)add|=Z.adj[a1];
            layer=add&~reach;
            CHECK(layer!=0);
            reach|=layer;
            MEMBERS(b,layer){
                if((int)b>i)Wdist+=level;
                CHECK(Z.H[i][b]>=level*den && Z.R[i][b]<=level*den);
                if(level==2 && pop(Z.adj[i]&Z.adj[b])>=2)CHECK(Z.R[i][b]<=den);
                I res=(Z.H[i][b]-den)*deg[i];
                MEMBERS(c,Z.adj[i])res-=Z.H[c][b];
                CHECK(res==0);
                dist_checks++;
            }
        }
    }
    CHECK(score<=(2*m*(n-1+Wdist-m)-Wdist)*den);
    rank_score(g,score,den,n);
    Z.P[0]=0;
    for(int i=1;i<n;i++){
        int r=i<n-i?i:n-i;
        Z.P[i]=Z.P[i-1]+(2*m-(2*r-1))*i*(n-i);
    }
    Z.upper=Z.P[n-1]*den;Z.sum_segments=0;Z.rank=Z.used_edges=0;
    block(Z.all);
    CHECK(Z.rank==m-(n-1) && Z.used_edges==m);
    CHECK(score<=Z.sum_segments);
    if(m>=need_edges[n]){
        CHECK(Z.sum_segments<=Z.upper);
        merged++;
    }
}

void ht_done(nauty_counter number,double cpu){
    CHECK(graphs==(uint64_t)number);
    printf("summary %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
        graphs,total_blocks,bridges,merged,checks,dist_checks);
    Record rec[2]={first,second};
    for(int i=0;i<2;i++){
        if(rec[i].multiplicity)
            printf("rank %" PRId64 " %" PRId64 " %" PRIu64 " %s\n",rec[i].top,rec[i].bot,rec[i].multiplicity,rec[i].g6);
    }
    (void)cpu;
}
