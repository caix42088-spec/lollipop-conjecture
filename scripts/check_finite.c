/* Independent integer verifier of the finite block comparisons (n >= 11).
   Build with clang or gcc, e.g. clang -O2 -std=c17 -ftrapv check_finite.c -o check_finite
   Unlike the Python certificate this visits every (N,h,ell) individually.
   Resistance upper bounds are rounded UP, penalties DOWN, in units of 1/DEN.
   No floating point, no adaptive bins, no reading of precomputed profiles.
*/
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>

typedef int64_t I;
typedef __int128 W;
typedef struct { I k, d, m; } Bound;
typedef struct { I a, b; } Fraction;
enum { H=144, LIMIT=3*H, RANK=H*(H-1)/2+1 };
static const I DEN=12*1048576LL;
#define ENSURE(b) do { if(!(b)){fprintf(stderr,"check failed at %s:%d: %s\n",__FILE__,__LINE__,#b);exit(1);} } while(0)
static inline I min(I a,I b){return a<b?a:b;}
static inline I max(I a,I b){return a>b?a:b;}
static inline I C(I k){return k*(k-1)/2;}
static inline I small(W a){ENSURE(a>=0 && a<=INT64_MAX);return (I)a;}
static inline I up(I a,I b){ENSURE(a>=0 && b>0);return (a*DEN+b-1)/b;}
static inline I square4(I a,I b){ENSURE(a>=0 && b>0);return small(4*(W)a*a/(b*DEN));}
static I S[LIMIT][LIMIT],T[LIMIT][LIMIT],Q[LIMIT][LIMIT];
static Fraction target[LIMIT];
static Bound blocks[H][RANK], connected[H][RANK];
static int64_t nb=0,nc=0;
static inline Bound meet(Bound a,Bound b){
    return (Bound){min(a.k,b.k),min(a.d,b.d),min(a.m,b.m)};
}
static void tables(void){
    for(I n=2;n<LIMIT;n++){
        for(I i=1;i<n;i++){
            I pairs=i*(n-i);
            S[n][i]=S[n][i-1]+pairs;
            T[n][i]=T[n][i-1]+(2*min(i,n-i)-1)*pairs;
            Q[n][i]=Q[n][i-1]+(2*i-1)*pairs;
        }
        if(n<11) continue;
        target[n]=(Fraction){0,1};
        for(I p=3;p<=n;p++){
            I t=n-p,h=p-1,c=C(p);
            if(p*(c-t+1)<2*t)continue;
            /* Sum the path edges, the two kinds of internal pairs, and
               h*t trips from a non-root to the attachment vertex. */
            I top=p*(2*(c+t)*S[n][t]-Q[n][t]+h*h*t)
                 +h*(p*h+4*t)+C(h)*(p*h+2*t);
            if((W)top*target[n].b>(W)p*target[n].a)target[n]=(Fraction){top,p};
        }
        ENSURE(target[n].a>0);
        I N=n-1;
        if(n<=25){
            for(I m=N;m<=C(n);m++){
                I Wp=S[n][N];
                if((W)(2*m*C(n)-Wp)*Wp*target[n].b < (W)target[n].a*C(n))continue;
                ENSURE(m>N);
                for(I i=1;i<N;i++)for(I j=1;i+j<N;j++)
                    ENSURE(4*m*i*j*(N-i-j)>=3*(T[n][i+j]-T[n][i]-T[n][j]));
            }
        } else if(n<=H){
            ENSURE((W)3*n*n*S[n][N]*target[n].b < (W)target[n].a*N);
        }
    }
}
static Bound path(I p){
    return (Bound){S[p][p-1]*DEN,C(p)*DEN,(p-1)*DEN};
}
static Bound spectrum(I p,I a,I k){
    I h=p-1;
    ENSURE(a>=0 && k>=0);
    if(a>=h) return path(p);
    k=min(k,a);
    /* One common denominator, including the complete-graph terms. */
    I z=p*(h-a);
    Bound b={h*DEN+up(2*a,h-a),up(2*h*(h-a)+p*k+2*a,z),
             up(2*(h-a)+(a?min(a+3,2*k+2):0),z)};
    return b;
}
static Bound elementary(I h,I a){
    I p=h+1;
    I m=min(up((p*p)/4,p),up(3*h+a,2*h));
    Bound b=meet((Bound){DEN*(p*p*p-p)/12,DEN*(p*p-1)/6,m},spectrum(p,a,a));
    b.k=min(b.k,h*DEN+a*b.m);
    b.d=min(b.d,h*b.m);
    return b;
}
static Bound block(I h,I ell);

static Bound general(I q,I rank){
    I u=q-1;
    ENSURE(1<=q && q<H && 0<=rank && rank<=C(u));
    if(rank==0) return path(q);
    if(rank>C(u-1))return block(u,rank);
    if(q>32 && C(u)-rank>3*q)return path(q);
    Bound *res=&connected[q][rank];
    if(res->m)return *res;
    nc++;
    Bound full=path(q);
    /* Apply the loss of a possible block, multiplied by rank/ell;
       take the maximum upper estimate for each coordinate. */
    for(I r=2;r<=u;r++){
        for(I ell=max(1,rank-C(u-r));ell<=min(rank,C(r));ell++){
            Bound v=block(r,ell);
            I k=S[q][r]*DEN-v.k-(u-r)*v.d;
            I d=C(r+1)*DEN-v.d;
            I m=r*DEN-v.m;
            ENSURE(k>=0 && d>=0 && m>=0);
            res->k=max(res->k,full.k-small((W)k*rank/ell));
            res->d=max(res->d,full.d-small((W)d*rank/ell));
            res->m=max(res->m,full.m-small((W)m*rank/ell));
        }
    }
    ENSURE(res->m>0 && res->d>0 && res->k>0);
    return *res;
}

static Bound block(I h,I ell){
    ENSURE(h>=2 && h<H && 1<=ell && ell<=C(h));
    Bound *res=&blocks[h][ell];
    if(res->m) return *res;
    nb++;
    I p=h+1,a=C(h)-ell;
    Bound base=elementary(h,a);
    if(!a){ *res=base;return base; }
    for(I degree=2;degree<=h;degree++){
        I k=h-degree;
        if(k>a || degree*p>2*(ell+h))continue;
        Bound b=meet(base,spectrum(p,a,k));
        Bound old=meet(general(h,ell+1-degree),spectrum(h,a-k,k));
        b.m=min(b.m,max(DEN,(p+5-2*degree)*(DEN/4)));
        b.m=min(b.m,old.m+up(p-degree,degree*h));
        I row=min(h*b.m,old.d+up(p-degree,degree));
        b.k=min(min(b.k,old.k+row),h*DEN+a*b.m);
        b.d=min(min(b.d,h*b.m),max(row,old.d+b.m));
        res->m=max(res->m,b.m);
        res->d=max(res->d,b.d);
        res->k=max(res->k,b.k);
    }
    ENSURE(res->k>=h*DEN && res->d>0 && res->m>0);
    return *res;
}

static int64_t comparisons=0,cliques=0,tails=0,refined=0;
static int below(I N,I h,I ell,Bound v,int strong,I first){
    I n=N+1,t=N-h,p=h+1,a=C(h)-ell,delta=max(2,h-a);
    I last=ell+C(t);
    if(first>last)return 1;
    I d1=delta*C(p)*DEN,d2=delta*h*DEN;
    if(strong && a>0){
        ENSURE(4*(v.k-h*DEN)<=DEN*a*p && 4*v.d<=DEN*h*p);
        d1=max(d1,delta*(ell+h)*DEN+square4(v.k-h*DEN,a));
        d2=max(d2,square4(v.d,h));
    }
    I gap=S[n][h]*DEN-v.k-t*v.d;
    I offset=T[n][h]*DEN-d1-t*d2;
    ENSURE(gap>0 && 2*N*gap>=offset && 3*v.m<=DEN*h);
    /* Delta(L) = V(L+1)-V(L), scaled by ell*DEN.
       Find first L with Delta(L)<=0 by bisection, without rounding the vertex. */
    I fixed=2*S[n][N]*DEN*ell-2*N*gap+offset;
    I left=first,right=last;
    while(left<right){
        I mid=(left+right)/2;
        if(fixed>2*gap*(2*mid+1))left=mid+1;
        else right=mid;
    }
    I L=left,twice=2*(N+L);
    W top=(W)(twice*S[n][N]-T[n][N])*ell*DEN-(W)L*(twice*gap-offset);
    return top*target[n].b < (W)target[n].a*DEN*ell;
}
int main(void){
    tables();
    for(I h=2;h<H;h++){
        I start=max(H,3*h);
        for(I ell=1;ell<=C(h);ell++){
            I a=C(h)-ell;
            Bound v=elementary(h,a);
            I gap=DEN*S[start+1][h]-v.k-(start-h)*v.d;
            ENSURE(4*gap>=3*DEN*start*ell);
            ENSURE(4*(C(h+1)*DEN-v.d)>=3*DEN*ell);
            tails++;
            for(I N=max(h,10);N<start;N++){
                comparisons++;
                if(below(N,h,ell,v,0,ell))continue;
                if(a==0){
                    I t=N-h,p=h+1,m=N+ell;
                    ENSURE(below(N,h,ell,v,0,ell+1));
                    ENSURE(2*t<=N+1 && p*(C(p)-t+1)>=2*t);
                    ENSURE(2*m*h*p>3*((h+4)*p+4*t));
                    cliques++;
                    continue;
                }
                refined++;
                if(!below(N,h,ell,block(h,ell),1,ell)){
                    fprintf(stderr,"unresolved N=%" PRId64 " h=%" PRId64 " ell=%" PRId64 "\n",N,h,ell);
                    return 2;
                }
            }
        }
    }
    ENSURE(comparisons==105657930);
    printf("ok: %" PRId64 " triples, %" PRId64 " gaps refined, %" PRId64
           " clique cases, %" PRId64 " tails, %" PRId64 " block and %" PRId64 " connected states\n",
           comparisons,refined,cliques,tails,nb,nc);
    return 0;
}
