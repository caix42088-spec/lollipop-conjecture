"""Finite part of the lollipop comparison. Python >=3.10, standard library."""
from fractions import Fraction as Q
from functools import cache
from math import lcm
from collections import Counter
from bernstein import check
from resistance import C,S,directed_T,T,basic,block,connected
from large import H

FIRST=11

def score(n,p):
    """Attained lollipop value for the allowed p (orientation tested by target)."""
    t=n-p
    h=p-1
    m=C(p)+t
    return 2*m*S(n,t)-directed_T(n,t)+C(p)*h+t*h*h+Q(t*h*(p+2),p)

@cache
def target(n):
    # These candidates suffice for a lower bound, even if there were a better graph.
    return max((score(n,p),p) for p in range(3,n+1)
               if C(p)-n+p+1>0 and (C(p)-n+p+1)*p>=2*(n-p))

@cache
def profiles(h,A,refined):
    """Scale all coefficients to integers, without rounding."""
    p=h+1
    e=C(p)-A
    K,D,M=block(h,C(h)-A) if refined else basic(h,A)
    check(2*K<=S(p,h) and 2*D<=C(p) and 3*M<=h,'cycle bounds')
    delta=max(2,h-A)
    lossK=delta*C(p)
    lossD=delta*h
    if refined and A:
        check(4*(K-h)<=A*p and 4*D<=h*p,'monotonicity interval')
        lossK=max(lossK,delta*e+Q(4*(K-h)**2,A))
        lossD=max(lossD,Q(4*D**2,h))
    scale=lcm(*(x.denominator for x in (K,D,lossK,lossD)))
    return (scale, int(scale*K),int(scale*D),int(scale*lossK),int(scale*lossD))

def merging(n):
    # C_n is the largest ratio in the superadditivity estimate.
    N=n-1
    c=max(Q(T(n,a+b)-T(n,a)-T(n,b),a*b*(N-a-b))
          for a in range(1,N) for b in range(1,N-a))
    Z,_=target(n)
    for m in range(N,C(n)+1):
        if 4*m>=3*c and m>N:
            break
        W=S(n,N)
        check(2*m*W-Q(W*W,C(n))<Z,('small edge count',n,m))
    return c

def check_slice(h,N,counter,bad):
    """Test one (h,N). Partition the interval of missing edges into certified bins."""
    n=N+1
    t=N-h
    Sn,Sh=S(n,N),S(n,h)
    Tn,Th=T(n,N),T(n,h)
    Z,_=target(n)
    num,den=Z.numerator,Z.denominator
    def below(L0,Amax,refined=False,step=0):
        # For an interval [Amin,Amax] we use ell <= L0=C(h)-Amin.
        # Above L0 this enlarges the upper bound; below L0 replace L by L0 too.
        scale,k,d,dk,dd=profiles(h,Amax,refined)
        B=scale*Sh-k-t*d
        E=scale*Th-dk-t*dd
        check(B>0 and 2*N*B>=E,'loss must be nonnegative')
        # V(L) * (scale * L0) = (c0 + c1*L - 2*B*L^2)
        c0=(2*N*Sn-Tn)*scale*L0
        c1=2*Sn*scale*L0-2*N*B+E
        low,high=L0+step,L0+C(t)
        if low>high:
            return True
        # Closest integer to the vertex, projected onto the allowed interval.
        L=min(high,max(low,(c1+2*B)//(4*B)))
        top=c0+L*(c1-2*B*L)
        return top*den<num*scale*L0
    # Treat A=0 separately to allow equality with a lollipop.
    if not below(C(h),0):
        if not below(C(h),0,step=1):
            bad.append(('clique plus other blocks',n,h))
        p=h+1
        m=N+C(h)
        if not (2*t<=n and p*(C(p)-t+1)>=2*t
                and 2*m*h*p>3*((h+4)*p+4*t)):
            bad.append(('clique conditions',n,h))
        counter['clique_reductions']+=1
    stack=[(1,C(h)-1)] if h>=3 else []
    while stack:
        lo,hi=stack.pop()
        if below(C(h)-lo,hi):
            counter['basic_bins']+=1
        elif lo<hi:
            mid=(lo+hi)//2
            stack.extend(((lo,mid),(mid+1,hi)))
        else:
            counter['refined_points']+=1
            if not below(C(h)-lo,lo,True):
                bad.append(('nonclique',n,h,lo))
    counter['N_h_pairs']+=1
    counter['N_h_ell_triples']+=C(h)

def check_tail(h,start,counter):
    """For all N>=start prove B>=3*N*ell/4, by its intercept and slope."""
    stack=[(0,C(h)-1)]
    while stack:
        lo,hi=stack.pop()
        scale,k,d,_,_=profiles(h,hi,False)
        ell=C(h)-lo
        B=scale*S(start+1,h)-k-(start-h)*d
        if 4*B>=3*scale*start*ell and 4*(scale*C(h+1)-d)>=3*scale*ell:
            counter['tail_bins']+=1
        else:
            check(lo<hi,('tail',h,lo))
            mid=(lo+hi)//2
            stack.extend(((lo,mid),(mid+1,hi)))

def run(verbose=False,maxh=H-1):
    for n in range(FIRST,26):
        merging(n)
    # For 26<=n<=144 verify the edge threshold needed for merging.
    for n in range(26,H+1):
        threshold=Q(3*n*n,2*(n-1))
        check(2*threshold*S(n,n-1)<target(n)[0],('merging threshold',n))
    counts=Counter()
    failures=[]
    for h in range(2,maxh+1):
        start=max(H,3*h)
        check_tail(h,start,counts)
        for N in range(max(FIRST-1,h),start):
            check_slice(h,N,counts,failures)
        if verbose and (h<16 or h%10==0 or h==maxh):
            print('h',h,dict(counts),'resistance states',block.cache_info().currsize,
                  'exceptions',len(failures),failures[:3],flush=True)
    check(not failures,failures[:50])
    return dict(counts)

if __name__=='__main__':
    import sys
    print(run(True,int(sys.argv[1]) if len(sys.argv)>1 else H-1))
