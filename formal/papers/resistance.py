"""Certified upper bounds for K (Kirchhoff), D (maximal row sum), M (diameter).
Every number used for certification is an integer or a rational.
"""
from fractions import Fraction as Q
from functools import cache
from math import isqrt
from bernstein import check

def C(p):
    return p*(p-1)//2

def S(n,h):
    return h*(h+1)*(3*n-2*h-1)//6

def directed_T(n,h):
    # sum_{s<=h} (2s-1)s(n-s)
    return (2*n+1)*h*(h+1)*(2*h+1)//6-2*C(h+1)**2-n*C(h+1)

def T(n,h):
    # symmetric version, with 2*min(s,n-s)-1
    if 2*h<=n:
        return directed_T(n,h)
    return directed_T(n,n//2)+directed_T(n,(n-1)//2)-directed_T(n,n-1-h)

def cap(a,b):
    return tuple(min(x,y) for x,y in zip(a,b,strict=True))

def spectral(p,A,k):
    # k bounds the maximum degree of the complement with A edges.
    h=p-1
    check(A>=0 and k>=0,'negative complement parameter')
    if A>=h:
        return S(p,h),C(p),Q(h)
    k=min(k,A)
    return (h+Q(2*A,h-A),
            Q(2*h,p)+Q(p*k+2*A,p*(h-A)),
            Q(2,p)+Q(min(A+3,2*k+2) if A else 0,p*(h-A)))

@cache
def basic(h,A):
    # Valid simultaneously if the number of missing edges is at most A.
    p=h+1
    check(h>=2 and 0<=A<C(h),'invalid basic profile')
    R=min(Q((p//2)*((p+1)//2),p), Q(3,2)+Q(A,2*h))
    K,D,M=cap((min(h+A*R,Q(p**3-p,12)),min(h*R,Q(p*p-1,6)),R),
              spectral(p,A,A))
    return min(K,h+A*M),min(D,h*M),M

@cache
def connected(q,L):
    """Any connected graph of order q and cycle rank L. Decompose into blocks."""
    u=q-1
    check(0<=L<=C(u),'invalid connected profile')
    if not L:
        return S(q,u),C(q),Q(u)
    if L>C(u-1):
        return block(u,L)
    # A coarse profile is sufficient away from the dense boundary for large q.
    if q>32 and C(u)-L>3*q:
        return S(q,u),C(q),Q(u)
    # Each block has r+1 vertices and l surplus edges; the remaining
    # blocks have a combined surplus of at most C(u-r).
    dk=dd=dm=None
    for r in range(2,u+1):
        first=max(1,L-C(u-r))
        last=min(L,C(r))
        for l in range(first,last+1):
            K,D,M=block(r,l)
            a=Q(S(q,r)-K-(u-r)*D,l)
            b=Q(C(r+1)-D,l)
            c=Q(r-M,l)
            dk=a if dk is None else min(dk,a)
            dd=b if dd is None else min(dd,b)
            dm=c if dm is None else min(dm,c)
    check(dk is not None,'empty list of blocks')
    return S(q,u)-dk*L,C(q)-dd*L,u-dm*L

@cache
def block(h,l):
    """Bound K,D,M on 2-connected blocks by deletion of a minimum-degree vertex."""
    p=h+1
    A=C(h)-l
    base=basic(h,A)
    if not A:
        return base
    Kmax=Dmax=Mmax=0
    for d in range(max(2,h-A),2*(h+l)//p+1):
        k=h-d
        K,D,M=cap(base,spectral(p,A,k))
        # A shortest cycle through a nonedge with at most one common neighbour.
        M=min(M,max(1,Q(p-2*d+5,4)))
        # Delete the minimum-degree vertex.  The remaining graph is connected.
        Ko,Do,Mo=cap(connected(h,l-d+1),spectral(h,A-k,k))
        M=min(M,Q(1,d)+Mo-Q(d-1,d*h))
        # On zero-sum vectors the complement Laplacian is at most 2*k.
        gap=p-2*k
        if gap>0:
            K=min(K,h+Q(2*A,gap))
            D=min(D,Q(2*h,p)+Q(p*k+2*A,p*gap))
            M=min(M,Q(2,gap))
        if h<=17:
            # Longest cycle through the chosen row vertex. Every adjacent
            # pair lies on a cycle, and its resistance is at most h/p.
            D=min(D,d*min(M,Q(h,p))+(h-d)*M)
            D=min(D,max(sum(min(M,Q(j*(c-j),c)) for j in range(1,c))+
                    (p-c)*min(M,Q(c,4)) for c in range(3,p+1)))
        # Bound the sum of d distinct rows on the vertex-deleted graph.
        row_sum=Ko+C(d)*Mo-Q(2*C(h-d),h)
        Dv=min(D,h*M,Do+Q(p-d,d),Q(p-d,d)+row_sum/d)
        K=min(K,h+A*M,Ko+Dv)
        D=min(D,h*M,max(Dv,Do+M))
        Kmax=max(Kmax,K)
        Dmax=max(Dmax,D)
        Mmax=max(Mmax,M)
    check(Kmax>=h and Dmax>0 and Mmax>0,'empty degree range')
    return Kmax,Dmax,Mmax
