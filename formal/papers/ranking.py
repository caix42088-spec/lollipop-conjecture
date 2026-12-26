"""Exact first two HT scores and best non-lollipop. Standard library, Python >=3.10."""
from fractions import Fraction as Q
from math import isqrt
from functools import cache
if __name__=='__main__':
    import sys
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parent))
from resistance import C, S, directed_T


def size(n):
    if not isinstance(n,int) or n<6:
        raise ValueError('expected an integer n >= 6')
    k=(n+isqrt(21*n*n))//10
    return k,n*n+n*k-5*k*k


def prediction(n):
    """A tuple of three (family, clique order) pairs, in order first, second, best outside L."""
    k,R=size(n)
    first=('L',k+int(R>=3*k-3))
    outside=('D',k+int(R>=3*k-9))
    if n==6:
        second=('L',2)
    elif n==7:
        second=('D',4)
    elif R<3*k-3:
        second=('L',k+1)
    elif R<6*k:
        second=('L',k)
    elif R<=10*k-n-2:
        second=('D',k+1)
    else:
        second=('L',k+2)
    return first,second,outside


def outward(n,p):
    """Expression (3). The appropriate direction must be checked before use."""
    t=n-p
    h=p-1
    return 2*(C(p)+t)*S(n,t)-directed_T(n,t)+C(p)*h+t*h*h+Q(t*h*(p+2),p)


def value(n,kind,p):
    """All tail orientations, including small cliques, by summing the needed corrections."""
    t=n-p
    if kind=='L' and 2<=p<=n:
        z=outward(n,p)
        x=C(p)-t
        gaps=[(p-1,Q(4*t,p))]
    elif kind=='D' and 4<=p<n:
        x=C(p)-1-t
        g=Q(4*t-3,p)+Q(2*t,p*(p-2))-1
        z=outward(n,p)-2*S(n,t)+p*t+2+Q((6*p-4)*t,p*(p-2))+(p-2)*max(0,-g)
        gaps=[(1,Q(4*t,p-2)),(p-2,g)]
    else:
        raise ValueError((n,kind,p))
    if 2*(x+1)>=max(y for _,y in gaps):
        return z
    # j is the farther tail position. i=0 denotes the attachment vertex.
    for j in range(1,t+1):
        q=min(j,max(0,-x-j))
        z+=2*(-j*(x+j)*q+x*q*(q-1)//2+(q-1)*q*(2*q-1)//6)
        z+=sum(c*max(0,y-2*j*(x+j)) for c,y in gaps)
    return z


@cache
def threshold(n):
    return value(n,*prediction(n)[2])


if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('orders',type=int,nargs='+')
    for n in cli.parse_args().orders:
        print('n =',n)
        for label,(kind,p) in zip(('first','second','best outside L'),prediction(n)):
            print(f'  {label:14} {kind}({n},{p})   HT = {value(n,kind,p)}')
