"""Exact polynomial positivity on closed boxes. Python stdlib only.

A polynomial is a map exponent tuple -> rational. On a box its coefficients
are converted to the tensor product Bernstein basis. If all coefficients are
positive then every value is positive. The sign test never uses floats.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, lcm

ZERO = (0,0,0)

def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


class Poly:
    def __init__(self,data):
        if isinstance(data,Poly):
            self.a = data.a
        elif isinstance(data,dict):
            self.a = {e:Q(c) for e,c in data.items() if c}
        else:
            if isinstance(data,float):
                raise TypeError("polynomial coefficients must be exact")
            self.a = {ZERO:Q(data)} if data else {}

    def __add__(self,b):
        z = defaultdict(Q,self.a)
        for e,c in Poly(b).a.items():
            z[e] += c
        return Poly(z)
    __radd__ = __add__
    def __neg__(self):
        return Poly({e:-c for e,c in self.a.items()})
    def __sub__(self,b):
        return self + (-Poly(b))
    def __rsub__(self,b):
        return (-self) + b
    def __mul__(self,b):
        z = defaultdict(Q)
        for e,c in self.a.items():
            for f,d in Poly(b).a.items():
                z[tuple(i+j for i,j in zip(e,f))] += c*d
        return Poly(z)
    __rmul__ = __mul__
    def __pow__(self,k):
        check(isinstance(k,int) and k>=0,"nonintegral exponent")
        val = Poly(1)
        for _ in range(k):
            val *= self
        return val
    def __truediv__(self,d):
        return self * Q(1,d)


X,Y,Z = (Poly({e:1}) for e in ((1,0,0),(0,1,0),(0,0,1)))

def convert(P, box):
    """Return integer multiples of the Bernstein coefficients (same positive scale)."""
    terms = Poly(P).a
    deg = tuple(max((e[i] for e in terms),default=0) for i in range(3))
    scale = lcm(*(a.denominator for a in terms.values()))
    a = {e:int(c*scale) for e,c in terms.items()}
    for axis,d in enumerate(deg):
        lo,hi = map(Q,box[axis])
        check(lo<=hi,"invalid interval")
        den = lcm(lo.denominator,hi.denominator)
        L,step = int(lo*den),int((hi-lo)*den)
        # At index i, the Bernstein coefficient of z^j on this interval
        # is sum_k C(j,k) L^(j-k) step^k C(i,k)/C(d,k) / den^j.
        # Multiply everything by d! den^d.
        M = [[den**(d-j)*sum(comb(j,k)*L**(j-k)*step**k*comb(i,k)
                             *factorial(k)*factorial(d-k)
                             for k in range(min(i,j)+1))
              for j in range(d+1)] for i in range(d+1)]
        new = defaultdict(int)
        for e,val in a.items():
            for i in range(d+1):
                f = e[:axis]+(i,)+e[axis+1:]
                new[f] += val*M[i][e[axis]]
        a = new
    return deg, {e:a.get(e,0) for e in product(*(range(k+1) for k in deg))}


def split(B,axis):
    """Exact de Casteljau bisection, with positive integer rescaling 2^degree."""
    deg,a=B
    d=deg[axis]
    if not d: return B,B
    left,right={},{}
    for e in a:
        if e[axis]!=0:
            continue
        line=[e[:axis]+(i,)+e[axis+1:] for i in range(d+1)]
        row=[a[k] for k in line]
        for i in range(d+1):
            left[line[i]]=row[0] << (d-i)
            right[line[d-i]]=row[-1] << (d-i)
            row=[u+v for u,v in zip(row,row[1:])]
    return (deg,left),(deg,right)


def certify(label,box,requirements,axes=(0,1,2),limit=24):
    """Each item in requirements is a list of alternatives. One must be >0.
    Different alternatives can succeed on different children of a subdivision.
    """
    roots=[[convert(P,box) for P in group] for group in requirements]
    leaves,depth=0,0
    stack=[(roots,0,box)]
    while stack:
        groups,k,region=stack.pop()
        todo=[]
        for group in groups:
            if any(min(coeff.values())>0 for _,coeff in group):
                continue
            check(k<limit and not all(max(c.values())<=0 for _,c in group),
                  f'{label} not certified at {region}, depth {k}')
            todo.append(group)
        if not todo:
            leaves+=1
            depth=max(k,depth)
            continue
        j=axes[k%len(axes)]
        L,H=region[j]
        mid=(L+H)*Q(1,2)
        children=[[],[]]
        for group in todo:
            pieces=[split(B,j) for B in group]
            for i in (0,1):
                children[i].append([v[i] for v in pieces])
        for i,interval in enumerate(((L,mid),(mid,H))):
            stack.append((children[i],k+1,region[:j]+(interval,)+region[j+1:]))
    return dict(check=label,leaves=leaves,depth=depth)
