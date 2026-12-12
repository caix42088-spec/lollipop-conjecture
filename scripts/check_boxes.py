"""Second, independent positivity proof. Standard library only.

No import of proof/large.py or proof/bernstein.py. Construct the rational
functions from the unscaled graph parameters at *interior* nodes. For a
degree bound d, set y=(a+b*z)/(1+z), multiply by (1+z)^d and recover
all monomial coefficients by Lagrange interpolation from z=1,...,d+1.
Strict positivity of every coefficient implies strict positivity for
all z>=0 including the limit after division as z tends to infinity.
The tensor-product version also covers all faces of a closed box.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb,lcm
import json

def check(ok,why):
    if not ok:
        raise ArithmeticError(why)

def C(p):
    return p*(p-1)/2

def S(n,j):
    return j*(j+1)*(3*n-1-2*j)/6

def F(n):
    return n**4*(67*n/3125+Q(1,50))

def round_test(r,e):
    n=1/r
    p=14*n/25+e
    t=n-p
    q=2*(n*t*(t+1)*(2*t+1)/6-C(t+1)**2)-S(n,t)
    return [(2*(C(p)+t)*S(n,t)-q-F(n))/n**5]

def tail_test(r):
    N=1/r
    s=S(N+1,N)
    return [(F(N+1)-2*N*s-2*s**2/(3*N))/N**5]

def gap(x,v,w,small,near):
    h=1/w
    N=h/x
    n=N+1
    t=N-h
    A=v*h*h/2
    ell=C(h)-A
    M=3*A/(4*h)+Q(21,10)/h if small else Q(3,2)+A/(2*h)
    B=S(n,h)-h-M*(A+t*h)
    U=S(n,N)-2*B
    R=F(n)-2*(N+ell)*(S(n,N)-B)
    beta=B/(N*h*h)
    if near:
        return [beta, -U/N**3-Q(7,2000)]
    return [beta, R/N**5, -U/N**3, (4*B*R-2*ell*U**2)/(N**6*h**2)]

@cache
def matrix(d):
    # Column i is d! times the ith Lagrange basis polynomial, ascending order.
    columns=[]
    for i in range(1,d+2):
        a=[(-1)**(d+1-i)*comb(d,i-1)]
        for j in range(1,d+2):
            if j==i:
                continue
            a=[x-j*y for x,y in zip([0]+a,a+[0])]
        columns.append(a)
    return tuple(zip(*columns))

def all_values(box,degrees,func):
    # degree bounds: first lower test (5,5), tail (5);
    # beta (1,2,2), R/N^5 (5,3,5), -U/N^3 (3,2,2), last gap (6,5,7).
    coords=[range(d+1) for d in degrees]
    vals={}
    for idx in product(*coords):
        args=[]
        scale=1
        for i,(lo,hi),d in zip(idx,box,degrees,strict=True):
            z=i+1
            args.append((Q(lo)+Q(hi)*z)/(1+z))
            scale*=(1+z)**d
        output=func(*args)
        check(all(isinstance(v,Q) for v in output),'non-rational value')
        vals[idx]=[scale*v for v in output]
    # Clear positive denominators for each output polynomial separately.
    size=len(next(iter(vals.values())))
    den=[lcm(*(row[k].denominator for row in vals.values())) for k in range(size)]
    data={key:[v.numerator*(den[j]//v.denominator) for j,v in enumerate(row)]
          for key,row in vals.items()}
    for ax,d in enumerate(degrees):
        mat=matrix(d)
        for key in product(*coords):
            if key[ax]:
                continue
            keys=[key[:ax]+(i,)+key[ax+1:] for i in range(d+1)]
            cols=list(zip(*(data[key2] for key2 in keys)))
            for dst,row in zip(keys,mat):
                data[dst]=[sum(a*b for a,b in zip(row,col)) for col in cols]
    return [all(v>0 for v in col) for col in zip(*data.values())]

def run():
    check(all_values([(0,Q(1,145)),(-Q(1,2),Q(1,2))],(5,5),round_test)==[True],
          'lollipop lower')
    check(all_values([(0,Q(1,144))],(5,),tail_test)==[True],'tail')
    # The breakpoints are in thousandths. No adaptive subdivision.
    boxes=[
        ('left small',[0,505,520],[0,20,100]),
        ('left large',[0,520],[100,1000]),
        ('right small',[600,1000],[0,100]),
        ('right large',[600,700,900,1000],[100,350,550,750,1000]),
        ('middle small',[520,540,600],[60,100]),
        ('middle large',[520,570,600],[100,320,1000]),
        ('near',[520,600],[0,60])]
    result={'lollipop lower':'positive','tail':'positive'}
    for label,xs,vs in boxes:
        tests=[]
        for (a,b),(c,d) in product(zip(xs,xs[1:]),zip(vs,vs[1:])):
            small=d<=100
            near=label=='near'
            box=[(Q(a,1000),Q(b,1000)),(Q(c,1000),Q(d,1000)),(0,Q(1,144))]
            flags=all_values(box,(6,5,7),lambda x,v,w:gap(x,v,w,small,near))
            check(all(flags[:2]) and (near or any(flags[2:])),(label,box,flags))
            tests.append([a,b,c,d,'near' if near else ('negative slope' if flags[2] else 'quadratic')])
        result[label]=tests
    return result

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
