"""Exact optimizer predicted by the proof manuscript. No floating point.
Examples: py optimizer.py 6 11 100 1000000
"""
import argparse
from math import isqrt
from fractions import Fraction

def sign_polynomial(n,p):
    return (2*n**3*(p-1)+n*(-12*p**3+6*p*p+10*p+2)
            +10*p**4-4*p**3-7*p*p-11*p-12)

def optimal_clique(n):
    if not isinstance(n,int) or n<6:
        raise ValueError("n must be an integer >= 6")
    p=(n+isqrt(21*n*n))//10
    return p+int(sign_polynomial(n,p)>=0)

def lollipop_value(n,p):
    """Index in the outward-dominant regime only."""
    t=n-p
    h=p-1
    c=p*h//2
    if t<0 or p<2 or p*(c-t+1)<2*t:
        raise ValueError("Outward-dominance condition fails")
    s=t*(t+1)*(3*n-2*t-1)//6
    d=(2*n+1)*t*(t+1)*(2*t+1)//6-2*(t*(t+1)//2)**2-n*t*(t+1)//2
    return 2*(c+t)*s-d+h*c+t*h*h+Fraction(t*h*(p+2),p)

def answer(n):
    p=optimal_clique(n)
    return p,n-p,lollipop_value(n,p)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int,nargs='+')
    for n in parser.parse_args().n:
        p,t,score=answer(n)
        print(f'n={n}   clique={p}   tail_edges={t}   HT={score}')
