"""Check the exact optimizer against direction-by-direction costs on lollipops.
No import of the block estimates, no use of floating point.
"""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from optimizer import answer, sign_polynomial, lollipop_value

def check(test,where):
    if not test:
        raise ArithmeticError(where)

def by_pairs(n,p):
    # Distance a,b along the path is measured from the articulation vertex.
    # Cost out along a,b = (b-a)*(p*(p-1)+a+b); cost in = (b-a)*(2*t-a-b).
    h=p-1
    t=n-p
    twice=p*h
    # All costs below have been multiplied by p.
    total=h*(p*h+4*t)+h*(h-1)//2*(p*h+2*t)
    for a,b in combinations(range(t+1),2):
        total+=p*(b-a)*max(twice+a+b,2*t-a-b)
    for b in range(1,t+1):
        total+=h*max(p*(h+b*(twice+b)),p*(h+b*(2*t-b))+4*t)
    return Q(total,p)

def all_pairs(stop=120):
    count=0
    for n in range(6,stop+1):
        best=None
        winners=[]
        for p in range(2,n+1):
            v=by_pairs(n,p)
            count+=1
            if p*(p*(p-1)//2-(n-p)+1)>=2*(n-p):
                check(v==lollipop_value(n,p),('orientation',n,p))
            if best is None or v>best:
                best,winners=v,[p]
            elif v==best:
                winners.append(p)
        winner,tail,value=answer(n)
        check((best,winners)==(value,[winner]),('winner',n,best,winners))
    return count

def scan(max_order=3000):
    # For p>=ceil(n/2), n>=11 always orient outward.
    # Increment S_t,Q_t by their individual summands as the tail grows.
    count=0
    for n in range(11,max_order+1):
        s=q=0
        best=0
        den=1
        for t in range(n//2+1):
            p=n-t
            h=p-1
            s+=t*p
            q+=(2*t-1)*t*p
            c=p*h//2
            num=p*((2*c+2*t)*s-q+h*c+t*h*h)+t*h*(p+2)
            if t:
                # Difference is score(p+1) - score(p).
                g=sign_polynomial(n,p)
                check(6*(prev*p-num*(p+1))==g*p*(p+1)+12*n,('delta',n,p))
                check(g%6==0 and 0<2*n<p*(p+1),('tie',n,p))
            prev=num
            check(num*den!=best*p,('unexpected tie for lead',n,p))
            if num*den>best*p:
                best,den=num,p
            count+=1
        check(answer(n)==(den,n-den,Q(best,den)),('candidate',n,den))
    return count

if __name__=='__main__':
    print('all directions, 6..120:',all_pairs())
    print('outward region and adjacent identities, 11..3000:',scan())
