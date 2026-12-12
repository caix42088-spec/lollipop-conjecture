"""Cross-check the entire geng histogram by Burnside and an Euler product.
Only the standard library, no graph generation or graph-count database.
"""
from collections import Counter
from math import factorial,gcd,lcm
from pathlib import Path
import json

BASE=Path(__file__).resolve().parents[1]

def check(ok,why):
    if not ok:
        raise ArithmeticError(why)

def partitions(total,lower=1):
    if total==0:
        yield ()
    for i in range(lower,total+1):
        for tail in partitions(total-i,i):
            yield (i,)+tail

def histogram(n):
    # An invariant graph is a union of full orbits of unordered vertex pairs.
    acc=Counter()
    for cycles in partitions(n):
        z=1
        for i,c in Counter(cycles).items():
            z*=i**c*factorial(c)
        orbit=[]
        for k,a in enumerate(cycles):
            orbit+=[a]*((a-1)//2)
            if a%2==0:
                orbit.append(a//2)
            for b in cycles[:k]:
                orbit+=[lcm(a,b)]*gcd(a,b)
        check(sum(orbit)==n*(n-1)//2,'edge action')
        f=Counter({0:factorial(n)//z})
        for size in orbit:
            f.update({j+size:v for j,v in f.items()})
        acc.update(f)
    check(all(v%factorial(n)==0 for v in acc.values()),'Burnside divisibility')
    return Counter({j:v//factorial(n) for j,v in acc.items()})

def check_data(max_order=11):
    # A = generating series of unlabeled graphs by order and size.
    # A(x,y) = product_{i,j}(1-x^i*y^j)^(-C[i,j]) where C counts connected graphs.
    # B=x*d/dx log A, hence n*A_n = sum_{k=1}^n B_k A_{n-k}.
    A=[Counter({0:1})]
    B=[Counter()]
    C=[Counter()]
    out=[]
    for n in range(1,max_order+1):
        A.append(histogram(n))
        b=Counter({j:n*v for j,v in A[n].items()})
        for k in range(1,n):
            for j,u in B[k].items():
                for i,v in A[n-k].items():
                    b[i+j]-=u*v
        B.append(+b)
        for d in range(1,n):
            if n%d==0:
                for j,v in C[d].items():
                    b[j*(n//d)]-=d*v
        check(all(v>=0 and v%n==0 for v in b.values()),'Euler divisibility')
        C.append(Counter({j:v//n for j,v in b.items() if v>0}))
        if n<6:
            continue
        directory=BASE/'results'/f'enum_{n}'
        report=json.loads((directory/'report.json').read_text(encoding='utf8'))
        check(report['n']==n and report['total']==sum(C[n].values()),('order count',n))
        check(C[n]=={int(j):v for j,v in report['hist_by_edge_count'].items()},('histogram',n))
        check(len(report['at_or_above'])==1 and report['at_or_above'][0]['is_best_lollipop'],
              ('uniqueness',n))
        total=Counter()
        for i in range(report['parts']):
            data=(directory/f"{i}_of_{report['parts']}.txt").read_text(encoding='ascii').splitlines()
            sizes=list(map(int,data[-1].split()[1:]))
            check(sum(sizes)==int(data[-2].split()[1]),('piece',n,i))
            total.update({j:v for j,v in enumerate(sizes) if v})
        check(total==C[n],('raw output',n))
        out.append(dict(n=n,order_and_size_match=True,connected=sum(C[n].values()),
                        all_unlabeled=sum(A[n].values()),sizes_checked=len(C[n])))
    return out

if __name__=='__main__':
    print(json.dumps(check_data(),indent=2))
