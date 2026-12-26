"""Optional independent diagnostic, separate from the formal proof.

Read the actual Lean matrices.  Attach a literal path to each eligible
labelled root, then solve the first-step systems on the *whole* resulting
graph by fraction-free elimination.  Neither the resistance formula nor
the witness generator is used.
"""
from ast import literal_eval
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from re import findall

folder=Path(__file__).resolve().parent

def check(b, msg):
    if not b:
        raise AssertionError(msg)

def exact(g):
    n=len(g)
    ids=range(n)
    h=[]
    for t in ids:
        # Ground target t. Eliminate over the integers using Bareiss.
        a=[[int(i==j) if i==t else sum(g[i])*int(i==j)-g[i][j]
            for j in ids]+[0 if i==t else sum(g[i])] for i in ids]
        last=1
        for k in ids:
            pivot=a[k][k]
            check(pivot>0,'singular system')
            for i in range(k+1,n):
                for j in range(k+1,n+1):
                    q,r=divmod(a[i][j]*pivot-a[i][k]*a[k][j],last)
                    check(not r,'nonintegral elimination')
                    a[i][j]=q
            last=pivot
        v=[F(0)]*n
        for i in reversed(ids):
            v[i]=(F(a[i][-1])-sum(a[i][j]*v[j] for j in range(i+1,n)))/a[i][i]
        h.append(v)
    return h

def attach(core,r,n):
    p=len(core)
    g=[row+[0]*(n-p) for row in core]+[[0]*n for _ in range(n-p)]
    for j in range(p,n):
        a=r if j==p else j-1
        g[j][a]=g[a][j]=1
    return g

def score(h):
    return sum(max(h[i][j],h[j][i]) for i in range(len(h)) for j in range(i))

def threshold(n):
    k=(n+isqrt(21*n*n))//10
    p=k+int(3*k-9<=n*n+n*k-5*k*k)
    g=[[int(i!=j and {i,j}!={0,1}) for j in range(p)] for i in range(p)]
    return score(exact(attach(g,0,n)))

def text(name):
    return (folder/name).read_text(encoding="utf-8-sig")

def run():
    pool={(int(p),int(f),int(j)):literal_eval(v.replace("true","1").replace("false","0"))
          for p,f,j,v in findall(r"def G(\d+)_(\d+)_(\d+) : Adj := (.+)",text('SparsePool.lean'))}
    expected=literal_eval("["+text('RecPrune.lean').split(":= [",1)[1].split("def small ",1)[0].strip())
    cells={(N,h,f) for N,cs in enumerate(expected,8) for h,f in cs if f<=5}
    unseen={(N,h,f,j) for N,h,f in cells for p,a,j in pool if h+1==p and a==f}
    allgraphs=len(unseen)
    tested=entries=0
    gaps=[]
    for N in sorted({N for N,h,f in cells}):
        n=N+1
        z=threshold(n)
        for a,b,c,d,v in findall(r"def w_core_(\d+)_(\d+)_(\d+)_(\d+) : List RootCode := (.+)",text(f"RootCases{N}.lean")):
            key=tuple(map(int,(a,b,c,d)))
            unseen.remove(key)
            _,h,f,j=key
            p=h+1
            t=n-p
            g=pool[p,f,j]
            codes=literal_eval(v)
            if min(map(sum,g))<2:
                check(not codes,key)
                continue
            tested+=1
            check(len(codes)==p,key)
            for r,(den,table) in enumerate(codes):
                full=attach(g,r,n)
                H=exact(full)
                check(den>0 and len(table)==p and all(len(row)==p for row in table),key)
                for i in range(p):
                    for l in range(p):
                        check(H[i][l]*den==table[i][l],(key,r,i,l))
                        entries+=1
                m=sum(map(sum,full))//2
                cost=sum((a+1)*(N-a)*(2*m-2*a-1) for a in range(t))
                cap=cost+score([row[:p] for row in H[:p]])+t*sum(max(H[r][i],H[i][r]) for i in range(p))
                value=score(H)
                check(value<=cap<z,(key,r,value,cap,z))
                gaps.append((z-cap,z-value,key,r))
    check(not unseen,unseen)
    print('cells',len(cells),'graphs',allgraphs,'eligible',tested,'roots',len(gaps),'entries',entries)
    print('smallest upper margin',min(gaps))
    print('smallest actual margin',min(gaps,key=lambda t:t[1]))

if __name__=='__main__':
    run()
