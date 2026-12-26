"""Untrusted witness generator. Lean checks all matrix entries and map images."""
from itertools import combinations,permutations,product
from collections import defaultdict
from pathlib import Path
from math import lcm
from fractions import Fraction
import sys

def canonical(m):
    n=len(m)
    colors=list(map(sum,m))
    for _ in range(n):
        keys=[(x,tuple(sorted(c for c,e in zip(colors,r) if e))) for x,r in zip(colors,m)]
        codes={a:i for i,a in enumerate(sorted(set(keys)))}
        c=[codes[a] for a in keys]
        if c==colors:break
        colors=c
    classes=[[i for i in range(n) if colors[i]==j] for j in sorted(set(colors))]
    def orders(c):
        if all(all(m[i][k]==m[j][k] for k in range(n) if k not in (i,j))
               for i,j in combinations(c,2)):return [tuple(c)]
        return permutations(c)
    def code(v):return tuple(tuple(m[i][j] for j in v) for i in v),v
    return min(code(sum(order,())) for order in product(*(orders(c) for c in classes)))

def grow(pool,n):
    new={}
    out=[]
    for m in pool:
        part=[]
        for r in product([0,1],repeat=n-1):
            a,p=canonical(((0,)+r,)+tuple((x,)+y for x,y in zip(r,m)))
            part.append((new.setdefault(a,len(new)),list(p)))
        out.append(part)
    return list(new),out

def lit(t):
    if type(t) in (list,tuple):return '['+','.join(map(lit,t))+']'
    return str(t)
def mat(t):return lit(t).replace('1','true').replace('0','false')
def nm(n,i):return f'G{n}_{i}'
def chain(proofs):
    return ''.join('first ('+p+') (' for p in proofs)+'finish'+')'*len(proofs)
def begin(src):
    return f"""import {src}
namespace Lollipop.Census
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
"""
def tables(n,pool,chains):
    prev=n-1
    lines=[begin('Census' if n==1 else f'Tables{prev}')]
    if n==1:lines.append('def G0_0 : Adj := []\ndef pool0 : List Adj := [G0_0]\ntheorem cover0 : Covers 0 pool0 := start')
    for i,g in enumerate(pool):lines.append(f'def {nm(n,i)} : Adj := {mat(g)}')
    lines.append(f'def pool{n} : List Adj := ['+','.join(nm(n,i) for i in range(len(pool)))+']')
    for i,cs in enumerate(chains):
        lines.append(f'theorem link{n}_{i} : Links {prev} pool{n} {nm(prev,i)} := by\n  refine ⟨{cs}, ?_⟩\n  decide +kernel')
    lines.append(f'theorem cover{n} : Covers {n} pool{n} := by\n  apply advance cover{prev}\n  exact '+chain([f'link{n}_{i}' for i in range(len(chains))]))
    lines.append(f'#print axioms cover{n}\nend Lollipop.Census\n')
    Path(f'Tables{n}.lean').write_text('\n'.join(lines),encoding='utf8')

def build(nmax):
    pool=[()]
    for n in range(1,nmax+1):
        pool,chains=grow(pool,n)
        print(n,len(pool),sum(map(len,chains)))
        tables(n,pool,chains)
    return pool

def solve(m):
    n=len(m)
    seen={0}
    for _ in range(n):
        seen|={j for i in seen for j in range(n) if m[i][j]}
    if len(seen)<n:return 0,[int(i in seen) for i in range(n)]
    rows=[]
    for t in range(n):
        a=[[Fraction(int(j==i) if i==t else sum(r)*int(i==j)-b)
            for j,b in enumerate(r)]+[Fraction(0 if i==t else sum(r))] for i,r in enumerate(m)]
        for j in range(n):
            a[j]=[x/a[j][j] for x in a[j]]
            for i in range(n):
                if i!=j:a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[j])]
        rows.append([r[-1] for r in a])
    d=lcm(*(b.denominator for row in rows for b in row))
    return d,[[int(x*d) for x in row] for row in rows]

def model(n,p,b):
    def f(i,j):
        if i>j:return f(j,i)
        return int(i!=j and ((j<p and not (b and i==0 and j==p-1)) or (j>=p and j==i+1)))
    return tuple(tuple(f(i,j) for j in range(n)) for i in range(n))

def label(p,b,v): return f"({p},{str(bool(b)).lower()},{v})"
def classes(n,pool):
    choices={6:[(4,0,448),(2,0,446),(3,0,444),(4,1,426)],
             7:[(4,0,933),(4,1,864)]}[n]
    vals={}; limits=choices[-1][2]
    lines=[begin(f'Tables{n}\nimport Classify')]
    lines.append(f"def targets{n} : List Label := ["+','.join(label(*a) for a in choices)+']')
    for (p,b,v) in choices:
        m=model(n,p,b)
        key,idx=canonical(m)
        vals[key]=(label(p,b,v),[idx.index(i) for i in range(n)])
        d,h=solve(m)
        lines.append(f'theorem example{n}_{v} : 2*HT (modelGraph {n} {p} {str(bool(b)).lower()} (by decide)) = ({v}:Rat) := by\n  exact achieves _ {d} {v} {lit(h)} (by decide +kernel)')
    low=0;hit=0;cut=0
    for i,m in enumerate(pool):
        d,h=solve(m)
        if not d:
            by=f'discard {mat(h)}'
            cut+=1
        elif m in vals:
            q,w=vals[m]
            by=f'tagged {d} {lit(h)} {w} {q}'
            hit+=1
        else:
            by=f'below {d} {lit(h)}'
            low+=1
        lines.append(f'theorem cert{n}_{i} : Certified {n} {limits} targets{n} {nm(n,i)} := by\n  apply {by}\n  decide +kernel')
    assert hit==len(vals)
    print(n,'high',hit,'low',low,'cut',cut)
    lines.append(f'theorem classification{n} {{V : Type}} {{A : V → V → Bool}} {{xs : List V}}\n    (g : Valid A xs) (h : xs.length = {n}) : Ranked {n} {limits} targets{n} g := by\n  refine lifted cover{n} ?_ g h\n  exact '+chain([f'cert{n}_{i}' for i in range(len(pool))]))
    lines.append(f'#print axioms classification{n}\nend Lollipop.Census\n')
    Path(f'Class{n}.lean').write_text('\n'.join(lines),encoding='utf8')
if __name__=='__main__':
    if sys.argv[1]=='cases':
        pool=[()]
        for n in range(1,8):
            pool,_=grow(pool,n)
            if n>=6:classes(n,pool)
    else:build(int(sys.argv[1]))
