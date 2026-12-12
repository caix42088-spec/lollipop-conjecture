"""Check the saved enumeration records with no external libraries.

Decode graph6 examples, re-solve the defining equations for every saved
extremum (including all shards), and identify lollipops by peeling a path.
Does not repeat unsaved graph generation. Run scripts/run_enum.py and
scripts/run_audit.py to generate new records.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT),str(ROOT/'proof')]
from small import exact, adjacency
from optimizer import answer
from resistance import T, C
from bernstein import check

def is_connected(g, skip=None):
    seen = {0}
    todo = [0]
    for v in todo:
        for u in g[v]:
            if u not in seen and (min(u,v),max(u,v)) != skip:
                seen.add(u)
                todo.append(u)
    return len(seen)==len(g)

@cache
def measure(code):
    # Graph6 small-order convention: column-major strict upper triangle.
    n = ord(code[0])-63
    digits = [ord(s)-63 for s in code[1:]]
    check(6<=n<=11 and all(0<=s<64 for s in digits),('bad graph6',code))
    bits = [s >> k & 1 for s in digits for k in range(5,-1,-1)]
    check(len(digits)==(C(n)+5)//6 and not any(bits[C(n):]),('padding',code))
    edges = [(i,j) for j in range(n) for i in range(j) if bits[C(j)+i]]
    g = adjacency(n,edges)
    check(is_connected(g),('disconnected',code))
    bridges = sum(not is_connected(g,e) for e in edges)
    # For each possible clique size, repeatedly peel an end vertex.
    # Consecutive deletions must form a single path. The remainder must
    # have all possible edges. A path may be peeled from either end.
    def lollipop(p):
        if len(edges)!=C(p)+n-p:
            return False
        if n==p:
            return True
        for leaf in range(n):
            alive = set(range(n))
            v = leaf
            for _ in range(n-p):
                nexts = alive.intersection(g[v])
                if len(nexts)!=1:
                    break
                alive.remove(v)
                v = next(iter(nexts))
            else:
                if all(i in g[j] for i,j in combinations(alive,2)):
                    return True
        return False
    return n, len(edges), exact(g), bridges, [p for p in range(2,n+1) if lollipop(p)]

def verify_pruned(n):
    base = ROOT/'results'/f'enum_{n}'
    record = json.loads((base/'report.json').read_text(encoding='utf8'))
    p,_,value = answer(n)
    totals = [0]*5
    hits = []
    parts = record['parts']
    for i in range(parts):
        lines = (base/f'{i}_of_{parts}.txt').read_text(encoding='ascii').splitlines()
        row = lines[-2].split()
        check(row[0]=='summary' and lines[-1].startswith('edges '),('format',n,i))
        stats = list(map(int,row[1:6]))
        check(min(stats)>=0 and sum(stats[1:4])==stats[0] and stats[4]==len(lines)-2,('stats',n,i))
        totals = [x+y for x,y in zip(totals,stats,strict=True)]
        for line in lines[:-2]:
            tag,order,m,a,b,code = line.split()
            size,edges,v,bridges,cores = measure(code)
            check(tag=='hit' and n==int(order)==size and int(m)==edges,('hit',n,i))
            check(v==Fraction(int(a),int(b))==value and cores==[p] and bridges==n-p,('score',code))
            hits.append(dict(part=i,edges=edges,score=str(v),graph6=code,is_best_lollipop=True))
    fields = ['total','pruned_distance','pruned_parallel','exact']
    check(totals==[record[k] for k in fields]+[1] and hits==record['at_or_above'],('report',n))
    return totals[0]

STATS = ('graphs','block_instances','bridges','tested_telescope','resistance_profiles','directed_equations')
def verify_audit(n,record,connected):
    base = ROOT/'results'/'audit'
    parts = record['parts']
    sums = Counter()
    counts = Counter()
    examples = {}
    for i in range(parts):
        rows = (base/f'{n}_{i}_of_{parts}.txt').read_text(encoding='ascii').splitlines()
        stats = rows[0].split()
        check(stats[0]=='summary' and len(stats)==len(STATS)+1,('summary',n,i))
        chunk = dict(zip(STATS,map(int,stats[1:]),strict=True))
        check(min(chunk.values())>=0 and chunk['graphs']*n*(n-1)==chunk['directed_equations']
              and chunk['resistance_profiles']==2*(chunk['block_instances']-chunk['bridges']),
              ('audit counts',n,i))
        sums.update(chunk)
        prev = None
        check(1<=len(rows)<=3 and (not chunk['graphs'] or len(rows)>=2),('rank count',n,i))
        for row in rows[1:]:
            tag,a,b,c,code = row.split()
            size,_,v,_,_ = measure(code)
            check(tag=='rank' and size==n and v==Fraction(int(a),int(b)) and int(c)>0
                  and (prev is None or prev>v),('rank',n,i,code))
            prev = v
            counts[v] += int(c)
            examples.setdefault(v,code)
    check(sums['graphs']==connected and all(sums[s]==record[s] for s in STATS),('all counts',n))
    # Where is the merging inequality guaranteed? Derive from edge histograms.
    N = n-1
    c = max(Fraction(T(n,a+b)-T(n,a)-T(n,b),a*b*(N-a-b))
            for a in range(1,N) for b in range(1,N-a))
    hist = json.loads((ROOT/'results'/f'enum_{n}'/'report.json').read_text(encoding='utf8'))['hist_by_edge_count']
    check(sums['tested_telescope']==sum(x for m,x in hist.items() if 4*int(m)>=3*c),('telescope',n))
    first,second = sorted(counts,reverse=True)[:2]
    p,_,value = answer(n)
    check(first==value and counts[first]==1 and measure(examples[first])[-1]==[p],('winner',n))
    for key,v in [('maximum',first),('runner_up',second)]:
        code = examples[v]
        _,_,_,bridges,cores = measure(code)
        want = dict(score=str(v),count=counts[v],example=code,bridges=bridges,lollipop_p=cores)
        check(want==record[key],(key,n))
    return sums

def run():
    records = json.loads((ROOT/'results'/'audit'/'report.json').read_text(encoding='utf8'))
    check([d['n'] for d in records]==list(range(6,11)),'missing audit')
    sums = Counter()
    for n in range(6,12):
        count = verify_pruned(n)
        if n<=10:
            sums.update(verify_audit(n,records[n-6],count))
    return dict(**sums,runner_up=[r['runner_up']['score'] for r in records])

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
