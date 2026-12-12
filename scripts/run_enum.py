"""Split nauty by residue, validate the totals and all maximizers independently."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction
from pathlib import Path
import json
import os
import subprocess
import sys
import time
import networkx as nx

BASE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE))
from check import index_and_bridge_checks

COUNTS={2:1,3:2,4:6,5:21,6:112,7:853,8:11117,9:261080,10:11716571,11:1006700565,12:164059830476}
EXE=BASE / '.work' / ('ht_enum.exe' if os.name=='nt' else 'ht_enum')
parser=argparse.ArgumentParser()
parser.add_argument('n',type=int,choices=sorted(COUNTS))
parser.add_argument('--workers',type=int,default=4)
parser.add_argument('--parts',type=int,default=16)
parser.add_argument('--resume',action='store_true')
args=parser.parse_args()
n=args.n
folder=BASE/'results'/f'enum_{n}'
folder.mkdir(parents=True,exist_ok=True)
def compute(i):
    rpt=folder/f'{i}_of_{args.parts}.txt'
    if not(args.resume and rpt.exists()):
        data=subprocess.run([str(EXE),'-qc',str(n),f'{i}/{args.parts}'],capture_output=True,check=True,
                            creationflags=(subprocess.BELOW_NORMAL_PRIORITY_CLASS|subprocess.CREATE_NO_WINDOW)
                             if os.name=='nt' else 0)
        assert not data.stderr,data.stderr
        tmp=rpt.with_suffix('.part')
        tmp.write_bytes(data.stdout)
        tmp.replace(rpt)
    lines=rpt.read_text(encoding='ascii').splitlines()
    assert lines[-1].startswith('edges ') and lines[-2].startswith('summary ')
    counts=list(map(int,lines[-2].split()[1:6]))
    hist=list(map(int,lines[-1].split()[1:]))
    assert len(hist)==67 and sum(hist)==counts[0]==sum(counts[1:4])
    assert len(lines)-2==counts[4]
    return i,counts,hist,lines[:-2]

start=time.monotonic()
parts=[]
with ThreadPoolExecutor(max_workers=args.workers) as pool:
    todo=[pool.submit(compute,i) for i in range(args.parts)]
    for fut in as_completed(todo):
        part=fut.result()
        parts.append(part)
        print(f'[{time.monotonic()-start:.1f}s] {len(parts)}/{args.parts} pieces ({sum(p[1][0] for p in parts)} graphs)',flush=True)
counts=list(map(sum,zip(*(p[1] for p in parts))))
hist=list(map(sum,zip(*(p[2] for p in parts))))
assert counts[0]==COUNTS[n]
best,q=max((index_and_bridge_checks(nx.lollipop_graph(k,n-k))[0],k) for k in range(2,n+1))
winners=[]
for i,_,_,hits in sorted(parts):
    for line in hits:
        tag,order,m,num,den,code=line.split()
        G=nx.from_graph6_bytes(code.encode('ascii'))
        value=Fraction(int(num),int(den))
        assert tag=='hit' and int(order)==len(G)==n
        assert int(m)==G.number_of_edges() and nx.is_connected(G)
        assert value==index_and_bridge_checks(G)[0] and value>=best
        winners.append(dict(part=i,edges=int(m),score=str(value),graph6=code,
                         is_best_lollipop=nx.is_isomorphic(G,nx.lollipop_graph(q,n-q))))
assert winners and any(w['is_best_lollipop'] for w in winners)
report=dict(n=n,total=counts[0],pruned_distance=counts[1],pruned_parallel=counts[2],exact=counts[3],
            best_lollipop=str(best),q=q,at_or_above=winners,
            hist_by_edge_count={j:c for j,c in enumerate(hist) if c>0},parts=args.parts)
(folder/'report.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in report.items() if k!='hist_by_edge_count'}))
