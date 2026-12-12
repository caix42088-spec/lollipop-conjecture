"""Run the optional, unpruned all-graph audit for n=6 through n=10."""
from fractions import Fraction as Q
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse,json,os,subprocess,sys
import networkx as nx

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT)]
from optimizer import answer
from check import index_and_bridge_checks
from check_census import check_data
EXE=ROOT/'.work'/('ht_audit.exe' if os.name=='nt' else 'ht_audit')
STATS=('graphs','block_instances','bridges','tested_telescope','resistance_profiles','directed_equations')
def valid(test,msg):
    if not test:raise ArithmeticError(msg)

def piece(n,i,count):
    p=subprocess.run([str(EXE),'-qc',str(n),f'{i}/{count}'],
        creationflags=(subprocess.BELOW_NORMAL_PRIORITY_CLASS|subprocess.CREATE_NO_WINDOW) if os.name=='nt' else 0,
        capture_output=True,encoding='ascii')
    valid(p.returncode==0 and not p.stderr,(n,i,p.returncode,p.stderr))
    lines=p.stdout.splitlines()
    valid(lines and lines[0].startswith('summary '),'missing summary')
    stats=list(map(int,lines[0].split()[1:]))
    valid(len(stats)==len(STATS),'bad summary')
    values={}
    for line in lines[1:]:
        tag,u,v,c,s=line.split()
        valid(tag=='rank','bad record')
        values[Q(int(u),int(v))]=(int(c),s)
    return i,stats,values,p.stdout

def run(workers):
    base=ROOT/'results'/'audit'
    base.mkdir(exist_ok=True)
    hist=check_data(10)
    data=[]
    for n in range(6,11):
        count=1 if n<10 else 24
        with ThreadPoolExecutor(max_workers=workers) as pool:
            parts=list(pool.map(lambda i:piece(n,i,count),range(count)))
        box={k:sum(p[1][j] for p in parts) for j,k in enumerate(STATS)}
        valid(box['graphs']==hist[n-6]['connected'],'incomplete geng list')
        valid(box['graphs']*n*(n-1)==box['directed_equations'],'incomplete equation count')
        valid(2*(box['block_instances']-box['bridges'])==box['resistance_profiles'],'missed profile')
        scores={}
        for i,stats,values,raw in parts:
            (base/f'{n}_{i}_of_{count}.txt').write_text(raw,encoding='ascii')
            for value,(num,code) in values.items():
                if value not in scores:scores[value]=[0,code]
                scores[value][0]+=num
        first,second=sorted(scores,reverse=True)[:2]
        q,t,value=answer(n)
        valid(value==first and scores[first][0]==1,'unexpected maximum')
        for name,v in (('maximum',first),('runner_up',second)):
            mult,code=scores[v]
            G=nx.from_graph6_bytes(code.encode('ascii'))
            measured,bridges=index_and_bridge_checks(G)
            valid(measured==v and len(G)==n and nx.is_connected(G),'independent equation check failed')
            if name=='maximum':valid(nx.is_isomorphic(G,nx.lollipop_graph(q,t)),'wrong graph')
            L=[p for p in range(2,n+1) if nx.is_isomorphic(G,nx.lollipop_graph(p,n-p))]
            box[name]=dict(score=str(v),count=mult,example=code,bridges=bridges,lollipop_p=L)
        data.append(dict(n=n,parts=count,**box))
        print(n,box['graphs'],box['directed_equations'],first,'runner-up:',second,flush=True)
    (base/'report.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    print('Passed unpruned checks on',sum(d['graphs'] for d in data),'connected graphs.')
    print('Directed equations',sum(d['directed_equations'] for d in data))
    print('Nonbridge block instances',sum(d['resistance_profiles'] for d in data)//2)
    print('Graphs in range of (4)',sum(d['tested_telescope'] for d in data))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,default=4)
    run(p.parse_args().workers)
