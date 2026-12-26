"""Regenerate exact grounded hitting-time numerators. All entries and
coverage are independently checked in Lean by RootTest and RootSound."""
from generate import solve,lit
from sparsegen import pool
from math import gcd
from functools import reduce
from pathlib import Path
from midgen import C,S,Q,target

def witness(N,h,a,G):
    n=h+1
    if min(map(sum,G))<2:
        return []
    t=N-h
    e=C(n)-a
    d,H=solve(G)
    def R(i,j):return H[i][j]+H[j][i]
    res=[]
    for r in range(n):
        # H is target-major. 2e*d*R_ij is H_ij+H_ji here.
        A=[[2*e*H[j][i]+t*(R(i,j)+R(j,r)-R(i,r)) for i in range(n)] for j in range(n)]
        g=reduce(gcd,[2*e*d]+sum(A,[]))
        B=[[x//g for x in row]for row in A]
        res.append('('+str(2*e*d//g)+','+lit(B)+')')
    return res

def main():
    cases=[[(4,2),(4,3),(5,2),(5,3),(5,4),(5,5)],
        [(5,2),(5,3),(5,4),(6,4)],[(5,2),(5,3),(6,2),(6,3),(6,4),(6,5)],
        [(6,2),(6,3),(6,4),(7,5)],[(7,2),(7,5)],[(7,2)]]
    rows=good=roots=terms=0
    for N,states in enumerate(cases,8):
        out=['import RootGrid','namespace Lollipop.SparseCore','set_option maxRecDepth 12000',
             'set_option maxHeartbeats 50000000']
        for h,a in states:
            m=N+C(h)-a;t=N-h
            z=target(N)-2*m*S(N,t)+Q(N,t)
            name=f'core_{N}_{h}_{a}'
            head=f'def data_{name} : List (List RootCode) := ['
            boxes=[]
            for G in pool(h+1,a):
                W=witness(N,h,a,G)
                rows+=1;good+=bool(W);roots+=len(W);terms+=len(W)**3
                label=f'w_{name}_{len(boxes)}'
                out.append(f'def {label} : List RootCode := ['+','.join(W)+']')
                boxes.append(label)
            out.append(head+','.join(boxes)+']')
            out.append(f'theorem {name} : Verified {N} {h} {a} := by\n  refine ⟨{z},by unfold facts; dsimp only; decide +kernel,data_{name},?_⟩\n  decide +kernel')
        out.append('end Lollipop.SparseCore')
        Path(f'RootCases{N}.lean').write_text('\n'.join(out)+'\n',encoding='utf8')
    print('graphs',rows,'eligible',good,'roots',roots,'entries',terms)
if __name__=='__main__':main()
