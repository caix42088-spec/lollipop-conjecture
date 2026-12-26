"""Build order-eight certificates; every output is independently checked by Lean."""
from generate import *
def fast(m):
    n=8
    seen={0}
    for _ in range(n):
        seen|={j for i in seen for j in range(n) if m[i][j]}
    if len(seen)<8:return [0]+[int(i in seen) for i in range(8)]
    degrees=list(map(sum,m))
    a=[[degrees[i] if i==j else -m[i][j] for j in range(7)]+[int(i==j) for j in range(7)] for i in range(7)]
    d=1
    for j in range(7):
        z=a[j][j]
        for i in range(7):
            if i!=j:a[i]=[(x*z-a[i][j]*y)//d for x,y in zip(a[i],a[j])]
        d=z
    b=[row[7:]+[0] for row in a]+[[0]*8]
    mass=sum(degrees)
    w=[sum(x*y for x,y in zip(degrees,row)) for row in b]
    h=[[w[i]-w[j]+mass*(b[j][j]-b[i][j]) for i in range(8)] for j in range(8)]
    score=sum(max(h[i][j],h[j][i]) for i,j in combinations(range(8),2))
    if score>=825*d:
        a,idx=canonical(m)
        for p,t in [(5,0),(4,0),(5,1)]:
            key,v=canonical(model(8,p,t))
            if key==a:return [1]+[idx[v.index(i)] for i in range(8)]
        raise ValueError((m,score,d))
    assert all(0<=x<16777216 for row in h for x in row)
    return [2*d]+[sum((x*2)<<(24*j) for j,x in enumerate(row)) for row in h]

def make(pool):
    code=[]; parts=[]; start=0; cost=0
    for i,m in enumerate(pool):
        deg=list(map(sum,m))
        ws=[]
        for r in product([0,1],repeat=7):
            if sum(r)>min(x+y for x,y in zip(r,deg)):continue
            ws.append(fast(((0,)+r,)+tuple((x,)+y for x,y in zip(r,m))))
        code.append(f'theorem sift{i} : Screened G7_{i} := by\n  refine ⟨{lit(ws)}, ?_⟩\n  decide +kernel')
        cost+=len(ws)+12
        if cost>=1350 or i==len(pool)-1:
            j=len(parts)
            pre=begin('Eight\nimport Tables7')+'set_option maxHeartbeats 40000000\n'
            codes='['+','.join(nm(7,v) for v in range(start,i+1))+']'
            end=f'\ntheorem batch{j} : ∀ m ∈ ({codes} : List Adj), Screened m :=\n  '+chain([f'sift{v}' for v in range(start,i+1)])+f'\n#print axioms batch{j}\nend Lollipop.Census\n'
            Path(f'Batch{j}.lean').write_text(pre+'\n'.join(code)+end,encoding='utf8')
            print(j,start,i,cost)
            parts.append(j)
            code=[]; cost=0;start=i+1
    batch=f'batch{parts[-1]}'
    for j in reversed(parts[:-1]):batch=f'joined batch{j} ({batch})'
    lines=begin('\nimport '.join(f'Batch{j}' for j in parts))
    lines+="""
theorem classification8 {V : Type} {A : V → V → Bool} {xs : List V}
    (g : Valid A xs) (h : xs.length = 8) : base8 g := by
  apply at_eight cover7 _ g h
  exact """+batch+'\n#print axioms classification8\nend Lollipop.Census\n'
    Path('Class8.lean').write_text(lines,encoding='utf8')
if __name__=='__main__':
    pool=[()]
    for n in range(1,8):pool,_=grow(pool,n)
    make(pool)
