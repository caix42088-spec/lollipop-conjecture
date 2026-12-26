"""Representatives for symmetric zero-diagonal matrices with at most five missing pairs."""
from itertools import product
from functools import cache
from pathlib import Path
from generate import canonical, mat

@cache
def build(n):
    if not n:
        return [[()],[],[],[],[],[]], []
    prev,_ = build(n-1)
    out=[{} for _ in range(6)]
    codes=[]
    for a,graphs in enumerate(prev):
        part=[]
        for m in graphs:
            entries=[]
            for r in product([0,1],repeat=n-1):
                count=a+r.count(0)
                if count>5:
                    continue
                m2,p=canonical(((0,)+r,)+tuple((x,)+y for x,y in zip(r,m)))
                entries.append((out[count].setdefault(m2,len(out[count])),list(p)))
            part.append(entries)
        codes.append(part)
    return [list(d) for d in out], codes

def pool(n,a):
    return [[list(map(bool,r)) for r in m] for m in build(n)[0][a]]

def name(n,a,i):
    return f"G{n}_{a}_{i}"

def generate():
    lines=['import Census','namespace Lollipop.SparseCore','open Census']
    def arr(v):return '['+','.join(v)+']'
    for n in range(9):
        table,cs=build(n)
        print(n,[len(row) for row in table],sum(len(j) for i in cs for j in i))
        for a,row in enumerate(table):
            for i,m in enumerate(row):
                lines.append(f"def {name(n,a,i)} : Adj := {mat(m)}")
        lines.append(f"def table{n} : List (List Adj) := "+arr(arr(name(n,a,i) for i in range(len(row))) for a,row in enumerate(table)))
    lines+=['def family := '+arr(f'table{n}' for n in range(9)),
            'def pool (n a : Nat) : List Adj := (((family[n]?).getD [])[a]?).getD []',
            'end Lollipop.SparseCore']
    Path('SparsePool.lean').write_text('\n'.join(lines)+'\n',encoding='utf8')
    for n in range(1,9):
        table,cs=build(n)
        lines=['import SparseBase','namespace Lollipop.SparseCore','open Census',
               'set_option maxHeartbeats 30000000','set_option maxRecDepth 12000']
        for a,parts in enumerate(cs):
            for i,entries in enumerate(parts):
                lines.append(f"theorem link{n}_{a}_{i} : Links {n-1} {a} {name(n-1,a,i)} := by")
                lines.append(f"  refine ⟨{entries}, ?_⟩\n  decide +kernel")
        lines+=[f'theorem stage{n} : Stage {n-1} := by','  intro a ha',
            '  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega',
            '  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl']
        for a,parts in enumerate(cs):
            rhs='finish'
            for i in reversed(range(len(parts))):
                rhs=f"first link{n}_{a}_{i} ({rhs})"
            lines.append(f'  · exact {rhs}')
        lines+=[f'#print axioms stage{n}','end Lollipop.SparseCore']
        Path(f'SparseStage{n}.lean').write_text('\n'.join(lines)+'\n',encoding='utf8')
if __name__=='__main__':generate()