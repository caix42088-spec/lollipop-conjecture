"""Generate the exact lookup table for the optional unpruned all-graph audit."""
from pathlib import Path
from fractions import Fraction
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'proof'))
from resistance import C,T,block,basic

def emit(dest):
    need=[0]*11
    for n in range(6,11):
        N=n-1
        c=max(Fraction(T(n,a+b)-T(n,a)-T(n,b),a*b*(N-a-b))
              for a in range(1,N) for b in range(1,N-a))
        need[n]=next(m for m in range(N,C(n)+1) if 4*m>=3*c)
    lines=['static const int need_edges[]={'+','.join(map(str,need))+'};',
           'static const Cap table[10][37][2]={']
    def fmt(x):
        return '{'+','.join(f'{s.numerator},{s.denominator}' for s in x)+'}'
    for h in range(2,10):
        for ell in range(1,C(h)+1):
            co=basic(h,C(h)-ell)
            fine=block(h,ell)
            lines.append(f'  [{h}][{ell}]={{'+fmt(co)+','+fmt(fine)+'},')
    lines.append('};')
    dest.write_text('\n'.join(lines)+'\n',encoding='ascii')

if __name__=='__main__':
    emit(ROOT/'.work'/'audit_bounds.h')
