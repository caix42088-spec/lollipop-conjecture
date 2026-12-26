"""Generate short-range integer certificates. All data is checked by Lean."""
from collections import Counter
from pathlib import Path
from compactgen import C, S, T, target, better, bins

def cell(h,b):
    x,y,k=better(h,b)
    d=h-(2*b+k*(k+1))//(2*(k+1)) if k>=0 else 0
    return f"⟨{b},{x},{y},{max(k,0)},{d}⟩"

def fine(N,h,a):
    x,y,k=better(h,a)
    c=12*y
    t=N-h
    K=min(12*(h*y+a*x),h*(h+1)*(h+2)*y,12*h*y+3*a*y*(h+1))
    D=min(12*h*x,2*h*(h+2)*y,3*h*y*(h+1))
    d=max(2,h-a)
    e=2*(C(h)-a)
    p=4*(K-c*h)**2//(a*c)
    q=4*D*D//(h*c)
    B=2*y*S(N,h)-K-t*D
    J=2*y*T(N,h)-max(c*d*C(h+1),c*d*(C(h+1)-a)+p)-t*max(c*d*h,q)
    v=(2*N+e)*(2*y*S(N,N)-B)-2*y*(T(N,N)+target(N))+J
    s=4*y*e*S(N,N)-(4*e+4*N)*B+2*J
    if B>0 and 16*B*e*v+max(0,s)**2<0:
        return f".fine {cell(h,a)} {K} {D} {p} {q}"

def arr(xs):
    return "["+",".join(xs)+"]"

def generate():
    totals=Counter()
    residuals=[]
    for n in range(8,37):
        rows=[]; remains=[]
        for h in range(2,n+1):
            cuts, live = bins(n,h)
            singles={e[3] for e in live}
            a=0; row=[]; left=[]
            for b in cuts:
                if b in singles:
                    assert a==b
                    cmd=fine(n,h,b) if b>=2 else None
                    if not cmd:
                        if b>=2:left.append(b)
                        cmd=".stay"
                else:
                    cmd=f".coarse {cell(h,b)}"
                totals[cmd.split()[0]]+=1
                row.append(cmd)
                a=b+1
            rows.append(arr(row))
            remains.append(left)
        residuals.append(remains)
        print(n,sum(map(len,remains)),min([h for h,z in enumerate(remains,2) if z]+[99]))
        src=f"""import PreciseTest
namespace Lollipop.PreciseGrid
set_option maxHeartbeats 35000000
set_option maxRecDepth 8192
def cells{n} : List (List Cut) := {arr(rows)}
theorem check{n} : slice {n} 2 cells{n} = true := by decide +kernel
#print axioms check{n}
end Lollipop.PreciseGrid
"""
        Path(f'Precise{n}.lean').write_text(src,encoding='utf8')
    print(totals)
    data=',\n  '.join(str(x).replace(' ','') for x in residuals)
    src=f"""import TinyGrid
namespace Lollipop.PreciseGrid
def residuals : List (List (List Nat)) := [
  {data}]

def hard (N h A : Nat) : Bool :=
  N ≤ 31 && 4 ≤ h && ((((residuals[N-8]?).getD [])[h-2]?).getD []).contains A

def live (N h A : Nat) : Bool :=
  if A ≤ 1 then Assembly.Tiny.test N h A else hard N h A
end Lollipop.PreciseGrid
"""
    Path('PreciseLive.lean').write_text(src,encoding='utf8')
if __name__=='__main__':
    generate()