"""Integer certificates of the resistance bounds. Rechecked by RecTest."""
from pathlib import Path
from compactgen import better,C
from functools import cache
S=10000
wit={}
def up(x,d):
    return (x+d-1)//d

def args(h,a):
    return range(max(2,h-a), min(h,(h*(h+1)-2*a)//(h+1),h-a+C(h-1))+1)

@cache
def rec(h,a,block):
    p=h+1
    if a==0:return S*h,up(2*h*S,p),up(2*S,p)
    if not block:
        vals=[rec(h,a,True)] if a<C(h) else []
        for x in range(1,h//2+1):
            y=h-x
            r=a-x*y
            for i in range(max(0,r-C(y)),min(C(x),r)+1):
                K,D,M=rec(x,i,False)
                k,j,m=rec(y,r-i,False)
                vals.append((K+k+y*D+x*j,D+j+max(y*M,x*m),M+m))
        return tuple(map(max,zip(*vals)))
    x,y,i=better(h,a)
    z=h-(2*a+i*(i+1))//(2*(i+1)) if i>=0 else 0
    init=min(up(x*S,y),up(p*S,4))
    vals=[]
    for d in args(h,a):
        K,D,M=rec(h-1,a-(h-d),False)
        g=max(h-a,p-2*(h-d))
        m=min(init,M+up(S*(h-d+1),d*h))
        if g>0:
            m=min(m,up(S*(2*g+min(a+3,2*(h-d)+2)),p*g))
        r=min(h*m,d*S+(h-d)*m,up(2*h*(S*(p-d)+K)+h*d*(d-1)*M-2*S*(h-d)*(h-d-1),2*h*d))
        k=min(up(h*p*(h+2)*S,12),K+r,h*S+a*m)
        j=min(up(h*(h+2)*S,6),h*m,max(D+m,r))
        if g>0:
            j=min(j,up(S*(2*h*g+p*(h-d)+2*a),p*g))
        vals.append((k,j,m))
        wit[h,a,d]=(m,r,max(0,i),z)
    if not vals:
        return (0,0,0)
    return tuple(map(max,zip(*vals)))

def imp(h,a,*_):
    k,d,_=rec(h,a,True)
    return k/S,d/S

def item(u): return "⟨"+",".join(map(str,u))+"⟩"
def arr(xs):return "["+",".join(xs)+"]"
def write(name,text):Path(name+".lean").write_text(text,encoding="utf8")
def generate():
    txt="import RecTest\nnamespace Lollipop.RecSpec\nset_option maxRecDepth 8000\n"
    for h in range(1,21):
        cc=arr(item(rec(h,a,False)) for a in range(C(h)+1))
        bb=arr(item(rec(h,a,True)) for a in range(C(h)))
        ww=arr(arr(item(wit[h,a,d]) for d in args(h,a)) if a else "[]" for a in range(C(h)))
        txt+=f"def c{h} : List Box := {cc}\ndef b{h} : List Box := {bb}\ndef w{h} : List (List Witness) := {ww}\n"
    for t,typ in [('c','Box'),('b','Box'),('w','(List Witness)')]:
        txt+=f"def {t}Rows : List (List {typ}) := "+arr(['[]']+[t+str(h) for h in range(1,21)])+"\n"
    txt+="""
def numbers : Dataset where
  conn h a := ((cRows[h]?).getD [])[a]?.getD default
  block h a := ((bRows[h]?).getD [])[a]?.getD default
  wit h a d := ((((wRows[h]?).getD [])[a]?).getD [])[d-max 2 (h-a)]?.getD default
end Lollipop.RecSpec
"""
    write('RecNumbers',txt)
    for h in range(2,21):
        write(f'RecRow{h}',f"""import RecNumbers
namespace Lollipop.RecSpec
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem check{h} : ok numbers {h} = true := by decide +kernel
#print axioms check{h}
end Lollipop.RecSpec
""")
if __name__=='__main__':
    generate()
