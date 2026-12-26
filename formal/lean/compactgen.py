from collections import Counter
from shortergen import S, T, target, C
from functools import cache
@cache
def better(h,b):
 vals=[((3*h+b)/(2*h),3*h+b,2*h,-1)]
 if b<h:vals.append((2/(h-b),2,h-b,-2))
 if b==0: vals.append((2/(h+1),2,h+1,-3))
 for k in range(h):
  d=h-(2*b+k*(k+1))//(2*(k+1))
  Y=d*(h+1)-2*b
  if Y>0:
   t=min(2*k,k+2)
   x=8*(h+2)+t*Y;y=4*Y
   vals.append((x/y,x,y,k))
 return min(vals)[1:]
def bins(N,h):
 t=N-h; SN=S(N,N); sh=S(N,h);tn=T(N,N);th=T(N,h);z=target(N)
 def evalbin(a,b):
  d=max(2,h-b)
  e=C(h)-a
  x,y,_=better(h,b)
  # B=12y(S_h−K−tD)
  B=2*y*sh-min(12*(h*y+b*x),h*(h+1)*(h+2)*y)-t*min(12*h*x,2*h*(h+2)*y)
  Y=2*y*(th-6*d*(C(h+1)+t*h))
  v=2*(N+e)*(2*y*SN-B)-2*y*(tn+z)+Y
  s=4*y*e*SN-(4*e+2*N)*B+Y
  return v,s,B,y,e
 def good(a,b):
  v,s,B,y,e=evalbin(a,b)
  return B>0 and 8*B*e*v+max(s,0)**2<0
 def near(a):
  v,s,B,y,e=evalbin(a,a)
  return (h/N,1000*v/(12*y*N**3),-1000*s/(12*y*e*N**3),a,h,N)
 a=0;end=C(h)-1;lst=[];live=[]
 while a<=end:
  if good(a,end): lst.append(end); break
  if not good(a,a):
   live.append(near(a));lst.append(a);a+=1;continue
  l=a;r=end
  while l+1<r:
   m=(l+r)//2
   if good(a,m):l=m
   else:r=m
  lst.append(l);a=l+1
 return lst,live

def report(a,b):
 live=[];count=Counter()
 for N in range(a,b+1):
  for h in range(2,N+1):
   cs,ls=bins(N,h)
   count[len(cs)]+=1;live.extend(ls)
 print(sum(k*v for k,v in count.items()),sum(count.values()),len(live),count.most_common(5))
 for i in range(4): print(i,min(live,key=lambda z:z[i]),max(live,key=lambda z:z[i]))
 print('max surplus',max(live,key=lambda z:z[1]/z[2]))
def generate(a=37,b=63,step=4):
 from pathlib import Path
 for N in range(a,b+1,step):
  E=min(N+step,b+1)
  mat=[[bins(n,h)[0] for h in range(2,n+1)] for n in range(N,E)]
  def cell(h,b):
   x,y,k=better(h,b)
   d=h-(2*b+k*(k+1))//(2*(k+1)) if k>=0 else 0
   assert d>=0
   return f"⟨{b},{x},{y},{max(k,0)},{d}⟩"
  def arr(xs): return "["+",".join(xs)+"]"
  data=arr(arr(arr(cell(h,b) for b in cs) for h,cs in enumerate(rows,2)) for rows in mat)
  src=f"""import CompactTest
namespace Lollipop.CompactRange
set_option maxHeartbeats 24000000
set_option maxRecDepth 4096
def cells{N} : List (List (List Cell)) := {data}
theorem check{N} : sectionOK {N} cells{N} = true := by decide +kernel
theorem length{N} : cells{N}.length = {E-N} := by decide +kernel
#print axioms check{N}
end Lollipop.CompactRange
"""
  Path(f'Compact{N}.lean').write_text(src,encoding='utf8')
if __name__=='__main__':generate()
