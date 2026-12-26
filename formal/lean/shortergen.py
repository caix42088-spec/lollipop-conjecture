"""Generate upper endpoints of a partition. Zero trust data for the Lean checker."""
from math import isqrt
from collections import Counter

def C(k): return k*(k-1)//2
def S(N,j): return j*(j+1)*(3*N+2-2*j)
def Q(N,j): return -3*j**4+4*N*j**3+3*(N+1)*j*j-N*j
def T(N,j):
 if 2*j<=N+1:return Q(N,j)
 return Q(N,N//2)+Q(N,N-N//2)-Q(N,N-j)
def target(N):
 n=N+1
 k=(n+isqrt(21*n*n))//10
 p=k+(3*k-9<=n*n+n*k-5*k*k)
 h=p-1;t=N-h
 return (p*h+2*t-2)*S(N,t)-Q(N,t)+3*p*h*h+6*t*h*h+6*t*(p+1)+12+6*p*t

def bins(N,h):
 t=N-h; SN=S(N,N); sh=S(N,h);tn=T(N,N);th=T(N,h);z=target(N)
 def evalbin(a,b):
  d=max(2,h-b)
  e=C(h)-a
  if b==0:x,y=2,h+1
  elif b<=h-3: x,y=2,h-b
  elif h>=32 and b<=4*h: x,y=9*b,10*h
  else:x,y=3*h+b,2*h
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
def generate(a=64,b=97,step=4):
 from pathlib import Path
 for N in range(a,b+1,step):
  E=min(N+step,b+1)
  mat=[[bins(n,h)[0] for h in range(2,n+1)] for n in range(N,E)]
  data=str(mat).replace(" ","")
  src=f"""import ShorterTest
namespace Lollipop.Shorter
set_option maxHeartbeats 24000000
set_option maxRecDepth 4096
def cells{N} : List (List (List Nat)) := {data}
theorem check{N} : sectionOK {N} cells{N} = true := by decide +kernel
theorem length{N} : cells{N}.length = {E-N} := by decide +kernel
#print axioms check{N}
end Lollipop.Shorter
"""
  Path(f'Shorter{N}.lean').write_text(src,encoding='utf8')
if __name__=='__main__':generate()
