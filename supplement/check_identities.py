"""Exact checks for the independent, analytic proof for N >= 10000.

Optional arithmetic transcript only. None of its lines is needed as a
search or case enumeration. The displayed bounds can all be checked by hand.
Use indeterminates x,b,w here, with r = x*w, c=b*b, v=1-c-w.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'proof'))
from bernstein import X,Y,Z,check

x,b,w=X,Y,Z
r=x*w
c=b*b
v=1-c-w
beta=(1+w)*(3-2*x+2*r)/6-x*w*w-(1-x+x*v/2)*(v/4+3*w/2)
D=(1-x)*(1-c-3*w)/4+x*(1-b)**3*(1+3*b)/24+r*c/2-r*w/24
check(not (beta-c*(3-2*x*b)/6-D).a,'factorization')

def f(a):
    return a*a*(1-a)**2*(1+2*a)/6

def e(a):
    return Q('.334')+Q('.501')*a*a+Q('.6')*a**4

r0=Q('0.0001')
w0=3*r0
s0=(1+r0)*(1+2*r0)/6
z=Q('.02145')
high=Q('.021453')
check(f(Q('.56'))>z,'target')
check(Q('4.58')**2<21<Q('4.59')**2,'root brackets')
check((102+7*Q('4.583'))/6250<high and Q('4.583')**2>21,'peak')
check(2*s0<Q('.334') and s0-1/Q(6)<Q('.501')*r0,'normalization')
check(2*r0*s0+2*s0**2/3<z,'exterior')
check(Q('.05')-3*w0>0 and 1/Q(12)>w0/24,'medium c')
check(Q('.5')-(1+w0/24)/Q('.95')>-Q('.6'),'large c')
for m,left,right,E in [(1,'.53','.59','1.44'),(Q('.59'),'.54','.58','.59')]:
    check(e(m)<Q(E),'e')
    for y in [left,right]:
        check(f(Q(y))+Q(E)*r0<z,('squeeze',y))

t0,t1=Q('.54'),Q('.58')
check(3*(high+Q('.59')*r0-z)<Q('.003')*t0**4,'rank mismatch')
check(Q('.15')*(Q('.06')-3*w0)/4-r0*w0/24>Q('.0009'),'x<=.85')
check(t1/Q('.85')<Q('.7'),'bound on b')
check(Q('.85')*Q('.3')**3/24-r0*w0/24>Q('.0009'),'x>=.85')
check(high+r0*e(Q('.59'))-Q('.0009')*t0**4<z,'exclusion')
check(t1*t1<Q('.6')**2*Q('.94'),'right edge')
loss=Q('.6')*w0*w0+(Q('.48')+Q('.6')*Q('.06')/2)*(Q('.06')/4+3*w0/2)
check(loss<Q('.008'),'local lower estimate')
left=Q('.52')
check(s0-left**2*(3-2*left)/3+2*Q('.6')**2*Q('.008')< -Q(7,2000),'negative slope')

# Check the two asymptotic coefficients of the global maximum as well.
n=Y
p=x*n
t=n-p
h=p-1
k=p*h/2
S=t*(t+1)*(3*n-2*t-1)/6
U=(2*n+1)*t*(t+1)*(2*t+1)/6-2*(t*(t+1)/2)**2-n*t*(t+1)/2
# The omitted term -2t/p=-2(1-x)/x is independent of n.
formula=2*(k+t)*S-U+h*k+t*h*h+t*(p+1)
g=(1-3*x+8*x**3-6*x**4)/6
check(all(j<4 for i,j,l in (formula-n**5*f(x)-n**4*g).a),'leading coefficients')
path=2*(k+t)*S-U
expand=n**5*f(x)+n**4*g+(1-7*x**2+6*x**3)*n**3/6+(-1+4*x-3*x*x)*n*n/6+(x-1)*n/6
check(not (path-expand).a,'all path coefficients in Section 7.1')

def at_root(poly):
    # Work in Q[sqrt(21)], representing a+b sqrt(21) by the pair a,b.
    a=b=Q(0)
    for i in range(5,-1,-1):
        a,b=(a+21*b)/10+poly.a.get((i,0,0),0),(a+b)/10
    return a,b

check(at_root(f(x))==(Q(102,6250),Q(7,6250)),'first coefficient')
check(at_root(g)==(Q(363,2500),Q(-67,2500)),'second coefficient')
print('All identities and numerical comparisons in the analytic supplement passed.')
