"""Short all-rational cross-check of the whole unbounded comparison.

This version uses only interval endpoints. No external input, graph library,
polynomial algebra, precomputed partition or computer algebra system is used.
For a in [a0,a1], write lower endpoints as lower case, upper as upper case.
"""
from fractions import Fraction as Q

def require(flag,why):
    if not flag:
        raise ArithmeticError(why)

def preliminary():
    # Section 7.1. The nearest integer rule gives 0.555 <= p/n <= 0.565.
    lo,hi=Q('.555'),Q('.565')
    require(Q('.56')-Q(1,290)>=lo and Q('.56')+Q(1,290)<=hi,'rounding')
    def f(y): return y*y*(1-y)**2*(1+2*y)/6
    def b(y): return (1-3*y+8*y**3-6*y**4)/6
    # f increases then decreases. b' is positive by the displayed lower bound.
    require(min(f(lo),f(hi))>Q(67,3125),'quintic')
    require(4*lo**2*(1-hi)>Q(1,2) and b(lo)>Q('.022'),'quartic')
    require((1-7*hi**2+6*lo**3)/6>-Q('.04'),'cubic')
    require(lo>Q(1,3) and hi<1,'quadratic')
    require(Q('.022')-Q('.04')/145-Q(1,6*145**3)>Q(1,50),'rounding loss')
    # 2rs+2s^2/3 is convex. Its chord is below a linear lower bound for F/N^5.
    for r in (Q(0),Q(1,144)):
        s=(1+r)*(1+2*r)/6
        require(2*r*s+2*s*s/3<Q(67,3125)*(1+5*r)+r/50,'tail')

def test(x,X,v,V,w,W,near):
    # r=xw, s=S_N/N^3. Each cap on mu is valid on its whole domain,
    # and both are valid independently of the cutoff v=0.1.
    R=X*W
    r=x*w
    s=(1+R)*(1+2*R)/6
    mu=min(3*V/8+Q(21,10)*W*W,V/4+3*W/2)
    # B is a lower bound for B0/(N*h^2). The multiplier of mu is
    # decreasing in x and increasing in v for 0<=v<=1.
    B=(3-2*X)/6+w/2-2*X*W*W/3-(1-x+x*V/2)*mu
    if B<=0:
        return False
    z=x*x*B
    slope=s-2*z
    if near:
        return slope< -Q(7,2000)
    c=1-w-v
    if c<=0:
        return True  # no admissible rank
    p=max(0,slope)
    upper=(2*R+X*X*c)*max(0,s-z)+c*p*p/(4*B)
    lower=Q(67,3125)*(1+r)**5+r*(1+r)**4/50
    return upper<lower

def run():
    preliminary()
    left,right,edge=Q(13,25),Q(3,5),Q(3,50)
    total=0
    for x,X,v,V,near in [(Q(0),left,Q(0),Q(1),False),
                         (right,Q(1),Q(0),Q(1),False),
                         (left,right,edge,Q(1),False),(left,right,Q(0),edge,True)]:
        todo=[([x,X,v,V,Q(0),Q(1,144)],0)]
        count=depth=0
        while todo:
            A,k=todo.pop()
            if test(*A,near):
                count+=1
                depth=max(k,depth)
                continue
            require(k<64,('unresolved box',A,k))
            # Bisect the longest weighted side. The weights only affect speed.
            i=max((0,2,4),key=lambda j:(A[j+1]-A[j])*[8,1,24][j//2])
            m=(A[i]+A[i+1])/2
            for j in (i,i+1):
                todo.append((A[:j]+[m]+A[j+1:],k+1))
        total+=count
        print('x',x,X,'v',v,V,'near' if near else 'outside',count,'boxes, depth',depth)
    print('All preliminary tests and',total,'closed boxes passed.')
    return total

if __name__=='__main__':
    run()
