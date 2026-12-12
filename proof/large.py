"""Certificates for the unbounded ranges. All constants are rational."""
from fractions import Fraction as Q
from bernstein import X,Y,Z,certify

H=144
LEFT=Q(13,25)
RIGHT=Q(3,5)
FRONT=Q(3,50)
C0=Q(67,3125)
C1=Q(1,50)
SLOPE=Q(7,2000)

def lower(r):
    """Lower bound for the best lollipop, divided by N^5, with N=n-1 and r=1/N."""
    return C0*(1+r)**5+C1*r*(1+r)**4

def prelim():
    # Here r=1/n. Round 14n/25 to a nearest integer; e is the rounding error.
    r,e=X,Y
    q=Q(14,25)+e*r
    t=1-q
    twice_m=q*(q-r)+2*t*r
    S=t*(t+r)*(3-2*t-r)/6
    T=(2+r)*t*(t+r)*(2*t+r)/6-t*t*(t+r)**2/2-r*t*(t+r)/2
    yield certify('lollipop lower',((0,Q(1,H+1)),(-Q(1,2),Q(1,2)),(0,0)),
                  [[twice_m*S-r*T-C0-C1*r]],axes=(0,1))
    # Here r=1/N. A small block with B>=3*N*ell/4 cannot compete.
    s=(1+r)*(1+2*r)/6
    yield certify('small block, long exterior',((0,Q(1,H)),(0,0),(0,0)),
                  [[lower(r)-2*r*s-Q(2,3)*s*s]],axes=(0,))

def far_and_near():
    # x=h/N, v=2*A/h^2, w=1/h
    x,v,w=X,Y,Z
    r=x*w
    s=(1+r)*(1+2*r)/6
    a=(1+w)*(3-2*x+2*r)/6
    c=1-w-v
    regions=[('left',(0,LEFT),(0,1)),('right',(RIGHT,1),(0,1)),
             ('middle',(LEFT,RIGHT),(FRONT,1)),('near',(LEFT,RIGHT),(0,FRONT))]
    for label,Xbox,Vbox in regions:
        for which,(lo,hi),mu in (
              ('small deficit',(0,Q(1,10)),3*v/8+Q(21,10)*w*w),
              ('large deficit',(Q(1,10),1),v/4+3*w/2)):
            lo,hi=max(lo,Vbox[0]),min(hi,Vbox[1])
            if lo>=hi:continue
            beta=a-x*w*w-(1-x+x*v/2)*mu
            slope=s-2*x*x*beta
            G=lower(r)-(2*r+x*x*c)*(s-x*x*beta)
            J=4*beta*G-c*slope**2
            tests=[[beta],[-slope-SLOPE]] if label=='near' else [[beta],[G],[-slope,J]]
            yield certify(label+', '+which,(Xbox,(lo,hi),(0,Q(1,H))),tests,axes=(0,1,0,1,2))

def run():
    return list(prelim())+list(far_and_near())

if __name__=='__main__':
    for result in run(): print(result)
