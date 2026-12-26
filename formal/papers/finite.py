"""Check every finite block parameter range and the unbounded exterior."""
from fractions import Fraction as Q
from functools import cache
from math import lcm
from collections import Counter
from bernstein import check
from resistance import C,S,T,basic,block
from large import H
from ranking import threshold

FIRST=9

@cache
def profiles(h,A,refined):
    """Scale all coefficients to integers, without rounding."""
    p=h+1
    e=C(p)-A
    K,D,M=block(h,C(h)-A) if refined else basic(h,A)
    check(2*K<=S(p,h) and 2*D<=C(p) and 3*M<=h,'cycle bounds')
    delta=max(2,h-A)
    lossK=delta*C(p)
    lossD=delta*h
    if refined and A:
        check(4*(K-h)<=A*p and 4*D<=h*p,'monotonicity interval')
        lossK=max(lossK,delta*e+Q(4*(K-h)**2,A))
        lossD=max(lossD,Q(4*D**2,h))
    scale=lcm(*(x.denominator for x in (K,D,lossK,lossD)))
    return (scale, int(scale*K),int(scale*D),int(scale*lossK),int(scale*lossD))


def sparse(n):
    N=n-1
    c=max(Q(T(n,a+b)-T(n,a)-T(n,b),a*b*(N-a-b))
          for a in range(1,N) for b in range(1,N-a))
    W=S(n,N)
    for m in range(N,C(n)+1):
        if 4*m>=3*c and m>N:
            break
        if 2*m*W-Q(W*W,C(n))>=threshold(n):
            yield n,m-N


def extra_loss(N,t,u,L):
    # In the other blocks the ranks sum to u. For large j use L*S_j
    # for one block alone, not per rank. For smaller j minimize per rank.
    n=N+1
    m=N+L
    bounds=[]
    for j in range(2,min(t,12)+1):
        for z in range(max(1,u-C(t-j)),min(C(j),u)+1):
            sc,k,d,dk,dd=profiles(j,C(j)-z,True)
            cost=2*m*(sc*S(n,j)-k-(N-j)*d)-sc*T(n,j)+dk+(N-j)*dd
            bounds.append(Q(u*cost,z*sc))
    if t>=13:
        bounds.append(L*S(n,13))
    return min(bounds)


def check_slice(h,N,counter,cores):
    """Test one (h,N). Partition the interval of missing edges into certified bins."""
    n=N+1
    t=N-h
    Sn,Sh=S(n,N),S(n,h)
    Tn,Th=T(n,N),T(n,h)
    Z=threshold(n)
    num,den=Z.numerator,Z.denominator
    def below(L0,Amax):
        # For an interval [Amin,Amax] we use ell <= L0=C(h)-Amin.
        # Above L0 this enlarges the upper bound; below L0 replace L by L0 too.
        scale,k,d,dk,dd=profiles(h,Amax,False)
        B=scale*Sh-k-t*d
        E=scale*Th-dk-t*dd
        check(B>0 and 2*N*B>=E,'loss must be nonnegative')
        # V(L) * (scale * L0) = (c0 + c1*L - 2*B*L^2)
        c0=(2*N*Sn-Tn)*scale*L0
        c1=2*Sn*scale*L0-2*N*B+E
        low,high=L0,L0+C(t)
        # Closest integer to the vertex, projected onto the allowed interval.
        L=min(high,max(low,(c1+2*B)//(4*B)))
        top=c0+L*(c1-2*B*L)
        return top*den<num*scale*L0
    def inspect(A):
        # The values in u above threshold are consecutive by concavity.
        ell=C(h)-A
        scale,k,d,dk,dd=profiles(h,A,True)
        B=scale*Sh-k-t*d
        E=scale*Th-dk-t*dd
        c1=2*Sn*scale*ell-2*N*B+E
        end=C(t)
        peak=min(end,max(0,(c1+2*B)//(4*B)-ell))
        def at(u):
            L=ell+u
            m=N+L
            loss=2*m*B-E
            path=2*m*Sn-Tn
            if (path*scale*ell-L*loss)*den < num*scale*ell:
                return False
            if u:
                bound=path-Q(loss,scale)-extra_loss(N,t,u,L)
                check(bound<Z,('multiple blocks',n,h,A,u,bound,Z))
                counter['multiple_blocks']+=1
            else:
                cores.append((n,h+1,A))
                counter['single_'+str(min(A,2))]+=1
            return True
        if at(peak):
            for u in range(peak-1,-1,-1):
                if not at(u):break
            for u in range(peak+1,end+1):
                if not at(u):break

    if not below(C(h),0):
        inspect(0)
    stack=[(1,C(h)-1)] if h>=3 else []
    while stack:
        lo,hi=stack.pop()
        if below(C(h)-lo,hi):
            counter['basic_bins']+=1
        elif lo<hi:
            mid=(lo+hi)//2
            stack.extend(((lo,mid),(mid+1,hi)))
        else:
            counter['refined_points']+=1
            inspect(lo)
    counter['N_h_pairs']+=1
    counter['N_h_ell_triples']+=C(h)


def check_tail(h,start,counter):
    """For all N>=start prove B>=3*N*ell/4, by its intercept and slope."""
    stack=[(0,C(h)-1)]
    while stack:
        lo,hi=stack.pop()
        scale,k,d,_,_=profiles(h,hi,False)
        ell=C(h)-lo
        B=scale*S(start+1,h)-k-(start-h)*d
        if 4*B>=3*scale*start*ell and 4*(scale*C(h+1)-d)>=3*scale*ell:
            counter['tail_bins']+=1
        else:
            check(lo<hi,('tail',h,lo))
            mid=(lo+hi)//2
            stack.extend(((lo,mid),(mid+1,hi)))

def run(maxh=H-1,verbose=False):
    low=[pair for n in range(FIRST,26) for pair in sparse(n)]
    for n in range(26,H+1):
        check(Q(3*n*n,n-1)*S(n,n-1)<threshold(n),('merging threshold',n))
    counter=Counter()
    cores=[]
    for h in range(2,maxh+1):
        start=max(H,3*h)
        check_tail(h,start,counter)
        for N in range(max(FIRST-1,h),start):
            check_slice(h,N,counter,cores)
        if verbose and h%20==0:
            print('checked h through',h,dict(counter),flush=True)
    return dict(counter),sorted(cores),low

if __name__=='__main__':
    import sys
    totals,cores,low=run(int(sys.argv[1]) if len(sys.argv)>1 else H-1,True)
    print(totals,low)
    print('exceptional cores:',[r for r in cores if r[2]>=2][:80])
