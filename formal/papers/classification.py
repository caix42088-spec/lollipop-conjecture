"""Exact tests for the remaining forests and the arithmetic part."""
from fractions import Fraction as Q
from bernstein import check
from resistance import C
from ranking import value,threshold,prediction,size
from small import adjacency,model,pairs,exact


def forests(cores,stats):
    least=[]
    for n,p,A in cores:
        if A>=2:continue
        t=n-p; h=p-1; m=C(p)+t-A
        if n==9 and p==4:
            def add(e,i):
                if i==n:
                    stats['four_vertex_extensions']+=1
                    check(exact(adjacency(n,e))<threshold(n),('extension',A,e))
                else:
                    for j in range(i):
                        add(e+((j,i),),i+1)
            add(pairs(p)[A:],p)
            continue
        check(t>=2 and p>=5,('core size',n,p,A))
        M=Q(2,p-2*A)
        D=Q(2*h,p)+Q(A*(p+2),p*(p-2))
        need=max(Q(4*t,p-2),1+Q(3,p)+Q((4*p-6)*t,p*(p-2))) if A else Q(4*t,p)
        check(2*(m-2*t+1)>=need,('orientation',n,p,A))
        if A:
            check((4*t-3-p)*(p-2)+2*t>=0,('row direction',n,p))
        B=2*m*M+4*D
        U=value(n,'D' if A else 'L',p)
        net=min(2*(n-3)*(m-2)-1-n-B,2*(2*h*(m-t)-t*t//4-n-B))
        margin=net-max(0,U-threshold(n))
        check(margin>0,('branch gap',n,p,A,net,U-threshold(n)))
        least.append((margin,n,p,A))
        stats['forest_checks']+=1
        if n>=145:check(n<=2*p and 3*p<=2*n,('size interval',n,p,A))
    return min(least)


def outward_tests():
    # Check that all clique sizes at which the integer rule is evaluated
    # lie in [n/2,2n/3] for n>=145 by the elementary 0.55<a<0.56.
    check(Q(55,100)*145-2>Q(145,2) and Q(56,100)*145+2<Q(2*145,3),'window')
    for n in range(9,145):
        for kind,p in prediction(n):
            check(2*(C(p)-(kind=='D')-(n-p)+1)>=
                  Q(4*(n-p),p-2*(kind=='D')),('witness orientation',n,kind,p))
    return True


def arithmetic(stop=144):
    # Compare *all* clique sizes, with the orientation corrections.
    wins={}
    count=0
    for n in range(6,stop+1):
        results=[(value(n,'L',p),'L',p) for p in range(2,n+1)]
        others=[(value(n,'D',p),'D',p) for p in range(4,n)]
        total=sorted(results+others,reverse=True)
        others.sort(reverse=True)
        count+=len(total)
        check(total[0][0]>total[1][0]>total[2][0] and others[0][0]>others[1][0],('tie',n))
        first,second,best=prediction(n)
        check([row[1:] for row in (total[0],total[1],others[0])]==[first,second,best],('rank',n))
        k,_=size(n)
        label=second[0]+'(k%+d)'%(second[1]-k)
        wins[label]=wins.get(label,0)+1
    return dict(comparisons=count,winners=wins)


def direct_checks(stop=21):
    count=0
    for n in range(6,stop+1):
        for kind,lo,hi in [('L',2,n+1),('D',4,n)]:
            for p in range(lo,hi):
                check(exact(model(n,kind,p))==value(n,kind,p),('direct value',n,p,kind))
                count+=1
        for p in range(4,n):
            t=n-p
            if p*(p-1)-2*t<1+Q(3,p)+Q((4*p-6)*t,p*(p-2)):continue
            other=adjacency(n,pairs(p)[1:]+tuple((i-1,i) for i in range(p,n)))
            difference=(p+2)*t-p-1+Q(6,p)+Q(2*t,p-2)
            correction=(p-2)*max(0,1-Q(4*t-3,p)-Q(2*t,p*(p-2)))
            if p*(p-1)-2*t>=Q(4*t,p-2):
                check(value(n,'D',p)-exact(other)==difference+correction,('attachment',n,p))
                count+=1
    return count
