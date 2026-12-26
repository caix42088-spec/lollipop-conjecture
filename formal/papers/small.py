"""Generate small connected cores, solve exact systems, and check exceptional cases."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations,permutations,product
from bernstein import check
from ranking import prediction,threshold,value
from resistance import C,S,T,directed_T
@cache
def pairs(n):
    return tuple(combinations(range(n),2))

def adjacency(n,edges):
    g=[[] for _ in range(n)]
    for a,b in edges:
        g[a].append(b)
        g[b].append(a)
    return g

@cache
def trees(n):
    # All trees up to isomorphism by adding a leaf. Equal rooted
    # codes are sufficient for isomorphism, by induction on branches.
    if n==1:
        return ((),)
    found={}
    for tree in trees(n-1):
        for v in range(n-1):
            edges=tree+((v,n-1),)
            g=adjacency(n,edges)
            def code(i,prev):
                return tuple(sorted(code(j,i) for j in g[i] if j!=prev))
            found[min(code(i,-1) for i in range(n))]=edges
    return tuple(found.values())

def extra_edges(n,L):
    for tree in trees(n):
        missing=set(pairs(n))-set(tree)
        for extra in combinations(sorted(missing),L):
            yield tree+extra

def distance_sum(g):
    # Every source: ordinary breadth-first search.
    n=len(g)
    total=0
    for i in range(n-1):
        dist=[-1]*n
        dist[i]=0
        todo=[i]
        for u in todo:
            for v in g[u]:
                if dist[v]<0:
                    dist[v]=dist[u]+1
                    todo.append(v)
        check(len(todo)==n,'disconnected graph')
        total+=sum(dist[i+1:])
    return total


def matrix(g):
    """Ground the final vertex. Fraction-free elimination on [L|I]."""
    n=len(g); k=n-1
    a=[[(len(g[i]) if i==j else -int(j in g[i])) for j in range(k)]
       +[int(i==j) for j in range(k)] for i in range(k)]
    den=1
    for j in range(k):
        pivot=a[j][j]
        check(pivot>0,'grounded pivot')
        for i in range(k):
            if i!=j:
                b=a[i][j]
                a[i]=[(x*pivot-y*b)//den for x,y in zip(a[i],a[j])]
        den=pivot
    z=[row[k:]+[0] for row in a]+[[0]*n]
    for i in range(k):
        for j in range(k):
            check(len(g[i])*z[i][j]-sum(z[b][j] for b in g[i])==den*(i==j),'inverse')
    degrees=list(map(len,g))
    w=[sum(x*y for x,y in zip(degrees,row)) for row in z]
    h=[[w[i]-w[j]+sum(degrees)*(z[j][j]-z[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i!=j:
                check(degrees[i]*(h[i][j]-den)==sum(h[v][j] for v in g[i]),'hitting equation')
    return h,z,den


def exact(g):
    h,z,den=matrix(g)
    return Q(sum(max(h[i][j],h[j][i]) for i,j in pairs(len(g))),den)


def signature(g):
    """Vertex-invariant colours, then all permutations within colour classes."""
    n=len(g)
    colours=list(map(len,g))
    for _ in range(n):
        keys=[(colours[i],tuple(sorted(colours[j] for j in g[i]))) for i in range(n)]
        order={v:i for i,v in enumerate(sorted(set(keys)))}
        new=[order[x] for x in keys]
        if new==colours:break
        colours=new
    groups=[[i for i,c in enumerate(colours) if c==j] for j in sorted(set(colours))]
    # Identical adjacency to all vertices outside a pair makes their swap harmless.
    def perms(group):
        if all(set(g[i])-{j}==set(g[j])-{i} for i,j in combinations(group,2)):
            return [group]
        return permutations(group)
    def key(parts):
        v=[i for group in parts for i in group]
        return sum(1<<a for a,(i,j) in enumerate(pairs(n)) if v[i] in g[v[j]])
    return min(map(key,product(*(perms(group) for group in groups))))


def remains(g,v):
    start=int(v==0)
    seen={start}
    todo=[start]
    for i in todo:
        for j in g[i]:
            if j!=v and j not in seen:
                seen.add(j);todo.append(j)
    return len(seen)==len(g)-1


@cache
def connected_graphs(n):
    if n==1:
        return {0:()}
    found={}
    for e in connected_graphs(n-1).values():
        for mask in range(1,1<<(n-1)):
            edges=e+tuple((i,n-1) for i in range(n-1) if mask>>i&1)
            g=adjacency(n,edges)
            if any(len(g[i])<len(g[-1]) and remains(g,i) for i in range(n-1)):
                continue
            found[signature(g)]=edges
    return found


def model(n,kind,p):
    e=list(pairs(p))+[(i-1,i) for i in range(p,n)]
    if kind=='D':e.remove((0,p-1))
    return adjacency(n,e)


def small(stats):
    reports=[]
    for n,count in [(6,112),(7,853),(8,11117)]:
        models={signature(model(n,'L',p)) for p in range(2,n+1)}
        db=connected_graphs(n)
        check(len(db)==count,('connected',n,len(db)))
        rows=[]
        for key,e in db.items():
            g=adjacency(n,e)
            W=distance_sum(g)
            if 2*len(e)*(n-1+W-len(e))-W<threshold(n):
                continue
            stats['small_systems']+=1
            rows.append((exact(g),key))
        rows.sort(reverse=True)
        top=[rows[0],rows[1],next(x for x in rows if x[1] not in models)]
        for (v,key),(kind,p) in zip(top,prediction(n),strict=True):
            check(v==value(n,kind,p) and key==signature(model(n,kind,p)),('small extremum',n,v))
            check(sum(w==v for w,_ in rows)==1,('tie',n,v))
        reports.append((n,len(db),[str(v) for v,_ in top]))
    return reports


def sparse_cases(low,stats):
    for n,L in low:
        check(0<=L<=2,'sparse rank')
        for edges in extra_edges(n,L):
            stats['sparse_instances']+=1
            g=adjacency(n,edges)
            W=distance_sum(g)
            if 2*len(edges)*(n-1+W-len(edges))-W<threshold(n):
                continue
            stats['sparse_systems']+=1
            check(exact(g)<threshold(n),('sparse survivor',n,L,edges))


def root_envelope(n,g):
    """Upper bound on a core with any rooted forest outside. All calculations scaled."""
    p=len(g); h=p-1; t=n-p
    m=sum(map(len,g))//2+t
    H,z,q=matrix(g)
    R=[[z[i][i]+z[j][j]-2*z[i][j] for j in range(p)] for i in range(p)]
    M=max(map(max,R)); D=max(map(sum,R))
    gap=max(0,2*(m-2*t+1))
    def ext(i,j,r):
        return H[i][j]+2*t*(z[r][i]-z[r][j]-z[j][i]+z[j][j])
    def upper(r):
        internal=sum(max(ext(i,j,r),ext(j,i,r)) for i,j in pairs(p))
        linear=t*sum(max(ext(i,r,r),ext(r,i,r)-q*gap) for i in range(p) if i!=r)
        return internal+linear
    # A bridge subtree has at most t vertices. If all outward costs dominate
    # use Q_j. In general the T_j budget applies to both orientations.
    cost=2*m*S(n,t)-(directed_T(n,t) if gap>0 else T(n,t))
    switch=2*m*M+4*D
    slack=0
    for a in range(1,t):
        for b in range(1,t-a+1):
            penalty=directed_T if gap>0 else T
            gain=2*m*a*b*(n-1-a-b)-penalty(n,a+b)+penalty(n,a)+penalty(n,b)
            slack=max(slack,switch-(gain*q)//(a*b))
    return cost+Q(max(upper(r) for r in range(p))+C(t)*slack,q)


def exceptions(cores,stats):
    todo=defaultdict(list)
    for n,p,A in cores:
        if A>=2:
            check(p<=8,('large exception',n,p,A))
            todo[p,A].append(n)
    margins=[]
    for (p,A),orders in sorted(todo.items()):
        for e in connected_graphs(p).values():
            if len(e)!=C(p)-A:continue
            g=adjacency(p,e)
            if not all(remains(g,i) for i in range(p)): continue
            for n in orders:
                stats['exceptional_core_tests']+=1
                margin=threshold(n)-root_envelope(n,g)
                margins.append((margin,n,p,A))
                check(margin>0,('exceptional core',n,p,A,margin,e))
    return min(margins)
