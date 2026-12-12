"""Independent standard-library certificate for n=6,...,10.

Examine all admissible block-parameter tuples first. Only a small set
of exceptional cores, or a tree with at most two extra edges, need
actual graph generation. Duplicates are harmless. All comparisons exact.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations
from bernstein import check
from resistance import C, S, T
from finite import target, profiles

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

def extensions(n,p,A):
    # Keep one representative for each missing-edge set under relabelings.
    covered=set()
    def grow(i,edges):
        if i==n:
            yield edges
        else:
            for v in range(i):
                yield from grow(i+1,edges+((v,i),))
    for removed in combinations(pairs(p),A):
        if frozenset(removed) in covered:
            continue
        for perm in permutations(range(p)):
            covered.add(frozenset((min(perm[a],perm[b]),max(perm[a],perm[b]))
                                  for a,b in removed))
        core=tuple(e for e in pairs(p) if e not in removed)
        yield from grow(p,core)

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

def exact(g):
    """Solve the hitting-time equations once per target. Verify every row."""
    n=len(g)
    H=[[Q(0) for v in g] for u in g]
    for v in range(n):
        unknown=[i for i in range(n) if i!=v]
        mat=[[len(g[i]) if i==j else -int(j in g[i]) for j in unknown]+[len(g[i])]
             for i in unknown]
        # Integer elimination without divisions, small matrices only.
        for a,row in enumerate(mat):
            check(row[a]>0,'singular grounded Laplacian')
            for b in range(a+1,len(mat)):
                z=mat[b][a]
                if z:
                    mat[b]=[x*row[a]-y*z for x,y in zip(mat[b],row)]
        for a in reversed(range(n-1)):
            row=mat[a]
            H[unknown[a]][v]=Q(row[-1]-sum(row[b]*H[unknown[b]][v]
                                       for b in range(a+1,n-1) if row[b]),row[a])
        for i in unknown:
            check(len(g[i])*(H[i][v]-1)==sum(H[j][v] for j in g[i]),
                  'incorrect solution')
    return sum(max(H[i][j],H[j][i]) for i,j in pairs(n))

def certify_graphs(n,graphs,Z,stats):
    for edges in graphs:
        m=len(edges)
        g=adjacency(n,edges)
        W=distance_sum(g)
        stats['tested_graphs_including_duplicates']+=1
        # Foster on edges, R<=distance off edges; the other direction
        # costs at least distance, so HT <= 2m*(N+W-m)-W.
        if 2*m*(n-1+W-m)-W<Z:
            continue
        stats['solved_systems_graphs']+=1
        value=exact(g)
        check(value<Z,('exceptional graph ties or wins',n,edges,value,Z))

def certify_order(n):
    N=n-1
    Z,winner=target(n)
    clique=pairs(winner)+tuple((i-1,i) for i in range(winner,n))
    check(exact(adjacency(n,clique))==Z,'incorrect lollipop lower bound')
    W=S(n,N)
    c=max(Q(T(n,a+b)-T(n,a)-T(n,b),a*b*(N-a-b))
          for a in range(1,N) for b in range(1,N-a))
    low=[]
    exceptional=set()
    final_cliques=set()
    stats=Counter()
    for L in range(C(N)+1):
        m=N+L
        if 2*m*W-Q(W*W,C(n))<Z:
            continue
        if L==0 or 4*m<3*c:
            low.append(L)
            check(0<=L<=2,'unexpected low-rank case')
            certify_graphs(n,extra_edges(n,L),Z,stats)
            continue
        for h in range(2,N+1):
            p=h+1
            t=N-h
            for ell in range(max(1,L-C(t)),min(L,C(h))+1):
                A=C(h)-ell
                scale,k,d,dk,dd=profiles(h,A,True)
                B=scale*S(n,h)-k-t*d
                E=scale*T(n,h)-dk-t*dd
                V=2*m*W-T(n,N)-Q(L*(2*m*B-E),ell*scale)
                if V<Z:
                    continue
                check(L==ell,('more than one nonbridge block',n,L,h,ell))
                if A==0:
                    check(2*t<=n and p*(C(p)-t+1)>=2*t and
                          2*m*h*p>3*((h+4)*p+4*t),'clique criteria')
                    final_cliques.add(p)
                else:
                    check(A<p-1 and p<=6,'unexpected core')
                    exceptional.add((p,A))
    for p,A in sorted(exceptional):
        certify_graphs(n,extensions(n,p,A),Z,stats)
    check(winner in final_cliques and 2*winner>=n,'expected clique absent')
    return dict(n=n,target=str(Z),p=winner,low_ranks=low,cores=sorted(exceptional),
                cliques=sorted(final_cliques),**stats)

def run(verbose=False):
    out=[]
    for n in range(6,11):
        out.append(certify_order(n))
        if verbose:
            print(out[-1],flush=True)
    return out

if __name__=='__main__':
    run(True)
