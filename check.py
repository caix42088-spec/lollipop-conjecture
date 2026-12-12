"""Independent small-order checks for the research note. Python 3.11+ and NetworkX."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt

import networkx as nx


def hit_times(G, target):
    """Solve d(u)H(u)-sum_{v~u}H(v)=d(u), H(target)=0 by rational elimination."""
    U = [u for u in G if u != target]
    A = [[Q(G.degree[u] if u == v else -int(G.has_edge(u, v))) for v in U]
         + [Q(G.degree[u])] for u in U]
    # The grounded Laplacian is positive definite, so all these pivots exist.
    for i, row in enumerate(A):
        factor = row[i]
        assert factor > 0
        row[i:] = [x / factor for x in row[i:]]
        for j in range(i + 1, len(U)):
            if A[j][i]:
                c = A[j][i]
                A[j][i:] = [x - c*y for x, y in zip(A[j][i:], row[i:])]
    H = {target: Q(0)}
    for i in reversed(range(len(U))):
        H[U[i]] = A[i][-1] - sum(A[i][j]*H[U[j]] for j in range(i+1, len(U)))
    for u in U:
        assert G.degree[u]*H[u] - sum(H[v] for v in G[u]) == G.degree[u]
    return H


def index_and_bridge_checks(G):
    H = {v: hit_times(G, v) for v in G}
    bridges = list(nx.bridges(G))
    for a, b in bridges:
        for u, v in ((a, b), (b, a)):
            A = nx.node_connected_component(nx.restricted_view(G, [], [(u, v)]), u)
            assert H[v][u] == 2*G.subgraph(A).number_of_edges() + 1
    return sum(max(H[v][u], H[u][v]) for u, v in combinations(G, 2)), len(bridges)


def check_rooted(G, root):
    """Test the counting arguments for a contracted core on a simple graph."""
    T = nx.bfs_tree(G, root)
    dist = nx.single_source_shortest_path_length(G, root)
    order = list(nx.topological_sort(T))[1:]
    sub = {}
    for x in reversed(order):
        sub[x] = {x}
        for y in T[x]:
            sub[x].update(sub[y])
    vertices = sorted(order, key=lambda u: len(sub[u]))
    number = {u: i for i, u in enumerate(vertices, 1)}
    t = len(vertices)
    n = t + 1
    incomparable = {frozenset((x, y)) for x, y in combinations(vertices, 2)
                    if x not in sub[y] and y not in sub[x]}
    B = len(incomparable)
    b = t - max(dist.values())
    assert B == sum(number[x] - len(sub[x]) for x in vertices)
    assert B == t*(t+1)//2 - sum(dist.values())
    assert B >= b*(b+1)//2
    for v in vertices:
        assert number[v]-len(sub[v]) == sum(
            frozenset((u, v)) in incomparable for u in vertices if number[u] < number[v])
    k = T.out_degree(root)
    assert 2*B >= (k-1)*(2*t-k)
    chords = []
    for x, y in G.edges:
        if T.has_edge(x, y) or T.has_edge(y, x):
            continue
        assert frozenset((x, y)) in incomparable
        chords.append(tuple(sorted((x, y), key=number.get)))
    # Vary the subtree cutoff so small examples exercise both classes.
    for cutoff in range(1, t+1):
        heavy = Counter(u for u, v in chords if len(sub[v]) > cutoff)
        for u, count in heavy.items():
            assert count * cutoff <= 3*t
            assert sum(u in pair for pair in incomparable) > cutoff
        assert sum(heavy.values()) * cutoff**2 <= 6*n*B
    if nx.is_tree(G):
        return
    for u, v in T.edges:
        view = nx.restricted_view(G, [], [(u, v)])
        distance = nx.single_source_shortest_path_length(view, u).get(v)
        if distance is not None:
            assert distance + 1 <= 4*b + 2


def constants():
    # Exact enclosures of all limiting coefficients used for the strict margins.
    scale = 10**12
    r = isqrt(21*scale**2)
    lo = (1 + Q(r, scale))/10
    hi = (1 + Q(r+1, scale))/10
    assert lo*lo*(2*lo-1) > Q(3, 100)
    assert lo*lo*(lo-Q(1, 20)) > Q(15, 100)
    assert Q(13, 100) < lo*lo*(1-hi) < hi*hi*(1-lo) < Q(14, 100)
    assert lo**3*(1-hi)/5 > Q(1, 100)
    assert 4*Q(2, 1000)/(1-hi) < Q(2, 100)
    assert Q(3, 100) - Q(2, 100) - Q(14, 100)*Q(2, 100) > Q(5, 1000)
    assert Q(1, 100) - Q(14, 100)*Q(2, 1000) > 0
    print("strict limiting margins verified with rational enclosures")


def main():
    constants()
    counts = Counter()
    best = {}
    winners = {}
    roots = bridges = 0
    for G in nx.graph_atlas_g():
        n = len(G)
        if n < 2 or not nx.is_connected(G):
            continue
        counts[n] += 1
        value, num = index_and_bridge_checks(G)
        bridges += num
        for root in G:
            check_rooted(G, root)
            roots += 1
        if n not in best or value > best[n]:
            best[n] = value
            winners[n] = [G]
        elif value == best[n]:
            winners[n].append(G)
    assert counts == {2: 1, 3: 2, 4: 6, 5: 21, 6: 112, 7: 853}
    for n in sorted(counts):
        assert len(winners[n]) == 1
        q = next(q for q in range(2, n+1)
                 if nx.is_isomorphic(winners[n][0], nx.lollipop_graph(q, n-q)))
        print(f"n={n}  graphs={counts[n]}  best={best[n]}  unique=L({n},{q})")
    assert best[6] == 224 and best[7] == Q(933, 2)
    assert index_and_bridge_checks(nx.path_graph(6))[0] == 223
    print(f"total graphs={sum(counts.values())}  rooted cases={roots}  bridges={bridges}")
    print("Finite checks only. The eventual theorem and the full conjecture need proofs.")


if __name__ == "__main__":
    main()
