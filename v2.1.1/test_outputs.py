"""Check expanded graphs, including cycles that could use several sites.
Run with Python 3.10+ and NetworkX, from the directory of this file.
"""
from collections import deque
from pathlib import Path
from itertools import combinations
import sys
import networkx as nx
sys.path.insert(0, str(Path(__file__).resolve().parent))
from build import prepare, build, read_arms, smaller_label, require, exact_degree
MIN_GIRTH = 10
LIMIT_TWICE = 2003


def test_cycles(adj, n):
    # Removing all B posts leaves a forest. Every cycle therefore contains a B.
    # A shortest cycle through such a root causes a non-tree edge with endpoints
    # at distance sum at most its length minus one. A collision yields a closed
    # walk containing a cycle no longer than the bound we compute.
    best = float('inf')
    for root in range(n):
        depth, prev = {root:0}, {root:-1}
        todo = deque([root])
        while todo:
            x = todo.popleft()
            if 2*depth[x] > MIN_GIRTH:
                continue
            for y in adj[x]:
                if y not in depth:
                    prev[y] = x
                    depth[y] = depth[x]+1
                    todo.append(y)
                elif prev[x] != y and prev[y] != x:
                    best = min(best, depth[x]+depth[y]+1)
    require(best >= MIN_GIRTH, "cycle too short")
    return best


def cases():
    # Enumerate every source on at most four vertices for the fixed start 0.
    for n in range(1,5):
        allowed = [(i,j) for i in range(n) for j in range(1,n) if i!=j]
        for m in range(n-1, 3*n//2+1):
            for arcs in combinations(allowed,m):
                G = nx.DiGraph()
                G.add_nodes_from(range(n))
                G.add_edges_from(arcs)
                if any(G.degree(u)>3 or max(G.in_degree(u),G.out_degree(u))>2 for u in G):
                    continue
                if nx.is_weakly_connected(G) and nx.is_bipartite(G):
                    yield 'small', n, 0, arcs
    yield 'six',6,0,[(0,3),(0,4),(1,4),(1,5),(2,5),(2,3)]
    yield 'two squares',8,0,[(0,2),(0,3),(1,2),(1,3),(2,4),(4,6),(4,7),(5,6),(5,7)]
    yield 'reachable square',5,4,[(4,0),(4,1),(0,2),(0,3),(1,2),(1,3)]
    yield 'split-merge',7,3,[(3,0),(3,1),(0,2),(1,2),(2,4),(4,5),(4,6)]


use_exact = "--exact-degree" in sys.argv
table = read_arms(Path(__file__).with_name('trees.txt'))
count = changed = max_order = tight = degree34 = 0
for name,n,s,arcs in cases():
    N, edges = prepare(n,arcs,s)
    require(N <= n+n//2, "subdivision size")
    changed += int(N != n)
    if use_exact:
        N, edges = exact_degree(N, edges, s)
        require(N <= max(3*n//2,n+2), "extension size")
    H = nx.Graph([(('B',u),('A',v)) for u,v in edges])
    require(not edges or nx.is_forest(H), "external cycle remains")
    if name != 'small':
        print(name,n,N)
    best = smaller_label(N, edges, s)
    for h in (4,8):
        adj = build(N, edges, s, table, h)
        max_order = max(len(adj),max_order)
        if h == best:
            require(len(adj) <= LIMIT_TWICE*N//2-550, "wrong size")
        graph = nx.Graph()
        graph.add_nodes_from(range(len(adj)))
        graph.add_edges_from((i,j) for i,ns in enumerate(adj) for j in ns)
        require(nx.is_connected(graph) and nx.is_bipartite(graph), "connectivity or color")
        require(max(nx.core_number(graph).values()) == 2, "degeneracy")
        degree34 += int(max(dict(graph.degree()).values())==34)
        ok, embedding = nx.check_planarity(graph)
        require(ok, "embedding failed")
        embedding.check_structure()
        tight += int(test_cycles(adj,N)==MIN_GIRTH)
        count += 1
require(count == 224, "unexpected count")
require(tight == count, "expected girth exactly ten")
if use_exact:
    require(degree34 == count, "maximum degree below 34")
print("sources",count//2,"requiring subdivisions",changed)
print("outputs",count,"degree 34",degree34,"girth exactly",MIN_GIRTH,tight,"largest order",max_order)
print("All expanded graph checks passed.")
