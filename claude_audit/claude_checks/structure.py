"""structure.py - Claude's own builder of the Arc Kayles graph (page 4 of the draft) and
structural checks: simple, connected, maximum degree, 2-degenerate, planar (networkx),
vertex counts, and comparison with the output of Astra's build.py.
Usage: python3 structure.py <my tree file> <Astra folder>"""
import sys, itertools, random, importlib.util
import networkx as nx

L = (0, 1, 2, 3)
def Uh(h): return tuple(d for d in range(4, 16) if (d & ~3) != h)

def read_trees(path):
    T = {}
    for line in open(path):
        a = list(map(int, line.split()))
        h, q, n, x, ny = a[:5]
        T[(h, q)] = dict(n=n, x=x, ys=a[5:5 + ny], parents=a[5 + ny:])
    return T

def labels_of(n, arcs, s, hs):
    lab = [None] * n; lab[s] = hs; todo = [s]
    nb = [[] for _ in range(n)]
    for u, v in arcs: nb[u].append(v); nb[v].append(u)
    while todo:
        u = todo.pop()
        for v in nb[u]:
            if lab[v] is None: lab[v] = 12 ^ lab[u]; todo.append(v)
            elif lab[v] == lab[u]: return None
    return lab if None not in lab else None

def my_build(T, n, arcs, s, hs, order="astra"):
    """Graph as an edge list.  Vertex numbering follows the documented convention of build.py
    (B posts, then A posts, then the copies) so that the two outputs can be compared edge by edge."""
    lab = labels_of(n, arcs, s, hs)
    B = list(range(n)); A = {}; nxt = n
    for v in range(n):
        if v != s: A[v] = nxt; nxt += 1
    E = []
    for u, v in arcs: E.append((B[u], A[v]))
    def add_copy(key, postA, postB_x, postB_y):
        nonlocal nxt
        t = T[key]; base = nxt; nxt += t["n"]
        for c, p in enumerate(t["parents"], 1): E.append((base + c, base + p))
        if postA is not None: E.append((postA, base + t["x"]))
        if postB_x is not None: E.append((postB_x, base + t["x"]))
        if postB_y is not None:
            for y in t["ys"]: E.append((postB_y, base + y))
    for v in range(n):
        h = lab[v]
        qs = list(Uh(h)) + list(L)        # private indices first, then the shared ones (file order of arms.txt)
        for q in qs:
            if q in L:
                for _ in range(2): add_copy((h, q), A.get(v), None, B[v])
            else:
                if v != s:
                    for _ in range(4): add_copy((h, q), A[v], None, None)
                for _ in range(2): add_copy((h, q), None, B[v], None)
    return nxt, E, lab

def check(N, E, n, arcs, s, lab, T):
    G = nx.Graph(); G.add_nodes_from(range(N)); G.add_edges_from(E)
    res = {}
    res["simple"] = (G.number_of_edges() == len(E)) and all(a != b for a, b in E)
    res["connected"] = nx.is_connected(G)
    res["maxdeg"] = max(d for _, d in G.degree())
    res["degeneracy"] = max(nx.core_number(G).values())
    res["planar"] = nx.check_planarity(G)[0]
    size = {}
    for h in (4, 8):
        priv = sum(T[(h, q)]["n"] for q in Uh(h)); sh = sum(T[(h, q)]["n"] for q in L)
        size[h] = (1 + 2 * priv + 2 * sh, 2 + 6 * priv + 2 * sh)
    res["count_ok"] = N == sum(size[lab[v]][0 if v == s else 1] for v in range(n))
    indeg = [0] * n; outdeg = [0] * n
    for u, v in arcs: outdeg[u] += 1; indeg[v] += 1
    res["post_degrees_ok"] = all(G.degree(v) == 48 + outdeg[v] for v in range(n)) and \
        all(G.degree(n + i) == 40 + indeg[v] for i, v in enumerate(w for w in range(n) if w != s))
    return res, G

def valid_source(n, arcs, s):
    if len(set(arcs)) != len(arcs) or any(u == v for u, v in arcs): return False
    indeg = [0] * n; outdeg = [0] * n
    for u, v in arcs: outdeg[u] += 1; indeg[v] += 1
    if indeg[s] != 0 or outdeg[s] == 0: return False
    if any(max(indeg[v], outdeg[v]) > 2 or indeg[v] + outdeg[v] > 3 for v in range(n)): return False
    if labels_of(n, arcs, s, 4) is None: return False            # bipartite and weakly connected
    seen = {s}; todo = [s]                                        # every vertex reachable from s
    while todo:
        u = todo.pop()
        for a, b in arcs:
            if a == u and b not in seen: seen.add(b); todo.append(b)
    if len(seen) != n: return False
    H = nx.Graph(); H.add_nodes_from(range(n)); H.add_edges_from(arcs)
    return nx.check_planarity(H)[0]

if __name__ == "__main__":
    T = read_trees(sys.argv[1]); astra = sys.argv[2]
    spec = importlib.util.spec_from_file_location("astra_build", astra + "/build.py")
    ab = importlib.util.module_from_spec(spec); spec.loader.exec_module(ab)
    from pathlib import Path
    table = ab.read_arms(Path(astra + "/arms.txt"))
    samples = [("singleton", 1, 0, []), ("one-arc", 2, 0, [(0, 1)]),
               ("reachable-2-cycle", 3, 0, [(0, 1), (1, 2), (2, 1)]),
               ("split-merge", 7, 3, [(3, 0), (3, 1), (0, 2), (1, 2), (2, 4), (4, 5), (4, 6)])]
    # all valid sources with 2 to 4 vertices and start 0, plus random ones with 5 to 9 vertices
    for n in (2, 3, 4):
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v and v != 0]
        for m in range(n - 1, 2 * n):
            for arcs in itertools.combinations(pairs, m):
                if valid_source(n, list(arcs), 0): samples.append(("all-n%d" % n, n, 0, list(arcs)))
    rng = random.Random(20261219); tries = 0; got = 0
    while got < 40 and tries < 400000:
        tries += 1
        n = rng.randint(5, 9)
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v and v != 0]
        arcs = rng.sample(pairs, rng.randint(n - 1, min(len(pairs), (3 * n) // 2)))
        if valid_source(n, arcs, 0): samples.append(("random-n%d" % n, n, 0, arcs)); got += 1
    print("sources tested:", len(samples), "(4 of Astra, all valid sources with 2-4 vertices, %d random with 5-9 vertices)" % got)
    agg = dict(cases=0, simple=0, connected=0, planar=0, deg50=0, degen2=0, count=0, postdeg=0, same_as_astra=0, maxdeg=0, maxN=0)
    bad = []
    for name, n, s, arcs in samples:
        for hs in (4, 8):
            N, E, lab = my_build(T, n, arcs, s, hs)
            res, G = check(N, E, n, arcs, s, lab, T)
            g2 = ab.build(n, arcs, s, table, hs)
            same = (len(g2) == N) and all(set(G.neighbors(v)) == g2[v] for v in range(N))
            agg["cases"] += 1; agg["simple"] += res["simple"]; agg["connected"] += res["connected"]
            agg["planar"] += res["planar"]; agg["deg50"] += res["maxdeg"] <= 50; agg["degen2"] += res["degeneracy"] <= 2
            agg["count"] += res["count_ok"]; agg["postdeg"] += res["post_degrees_ok"]; agg["same_as_astra"] += same
            agg["maxdeg"] = max(agg["maxdeg"], res["maxdeg"]); agg["maxN"] = max(agg["maxN"], N)
            if not (res["simple"] and res["connected"] and res["planar"] and res["maxdeg"] <= 50 and res["degeneracy"] <= 2 and res["count_ok"] and res["post_degrees_ok"] and same):
                bad.append((name, n, s, arcs, hs, res, same))
    print(agg)
    print("problems:", len(bad)); [print("   ", b) for b in bad[:5]]
