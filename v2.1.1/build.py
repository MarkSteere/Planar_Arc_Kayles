#!/usr/bin/env python3
r"""Build the undirected Arc Kayles instance from normalized vertex Geography.

Run in the directory containing build.py and trees.txt, for example

    printf '3 3 0\n0 1\n1 2\n2 1\n' | python3 build.py > graph.txt
    python3 build.py --self-test

Input is n m s followed by m ordered pairs u v for arcs u -> v.
The source is promised planar, weakly connected, simple as a digraph,
bipartite, with indegree and outdegree at most 2, sum at most 3,
and indegree zero at s. Oppositely directed arcs are allowed. Planarity
is a promise. No embedding is needed to emit the graph. By default choose
the smaller of the two color assignments. Use --start-label to override.

Output gives vertex and edge counts followed by one unordered pair per
line. Vertex numbers start at zero. One source arc per external cycle
gets two new vertices. With --exact-degree, if the prepared source has
no indegree-two vertex, extend a sink by a forced pair of moves (page 10).
Let N count the sites after both steps. New sites follow the original n.
B(v) has number v. The N-1 posts A(v) are numbered from N in order of v,
skipping s. Tree vertices follow. The lower-level build() expects the
source to have already been prepared.
"""

import argparse
from collections import deque
from pathlib import Path
import sys


# Each listed index means a *fresh* tree, attached only by Bx.
EXIT_ONLY = {4: (3, 9, 11, 11, 14, 15), 8: (3, 12, 12, 14, 15, 15)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_arms(path):
    """Index the parent lists and distinguished vertices by (h, q)."""
    table = {4: {}, 8: {}}
    for line in path.read_text(encoding="ascii").splitlines():
        h, q, size, x, *tail = map(int, line.split())
        width = 4 if q < 4 else 0
        ys, parents = tail[:width], tail[width:]
        require(h in table and q not in table[h], "bad or duplicate arm key")
        require(len(parents) == size - 1 and
                all(0 <= p < i for i, p in enumerate(parents, 1)), "bad tree")
        if q < 4:
            require(0 <= q and len(ys) == 4 and ys[q ^ 3] == -1 and ys.count(-1) == 1,
                    "missing exit mark at wrong index")
            ys = [y for y in ys if y != -1]
        ports = {x, *ys}
        require(len(ports) == len(ys) + 1 and min(ports) >= 0 and max(ports) < size,
                "bad distinguished vertices")
        color = [0]
        for parent in parents:
            color.append(1 - color[parent])
        require(all(color[y] == color[x] for y in ys), "marks in different color classes")
        table[h][q] = (size, x, ys, parents)
    for h in table:
        require(set(table[h]) == {q for q in range(16) if (q & ~3) != h},
                "wrong set of arm keys")
    return table


def color_source(n, arcs, s, start_label):
    require(0 <= s < n and start_label in (4, 8), "bad start or label")
    require(len(set(arcs)) == len(arcs), "duplicate arc")
    incoming, outgoing = [0] * n, [0] * n
    neighbors = [[] for _ in range(n)]
    for u, v in arcs:
        require(0 <= u < n and 0 <= v < n, "bad endpoint")
        outgoing[u] += 1
        incoming[v] += 1
        neighbors[u].append(v)
        neighbors[v].append(u)
    require(incoming[s] == 0, "start has incoming arcs")
    for i, j in zip(incoming, outgoing):
        require(max(i, j) <= 2 and i + j <= 3, "bad source degree")

    labels = [None] * n
    labels[s] = start_label
    todo = [s]
    while todo:
        u = todo.pop()
        for v in neighbors[u]:
            if labels[v] is None:
                labels[v] = 12 ^ labels[u]
                todo.append(v)
            require(labels[v] != labels[u], "source is not bipartite")
    require(None not in labels, "source is disconnected")
    return labels, incoming, outgoing


def build(n, arcs, s, table, start_label=4):
    """Return checked adjacency sets. Allocate a fresh tree for every copy."""
    labels, incoming, outgoing = color_source(n, arcs, s, start_label)
    graph = [set() for _ in range(n)]  # The B vertices.
    a = [None] * n
    for v in range(n):
        if v != s:
            a[v] = len(graph)
            graph.append(set())

    def edge(u, v):
        require(u != v and v not in graph[u], "loop or repeated edge")
        graph[u].add(v)
        graph[v].add(u)

    def copy_arm(arm, x_terminal, y_terminal=None):
        size, x, ys, parents = arm
        base = len(graph)
        graph.extend(set() for _ in range(size))
        for i, p in enumerate(parents, 1):
            edge(base + i, base + p)
        if x_terminal is not None:
            edge(x_terminal, base + x)
        if y_terminal is not None:
            for y in ys:
                edge(y_terminal, base + y)

    for u, v in arcs:
        edge(u, a[v])
    for v, h in enumerate(labels):
        for q, arm in table[h].items():
            if q < 4:
                # At s the same shared trees retain only the three B edges.
                for _ in range(2):
                    copy_arm(arm, a[v], v)
            elif v != s:
                for _ in range(3):
                    copy_arm(arm, a[v])
        for t in EXIT_ONLY[h]:
            # Even a row with y marks (t = 3) has only one spoke in this role.
            copy_arm(table[h][t], v)

    # Independent counts for the accompanying 24 trees, indexed by label.
    start_size = {4: 456, 8: 447}
    other_size = {4: 937, 8: 1066}
    expected = start_size[start_label] + sum(
        other_size[h] for v, h in enumerate(labels) if v != s)
    require(len(graph) == expected, "wrong vertex count")
    require(sum(map(len, graph)) == 2 * (expected + 15 + 22 * (n - 1) + len(arcs)),
            "wrong edge count")
    for v in range(n):
        require(len(graph[v]) == {4: 30, 8: 30}[labels[v]] + outgoing[v], "wrong B degree")
        if v != s:
            require(len(graph[a[v]]) == 32 + incoming[v], "wrong A degree")
    require(all(a[v] in graph[u] for u, v in arcs), "missing external edge")
    check_structure(graph)
    return graph


def check_structure(graph):
    degree = list(map(len, graph))
    require(max(degree) <= 34, "maximum degree above 34")
    color, todo = {0: 0}, [0]
    while todo:
        u = todo.pop()
        for v in graph[u]:
            if v not in color:
                color[v] = 1 - color[u]
                todo.append(v)
            require(color[u] != color[v], "output is not bipartite")
    require(len(color) == len(graph), "output is disconnected")

    # Each vertex enters the queue once, initially or when it reaches 2.
    queue = deque(v for v, d in enumerate(degree) if d <= 2)
    removed = 0
    while queue:
        v = queue.popleft()
        removed += 1
        degree[v] = -1
        for u in graph[v]:
            if degree[u] > 0:
                degree[u] -= 1
                if degree[u] == 2:
                    queue.append(u)
    require(removed == len(graph), "nonempty 3-core")


def smaller_label(n, arcs, s):
    """Choose between the two labelings using the site counts in the paper."""
    labels, _, _ = color_source(n, arcs, s, 4)
    a = labels.count(4) - 1
    b = labels.count(8)
    size4, size8 = 456 + 937*a + 1066*b, 447 + 1066*a + 937*b
    require(size4 + size8 == (2003*n - 1100), "mean order mismatch")
    return 4 if size4 <= size8 else 8


def prepare(n, arcs, s):
    """Break every cycle in the graph of external edges by selecting one arc.
    The two sets of post indices in this helper are B=0..n-1 and A=n..2n-1.
    At each original vertex at most one post can have degree two.
    """
    _, inc, out = color_source(n, arcs, s, 4)
    adj = [[] for _ in range(2*n)]
    for u,v in arcs:
        adj[u].append(n+v)
        adj[n+v].append(u)
    seen, chosen = set(), set()
    for start in range(2*n):
        if start in seen:
            continue
        seen.add(start)
        stack = [start]
        cycle = True
        while stack:
            w = stack.pop()
            if len(adj[w]) != 2:
                cycle = False
            for z in adj[w]:
                if z not in seen:
                    seen.add(z)
                    stack.append(z)
        if cycle:
            # All B indices precede the A indices.
            u, v = start, adj[start][0]-n
            require(u < n and inc[v] == 2 and out[v] <= 1, "invalid cycle head")
            chosen.add((u,v))
    require(4*len(chosen) <= n, "too many external cycles")
    result, size = [], n
    for u,v in arcs:
        if (u,v) in chosen:
            result.extend([(u,size),(size,size+1),(size+1,v)])
            size += 2
        else:
            result.append((u,v))
    color_source(size, result, s, 4)
    return size, result


def exact_degree(n, arcs, s):
    """After prepare(), force indegree two while preserving the initial value."""
    _, incoming, outgoing = color_source(n, arcs, s, 4)
    if 2 in incoming:
        return n, arcs
    # No arc enters s, so at most n-1 arcs remain. A sink must exist.
    v = outgoing.index(0)
    a, b = n, n+1
    return n+2, list(arcs)+[(v,a),(a,b),(b,a)]


def self_test(table):
    cases = [
        ("external-4",4,0,[(0,2),(0,3),(1,2),(1,3)]),
        ("external-6",6,0,[(0,3),(0,4),(1,4),(1,5),(2,5),(2,3)]),
        ("singleton", 1, 0, []),
        ("one-arc", 2, 0, [(0, 1)]),
        ("reachable-2-cycle", 3, 0, [(0, 1), (1, 2), (2, 1)]),
        ("split-merge", 7, 3, [(3, 0), (3, 1), (0, 2), (1, 2),
                               (2, 4), (4, 5), (4, 6)]),
    ]
    print("case h(s) vertices edges max_degree")
    for name, n, s, arcs in cases:
        n, arcs = prepare(n, arcs, s)
        best = smaller_label(n, arcs, s)
        orders = {}
        for h in (4, 8):
            graph = build(n, arcs, s, table, h)
            orders[h] = len(graph)
            print(name, h, len(graph), sum(map(len, graph)) // 2, max(map(len, graph)))
        require(orders[best] == min(orders.values()) <= (2003*n)//2-550, "wrong coloring choice")
    print("All 12 passed. Counts, simplicity, external edges, terminal degrees,")
    print("bipartiteness, maximum degree <= 34, connectivity and 2-degeneracy checked.")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--start-label", type=int, choices=(4, 8), default=None)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--exact-degree", action="store_true",
                        help="ensure maximum degree exactly 34 (see page 10)")
    args = parser.parse_args()
    table = read_arms(Path(__file__).resolve().with_name("trees.txt"))
    if args.self_test:
        self_test(table)
        return
    n, m, s, *pairs = map(int, sys.stdin.buffer.read().split())
    require(len(pairs) == 2 * m, "arc count mismatch")
    arcs = list(zip(pairs[::2], pairs[1::2]))
    n, arcs = prepare(n, arcs, s)
    if args.exact_degree:
        n, arcs = exact_degree(n, arcs, s)
    label = args.start_label or smaller_label(n, arcs, s)
    graph = build(n, arcs, s, table, label)
    if args.exact_degree:
        require(max(map(len,graph)) == 34, "exact degree check failed")
    if args.start_label is None:
        require(len(graph) <= (2003*n)//2-550, "order bound")
    print(len(graph), sum(map(len, graph)) // 2)
    for u, neighbors in enumerate(graph):
        for v in sorted(neighbors):
            if u < v:
                print(u, v)


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        sys.exit(str(exc))
