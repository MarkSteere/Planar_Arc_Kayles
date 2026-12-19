#!/usr/bin/env python3
r"""Build the undirected Arc Kayles instance from normalized vertex Geography.

Run in the directory containing build.py and arms.txt, for example

    printf '3 3 0\n0 1\n1 2\n2 1\n' | python3 build.py > graph.txt
    python3 build.py --self-test

Input is n m s followed by m ordered pairs u v for arcs u -> v.
The source is promised planar, weakly connected, simple as a digraph,
bipartite, with indegree and outdegree at most 2, sum at most 3,
and indegree zero at s. Oppositely directed arcs are allowed. Planarity
is a promise. No embedding is needed to emit the graph.

Output is N M followed by M unordered pairs, one per line. All vertex
numbers are zero-based. B(v) has number v. The n-1 vertices A(v) come
next in increasing order of v, skipping s. The rest are tree vertices.
The structural checks run before output. See check.cpp for game values.
"""

import argparse
from collections import deque
from pathlib import Path
import sys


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
        ports = {x, *ys}
        require(len(ports) == width + 1 and min(ports) >= 0 and max(ports) < size,
                "bad distinguished vertices")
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
        for y in ys:
            edge(y_terminal, base + y)

    for u, v in arcs:
        edge(u, a[v])
    for v, h in enumerate(labels):
        for q, arm in table[h].items():
            if q < 4:
                # At s the same shared trees retain only the four B edges.
                for _ in range(2):
                    copy_arm(arm, a[v], v)
            else:
                if v != s:
                    for _ in range(4):
                        copy_arm(arm, a[v])
                for _ in range(2):
                    copy_arm(arm, v)

    # Independent counts for the accompanying 24 trees, indexed by label.
    start_size = {4: 579, 8: 801}
    other_size = {4: 1156, 8: 1730}
    expected = start_size[start_label] + sum(
        other_size[h] for v, h in enumerate(labels) if v != s)
    require(len(graph) == expected, "wrong vertex count")
    require(sum(map(len, graph)) == 2 * (expected + 23 + 30 * (n - 1) + len(arcs)),
            "wrong edge count")
    for v in range(n):
        require(len(graph[v]) == 48 + outgoing[v], "wrong B degree")
        if v != s:
            require(len(graph[a[v]]) == 40 + incoming[v], "wrong A degree")
    require(all(a[v] in graph[u] for u, v in arcs), "missing external edge")
    check_structure(graph)
    return graph


def check_structure(graph):
    degree = list(map(len, graph))
    require(max(degree) <= 50, "maximum degree above 50")
    seen, todo = {0}, [0]
    while todo:
        for v in graph[todo.pop()]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    require(len(seen) == len(graph), "output is disconnected")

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


def self_test(table):
    cases = [
        ("singleton", 1, 0, []),
        ("one-arc", 2, 0, [(0, 1)]),
        ("reachable-2-cycle", 3, 0, [(0, 1), (1, 2), (2, 1)]),
        ("split-merge", 7, 3, [(3, 0), (3, 1), (0, 2), (1, 2),
                               (2, 4), (4, 5), (4, 6)]),
    ]
    print("case h(s) N M max_degree")
    for name, n, s, arcs in cases:
        for h in (4, 8):
            graph = build(n, arcs, s, table, h)
            print(name, h, len(graph), sum(map(len, graph)) // 2, max(map(len, graph)))
    print("All 8 passed. Counts, simplicity, external edges, terminal degrees,")
    print("maximum degree <= 50, connectivity and 2-degeneracy checked.")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--start-label", type=int, choices=(4, 8), default=4)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    table = read_arms(Path(__file__).resolve().with_name("arms.txt"))
    if args.self_test:
        self_test(table)
        return
    n, m, s, *pairs = map(int, sys.stdin.buffer.read().split())
    require(len(pairs) == 2 * m, "arc count mismatch")
    arcs = list(zip(pairs[::2], pairs[1::2]))
    graph = build(n, arcs, s, table, args.start_label)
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
