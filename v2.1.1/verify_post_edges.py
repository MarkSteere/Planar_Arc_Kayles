#!/usr/bin/env python3
"""Cross-check every post attachment and every tree edge against trees.txt.

Check each sampled output by stripping all posts and comparing the multiset
of remaining components together with every edge to a post. Within each
component the labels are the increasing order of its vertices, consistent
with build.py. The table is parsed directly from the file. There are no
third-party dependencies.
"""
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from build import build, prepare, read_arms

data = Path(__file__).with_name("trees.txt")
table = read_arms(data)

# Independently transcribed from the construction. A repeated index
# calls for a second physical copy, with only one B spoke on each.
private_exits = {4: (3, 9, 11, 11, 14, 15), 8: (3, 12, 12, 14, 15, 15)}


def check(n, s, arcs, labels):
    graph = build(n, arcs, s, table, labels[s])
    post_count = 2*n - 1
    B = list(range(n))
    A = list(range(n, post_count))
    A.insert(s, None)
    expected = Counter()
    for line in data.read_text().splitlines():
        h, q, k, x, *p = map(int, line.split())
        parent = p[-(k-1):]
        exits = [y for y in p[:len(p)-len(parent)] if y >= 0]
        tree = tuple((a, b) for b, a in enumerate(parent, 1))
        for site, label in enumerate(labels):
            if h != label:
                continue
            entry = [(A[site], x)] if site != s else []
            if q <= 3:
                spokes = entry + [(B[site], y) for y in exits]
                expected[tree, tuple(sorted(spokes))] += 2
            elif site != s:
                expected[tree, tuple(entry)] += 3
            if q in private_exits[h]:
                expected[tree, ((B[site], x),)] += private_exits[h].count(q)
    posts = {(u, v) for u in range(post_count) for v in graph[u] if u < v < post_count}
    assert posts == {(B[u], A[v]) for u,v in arcs}
    seen = set()
    actual = Counter()
    for first in range(post_count, len(graph)):
        if first in seen:
            continue
        seen.add(first)
        block = [first]
        for u in block:
            for v in graph[u]:
                if v >= post_count and v not in seen:
                    seen.add(v)
                    block.append(v)
        order = sorted(block)
        assert list(range(first, first + len(block))) == order
        edges = tuple((v-first, u-first) for u in order for v in graph[u] if post_count <= v < u)
        spokes = tuple(sorted((v, u-first) for u in order for v in graph[u] if v < post_count))
        actual[edges, spokes] += 1
    assert actual == expected
    assert sum(actual.values()) == 14 + 38*(n-1)
    return len(graph), sum(map(len, graph))//2, sum(actual.values())


if __name__ == '__main__':
    if not __debug__:
        sys.exit("Assertions must be enabled")
    total = Counter()
    # For each external cycle, this builder chooses the first arc out
    # of the smallest tail. The expected replacements below are literal.
    square = [(0,2), (0,3), (1,2), (1,3)]
    hexagon = [(0,3), (0,4), (1,4), (1,5), (2,5), (2,3)]
    two = square + [(2,4), (4,6), (4,7), (5,6), (5,7)]
    for s, original, col, replaced in [
        (0, [], [0], []),
        (0, [(0,1)], [0,1], []),
        (0, [(0,1), (1,2), (2,1)], [0,1,0], []),
        (3, [(3,0), (3,1), (0,2), (1,2), (2,4), (4,5), (4,6)], [1,1,0,0,1,0,0], []),
        (0, square, [0,0,1,1], [(0,2)]),
        (0, hexagon, [0,0,0,1,1,1], [(0,3)]),
        (0, two, [0,0,1,1,0,0,1,1], [(0,2),(4,6)]),
    ]:
        n, arcs = prepare(len(col), original, s)
        wanted = set(original)
        for u, v in replaced:
            a, b = len(col), len(col)+1
            wanted.remove((u,v))
            wanted.update([(u,a), (a,b), (b,v)])
            col.extend([col[v], col[u]])
        assert n == len(col) and len(arcs) == len(wanted) and set(arcs) == wanted
        assert col[s] == 0 and all(col[u] != col[v] for u,v in arcs)
        for h in (4,8):
            labels = [h if i == 0 else h^12 for i in col]
            size, m, copies = check(n, s, arcs, labels)
            total.update(graphs=1, vertices=size, edges=m, copies=copies)
    print("All post and tree comparisons passed.", dict(total))
