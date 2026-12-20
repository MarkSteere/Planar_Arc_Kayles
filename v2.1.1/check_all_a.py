"""Check both pair counts and the local induction for arbitrarily damaged A sites.

Supply the bipartite trees.txt as a single argument. Python 3.10+, no packages.
Use one representative per class of identical copies within an index. Remnants
are distinguished by their labelled vertex sets. A missing copy uses its slot.
The checked family includes states that may not arise on any path from the start.
This program does not verify other post patterns, planarity or source hardness.
"""
from collections import Counter, namedtuple
from functools import cache
from itertools import product, combinations
from pathlib import Path
import sys

if not __debug__:
    raise ValueError("Enable assertions.")

# Data in one row, with a specified prior exception (intact = -1, absent = 0).
Stat = namedtuple('Stat', 'value moves replies low mask')


def row(h, q, n, x, *fields):
    k = 4 if q < 4 else 0
    y, parents = fields[:k], fields[k:]
    assert len(parents) == n-1 and 1 <= n <= 43
    assert 0 <= x < n and (not k or y[q ^ 3] == -1)
    marks = [i for i in y if i != -1]
    assert len(set([x] + marks)) == (4 if k else 1)
    adj = [0] * n
    edges = []
    for v, u in enumerate(parents, 1):
        assert 0 <= u < v
        adj[v] |= 1 << u
        adj[u] |= 1 << v
        edges.append((1 << v) | (1 << u))

    def component(vertices, b):
        frontier = b & vertices
        reached = 0
        while frontier:
            i = frontier & -frontier
            reached |= i
            frontier = (frontier | adj[i.bit_length()-1]) & vertices & ~reached
        return reached

    @cache
    def value(vertices):
        if not vertices:
            return 0
        c = component(vertices, vertices & -vertices)
        if c != vertices:
            return value(c) ^ value(vertices ^ c)
        options = {value(vertices ^ e) for e in edges if vertices & e == e}
        return next(i for i in range(len(options) + 1) if i not in options)

    root, full = 1 << x, (1 << n)-1
    z = value(full)
    assert z == h ^ 12 and z ^ value(full ^ root) == q
    via_e = {component(full ^ e, root) for e in edges}
    via_y = {component(full ^ (1 << m), root) for m in marks}
    entry = via_e | via_y | {0}
    todo = entry - {0}
    closed = {0}
    while todo:
        s = todo.pop()
        closed.add(s)
        for e in edges:
            if e & s == e and value(s) ^ value(s ^ e) < 4:
                d = component(s ^ e, root)
                if d not in closed:
                    todo.add(d)

    copies = 2 if q < 4 else 3
    options = {}
    for exc in closed | {-1}:
        free = copies - int(exc != -1)
        assert free >= 1
        w = z if free % 2 else 0
        if exc > 0:
            w ^= value(exc)
        assert w < 16
        moves = replies = low = mask = 0
        for tree in ([full, exc] if exc > 0 else [full]):
            # The spoke consumes the sole remaining post, changing the label term by h.
            assert value(tree) ^ value(tree ^ root) != h
            moves += 1
            for e in edges:
                if tree & e != e:
                    continue
                moves += 1
                v = tree ^ e
                d = value(tree) ^ value(v)
                assert 1 <= d < 16
                if tree == full:
                    assert d >= 4 and (d & ~3) != h
                regular = (tree != full or exc == -1) and component(v, root) in closed
                if d < 4:
                    assert regular and tree != full
                    mask |= 1 << d
                    low += 1
                else:
                    # Check the page 8 answer even for regular options. Another
                    # row has at least one intact copy. For this row, subtract
                    # the just-hit copy if it was intact before this move.
                    target = h ^ d
                    assert (target & ~3) != h
                    if target == q:
                        assert free - int(tree == full) >= 1
                    assert h ^ target ^ d == 0
                replies += int(not regular)
        options[exc] = Stat(w, moves, replies, low, mask)
    return n, via_e, via_y, entry, options


def combine(dp, variants):
    # Keys record forest XOR and the union of low internal move offsets.
    # Values aggregate sites, options, options needing reply, and low edges.
    out = {}
    for (w,m), (a,b,c,d) in dp.items():
        for v in variants:
            key = (w ^ v.value, m | v.mask)
            aa,bb,cc,dd = out.get(key, (0,0,0,0))
            out[key] = aa+a, bb+b+a*v.moves, cc+c+a*v.replies, dd+d+a*v.low
    return out


def finish(dp, h):
    cnt = Counter()
    for (w,m), (a,b,c,d) in dp.items():
        contribution = w ^ h
        # All changes 4..15 are present via a fresh spoke of index h XOR delta.
        for t in range(contribution):
            delta = t ^ contribution
            if delta < 4:
                assert m & (1 << delta)
            else:
                assert (h ^ delta) in data[h]
        cnt.update(sites=a, options=b, regular=b-c, replies=c, low=d,
                   smaller=a*contribution)
    return cnt


data = {4:{}, 8:{}}
for line in Path(sys.argv[1]).read_text().splitlines():
    h,q,*rest = map(int, line.split())
    assert q not in data[h]
    data[h][q] = row(h,q,*rest)

part1,part2,all_states = Counter(), Counter(), Counter()
for h, rows in data.items():
    assert set(rows) == {q for q in range(16) if q & ~3 != h}
    one = {(0,0):(1,0,0,0)}
    # Use a fixed ordering on (index, surviving mask), irrespective of which
    # exception was produced by an edge and which was produced by an exit.
    for p,q in combinations(rows,2):
        base = one
        for r in rows:
            if r not in (p,q):
                base = combine(base,[rows[r][4][-1]])
        states = set(product(rows[p][1], rows[q][2])) | set(product(rows[p][2], rows[q][1]))
        for a,b in states:
            part1.update(finish(combine(combine(base,[rows[p][4][a]]),[rows[q][4][b]]),h))
        for r in (p,q):
            base = combine(base, [rows[r][4][e] for e in rows[r][3]])
        part2.update(finish(base,h))
    dp = one
    for _, _, _, _, lookup in rows.values():
        dp = combine(dp,lookup.values())
    counts = finish(dp,h)
    print('All A sites at h =',h,dict(counts))
    all_states.update(counts)
for name,counts in [('ordered role forgotten',part1),('all pairs',part2),('all A sites',all_states)]:
    print(name,dict(counts))
print("Row and low-target checks passed for every combination of A-site exceptions.")
