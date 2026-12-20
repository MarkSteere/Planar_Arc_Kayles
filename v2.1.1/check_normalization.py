#!/usr/bin/env python3
"""Finite cross-check of the directed Geography normalization, page 2.

Run with Python 3.9+ and no third-party packages. Enumerate every labelled
bipartite digraph on 1..5 vertices with total degree at most 3, including
disconnected graphs and every start. Include repeated arcs, counting every
copy and each direction separately. The simple inputs form a subset. Every
such underlying graph is planar (a subgraph of a complete bipartite graph
with at most two vertices on the smaller side, plus possible parallel edges).

One game starts with a compulsory mark of the designated vertex. In the
other game the new start is visited before play. The two winner computations
use separate recursions. Test all choices of which of three exits to keep.

Only winner preservation and the graph promises are checked. This is
neither a check of the cited hardness proof nor a proof for arbitrary n.
"""
from collections import Counter
from itertools import combinations, product


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def bipartite(vertices, arcs):
    neighbors = {v: [] for v in vertices}
    for u, v in arcs:
        neighbors[u].append(v)
        neighbors[v].append(u)
    color = {}
    for v in vertices:
        if v in color:
            continue
        color[v] = 0
        stack = [v]
        while stack:
            u = stack.pop()
            for w in neighbors[u]:
                if w not in color:
                    color[w] = 1 - color[u]
                    stack.append(w)
                elif color[w] == color[u]:
                    return False
    return True


def graphs(n):
    pairs = list(combinations(range(n), 2))
    free = [3] * n

    def visit(i, arcs):
        if i == len(pairs):
            if bipartite(range(n), arcs):
                yield arcs
            return
        u, v = pairs[i]
        for m in range(min(free[u], free[v]) + 1):
            free[u] -= m
            free[v] -= m
            for k in range(m + 1):
                yield from visit(i + 1, arcs + ((u, v),)*k + ((v, u),)*(m-k))
            free[u] += m
            free[v] += m

    yield from visit(0, ())


def first_mark_wins(arcs, start):
    # The empty history has exactly one legal move.
    def wins(history):
        if not history:
            choices = [start]
        else:
            choices = [v for u, v in arcs if u == history[-1] and v not in history]
        return any(not wins(history + (v,)) for v in choices)

    return wins(())


def previsited_wins(vertices, arcs, start):
    # An unused-vertex mask shrinks at each move. Ignore duplicate choices.
    out = {v: 0 for v in vertices}
    for u, v in arcs:
        out[u] |= 1 << v

    def wins(at, free):
        options = out[at] & free
        while options:
            bit = options & -options
            if not wins(bit.bit_length()-1, free ^ bit):
                return True
            options ^= bit
        return False

    return wins(start, sum(1 << v for v in vertices if v != start))


def reachable(start, arcs):
    seen = {start}
    while True:
        enlarged = seen | {v for u, v in arcs if u in seen}
        if enlarged == seen:
            return seen
        seen = enlarged


def normalized(n, arcs, s0):
    now = {(u, v) for u, v in arcs if v != s0}
    nodes = reachable(s0, now)
    now = {(u, v) for u, v in now if u in nodes}
    indeg = Counter(v for u, v in now)
    sinks = [v for v in sorted(nodes) if indeg[v] == 3]
    fresh = n
    for v in sinks:
        require(all(u != v for u, _ in now), "three-entrance vertex has an exit")
        nodes.remove(v)
        for u in sorted(u for u, w in now if w == v):
            now.remove((u, v))
            now.add((u, fresh))
            nodes.add(fresh)
            fresh += 1

    exits = sorted(v for u, v in now if u == s0)
    s = fresh
    nodes.add(s)
    now.add((s, s0))
    if len(exits) < 3:
        yield nodes, now, s, bool(sinks), False
        return
    a, b = s+1, s+2
    for keep in exits:
        moved = [v for v in exits if v != keep]
        new = now - {(s0, v) for v in moved}
        new.update(((s0, a), (a, b), (b, moved[0]), (b, moved[1])))
        yield nodes | {a, b}, new, s, bool(sinks), True


def planar_by_rotations(nodes, arcs):
    """Search all cyclic orders of the simple underlying connected graph.

    On at most three neighbors there are at most two cyclic orders. The
    face permutation sends a dart (u,v) to (v,w) for w the successor of
    u around v. Euler characteristic 2 certifies a spherical embedding.
    Antiparallel arcs may be drawn side by side along one underlying edge.
    """
    edges = {tuple(sorted(e)) for e in arcs}
    orders = []
    for u in sorted(nodes):
        ns = sorted(v if w == u else w for w, v in edges if u in (w, v))
        choices = [ns, ns[::-1]] if len(ns) == 3 else [ns]
        orders.append([{(v, u): (u, w) for v, w in zip(ls, ls[1:]+ls[:1])}
                       for ls in choices])
    for rot in product(*orders):
        succ = {a: b for mapping in rot for a, b in mapping.items()}
        seen = set()
        faces = 0
        for dart in succ:
            if dart in seen:
                continue
            faces += 1
            while dart not in seen:
                seen.add(dart)
                dart = succ[dart]
        if len(nodes) - len(edges) + faces == 2:
            return True
    return False


def check_output(nodes, new, s, s0):
    require(all(u in nodes and v in nodes and u != v for u, v in new), "bad arc")
    require(len(new) == len(set(new)), "repeated arc")
    require(reachable(s, new) == nodes, "unreachable vertex")
    require(bipartite(nodes, new), "odd cycle")
    require([v for u, v in new if u == s] == [s0], "new first move")
    incoming, outgoing = Counter(v for u, v in new), Counter(u for u, v in new)
    require(not incoming[s], "arc into new start")
    require(all(incoming[v] <= 2 and outgoing[v] <= 2 and
                incoming[v] + outgoing[v] <= 3 for v in nodes), "degree")
    require(planar_by_rotations(nodes, new), "no spherical embedding")


def main():
    require(first_mark_wins([], 0), "forced mark witness")
    require(not previsited_wins([0], [], 0), "previsited witness")
    print("The forced first mark on an isolated start wins. A previsited isolated start loses.")
    print("n  simple_graphs  all_graphs  starts  normalized_outputs")
    total = Counter()
    for n in range(1, 6):
        counts = Counter()
        for arcs in graphs(n):
            copies = Counter(arcs)
            simple = len(copies) == len(arcs)
            opposite = any((v, u) in copies for u, v in copies)
            counts["simple"] += simple
            counts["all"] += 1
            for s0 in range(n):
                counts["starts"] += 1
                counts["opposite"] += opposite
                counts["parallel"] += not simple
                expected = first_mark_wins(arcs, s0)
                counts["first wins"] += expected
                for i, (nodes, new, s, split, branch) in enumerate(normalized(n, arcs, s0)):
                    if not i:
                        counts["split"] += split
                        counts["branch"] += branch
                        counts["both"] += split and branch
                    check_output(nodes, new, s, s0)
                    if previsited_wins(nodes, new, s) != expected:
                        raise AssertionError((n, arcs, s0, nodes, new, s))
                    counts["outputs"] += 1
        total.update(counts)
        print(n, *(counts[k] for k in ("simple", "all", "starts", "outputs")), flush=True)
    require(total["outputs"] == total["starts"] + 2*total["branch"], "exit choices")
    print("Graphs with no repeated directed arc:", total["simple"])
    print("Graphs including repeated arcs:", total["all"])
    print("Graph and start pairs:", total["starts"])
    print("  with opposite arcs:", total["opposite"])
    print("  with repeated arcs:", total["parallel"])
    print("  with a three-entrance sink split:", total["split"])
    print("  with a three-exit start replaced:", total["branch"])
    print("  using both transformations:", total["both"])
    print("  first player wins:", total["first wins"])
    print("  second player wins:", total["starts"] - total["first wins"])
    print("Normalized outputs checked, all choices of retained exit:", total["outputs"])
    print("All winner comparisons and structural checks passed.")


if __name__ == "__main__":
    main()
