#!/usr/bin/env python3
"""Finite check of odd subdivision for directed vertex Geography.

Run python3 check_subdivision.py beside check_normalization.py. Python 3.9+
and the standard library suffice. Starts in the two games are previsited.

Part 1 checks the normalized outputs of check_normalization.py using all
inputs through order five, including multiplicities and all exit choices.
A cache avoids retesting identical labelled instances.
Part 2 checks all inputs through order five satisfying the source lemma
itself. A source may have two exits at its start even though normalization
always introduces a fresh start of outdegree one.

The external graph has edges B_u A_v for arcs u -> v. This script checks
that graph alone. Cycles through attached trees need a separate argument.
No source hardness claim is tested here.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations

import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_normalization import (bipartite, graphs, normalized,
                                 planar_by_rotations, previsited_wins, require)


def connected(nodes, arcs, start):
    neighbors = {u: [] for u in nodes}
    for u, v in arcs:
        neighbors[u].append(v)
        neighbors[v].append(u)
    seen = {start}
    stack = [start]
    while stack:
        for v in neighbors[stack.pop()]:
            if v not in seen:
                stack.append(v)
                seen.add(v)
    return seen == set(nodes)


def source_promise(nodes, arcs, start):
    if start not in nodes or len(set(arcs)) != len(arcs):
        return False
    if not all(u in nodes and v in nodes and u != v for u, v in arcs):
        return False
    indeg = Counter(v for u, v in arcs)
    outdeg = Counter(u for u, v in arcs)
    return (indeg[start] == 0 and
            all(max(indeg[v], outdeg[v]) <= 2 and indeg[v]+outdeg[v] <= 3
                for v in nodes) and
            connected(nodes, arcs, start) and bipartite(nodes, arcs) and
            (len(nodes) == 1 or planar_by_rotations(nodes, arcs)))


def subdivide(nodes, arcs):
    # Opposite arcs receive disjoint sets of internal vertices.
    first = max(nodes) + 1
    new = []
    for i, (u, v) in enumerate(arcs):
        a, b = first + 2*i, first + 2*i + 1
        new.extend(((u, a), (a, b), (b, v)))
    return nodes + tuple(range(first, first+2*len(arcs))), tuple(new)


def external_c4(nodes, arcs):
    # A 4-cycle of external edges is a pair of distinct vertices with
    # two common out-neighbors. An undirected 4-cycle in the source alone
    # does not suffice.
    targets = {v: set() for v in nodes}
    for u, v in arcs:
        targets[u].add(v)
    multi = [s for s in targets.values() if len(s) > 1]
    return any(len(a & b) >= 2 for a,b in combinations(multi, 2))


def initial_values(nodes, arcs, start):
    out = {u: [] for u in nodes}
    for u,v in arcs:
        out[u].append(v)

    def rec(at, seen):
        options = {rec(v, seen | {v}) for v in out[at] if v not in seen}
        return next(k for k in range(len(options)+1) if k not in options)

    return rec(start, {start}), {v: rec(v, {start, v}) for v in out[start]}


@lru_cache(None)
def check(nodes, arcs, start):
    require(source_promise(nodes, arcs, start), "bad source input")
    more, longer = subdivide(nodes, arcs)
    require(source_promise(more, longer, start), "bad subdivided graph")
    require(len(more) == len(nodes) + 2*len(arcs), "number of vertices")
    require(len(longer) == 3*len(arcs), "number of arcs")
    require(not external_c4(more, longer), "external 4-cycle")
    # In fact every external edge has an endpoint of degree one.
    indeg = Counter(v for u,v in longer)
    outdeg = Counter(u for u,v in longer)
    require(all(outdeg[u] == 1 or indeg[v] == 1 for u,v in longer),
            "external graph is not a star forest")
    g0, opts0 = initial_values(nodes, arcs, start)
    g1, opts1 = initial_values(more, longer, start)
    # At the start every outgoing arc is legal. The two additional forced
    # moves map the value at the next original vertex to zero if losing
    # and one if winning. Check their effect individually.
    for i, (u,v) in enumerate(arcs):
        if u == start:
            a = max(nodes) + 1 + 2*i
            require(opts1[a] == int(opts0[v] != 0), "initial option value")
    require(g0 == g1 or (g0,g1) == (1,2), "unexpected value change")
    w0 = previsited_wins(nodes, arcs, start)
    w1 = previsited_wins(more, longer, start)
    require((g0 != 0) == w0 == w1 == (g1 != 0), (nodes, arcs, start, g0, g1))
    if sum(u == start for u,v in arcs) <= 1:
        require(g0 == g1, "at most one initial move implies value zero or one")
    return g0, g1, external_c4(nodes, arcs)


def count(out, nodes, arcs, s):
    g0, g1, c4 = check(tuple(sorted(nodes)), tuple(sorted(arcs)), s)
    out["inputs"] += 1
    out["before C4"] += c4
    out["mismatches"] += g0 != g1
    out["1 to 2"] += (g0,g1) == (1,2)
    out["2 to 1"] += (g0,g1) == (2,1)
    return g0, g1


def report(title, totals):
    print(title)
    print("  cases", totals["inputs"])
    print("  external 4-cycles present before subdivision", totals["before C4"])
    print("  external 4-cycles present afterwards", 0)
    print("  winner mismatches", 0)
    print("  Grundy mismatches", totals["mismatches"],
          "(1 to 2 =", totals["1 to 2"], "and 2 to 1 =", str(totals["2 to 1"])+")")


def main():
    first = Counter()
    for n in range(1,6):
        for arcs in graphs(n):
            for s0 in range(n):
                for nodes, new, s, _, _ in normalized(n, arcs, s0):
                    count(first, nodes, new, s)
    report("Normalized outputs from original graphs through order five, including repeats", first)
    print("  distinct labelled (vertices, arcs, start) triples", check.cache_info().currsize)
    require(first["inputs"] == 193739 and not first["mismatches"], "normalization")
    check.cache_clear()

    second = Counter()
    witness = None
    print("Source-lemma inputs by order, all starts")
    print("n  inputs  Grundy mismatches")
    for n in range(1,6):
        nodes = tuple(range(n))
        row = Counter()
        for arcs in graphs(n):
            if len(set(arcs)) != len(arcs):
                continue
            for s in nodes:
                if source_promise(nodes, arcs, s):
                    g0, g1 = count(row, nodes, arcs, s)
                    if g0 != g1:
                        example = (n, len(arcs), s, arcs, g0, g1)
                        if witness is None or example < witness:
                            witness = example
        print(n, row["inputs"], row["mismatches"])
        second.update(row)
    report("Source-lemma inputs through order five", second)
    require(witness is not None, "expected a mismatch for a two-exit start")
    n, m, s, arcs, g0, g1 = witness
    print("Smallest mismatch by vertex count, then arc count")
    print("  n =", n, "m =", m, "start =", s)
    print("  arcs", arcs)
    nodes = tuple(range(n))
    print("  initial option values before", initial_values(nodes, arcs, s)[1])
    print("  initial option values after", initial_values(*subdivide(nodes, arcs), s)[1])
    print("  Grundy values before and after", g0, g1)
    print("All winner, degree, connectivity, bipartition, planarity and external checks passed.")


if __name__ == "__main__":
    main()
